import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s30185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 1107986671322202160) (lf 57349)) (node (lf 8412526040113556504708) (lf 8264952072126085890064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 1008901980485697582) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266164902) (lf 1130537660042870852) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79791760533807327459983364) (lf 878307490117713936) (lf 8781695121958818873412) (lf 79791760533807327459983364)) (node (lf 1071961176664227982) (lf 7084369463003828371480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583948817) (lf 1008906378532159542) (lf 7583948817) (lf 7583948817)) (node (lf 62129856946225) (lf 8560172030501967134728) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288473615) (lf 864786796906020910) (lf 3288473615) (lf 3288473615)) (node (lf 65424633159703) (lf 12885491776) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 112155958034508) (lf 6510288983) (lf 6510288983)) (node (lf 7047159865) (lf 6789140487533087719438) (lf 7047159865) (lf 7047159865))) (node (node (lf 3825410071) (lf 112155958018115) (lf 3825410071) (lf 3825410071)) (node (lf 1024061) (lf 918828887084433452) (lf 1024061) (lf 1024061)) (node (lf 1153045214564942040) (lf 137998641790996) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440925) (lf 1107967979624464406) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3195235) (lf 1062977062656868400) (lf 1335443)) (node (lf 11611234443) (lf 9298023783451228373008) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 819754093999734836) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1130533264412213352) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 1134986279256612880) (lf 9076843028238220197958) (lf 9597722763)) (node (lf 3691421747) (lf 918817892639277080) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473472743178256) (lf 8855392018564662329398) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 7986913395) (lf 8781695088973470040072) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731948680) (lf 1135014320561684532) (lf 9731948680) (lf 9731948680)) (node (lf 9076653869361651826838) (lf 116561923440716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564360344) (lf 131948912230478) (lf 14564360344) (lf 14564360344)) (node (lf 141304224653533) (lf 8560262105793049591822) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101715094446217) (lf 1135023665269669972) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581247) (lf 1135001672419491884) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 140754333909014) (lf 1892515) (lf 1892515)) (node (lf 3260711) (lf 1098968476816900132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 8560172056890246201400) (lf 11074084997)) (node (lf 130303739125925) (lf 95667712540696) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315496973) (lf 1135006070465953844) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091621) (lf 630578717843881992) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112709673787525) (lf 89620398915608) (lf 9076861061328427384936) (lf 112709673787525)) (node (lf 64324987412501) (lf 98967589650476) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 9298077853035035983936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 8560027917512914272268) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704425477) (lf 954868685058244672) (lf 5704425477) (lf 5704425477)) (node (lf 864792845495992472) (lf 16912449622) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 1130504670667014152) (lf 1728715) (lf 1728715)) (node (lf 141304157569248) (lf 7231952420594004721684) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14899396750) (lf 8264825971336519286800) (lf 14899396750) (lf 14899396750)) (node (lf 565315) (lf 9297969756748374245422) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1130512369261789222) (lf 6778560549) (lf 6778560549)) (node (lf 3522869) (lf 8560181053094384680996) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 9003074058645175894072) (lf 4764852231)) (node (lf 61026184060967) (lf 8264916047727113371672) (lf 61026184060967) (lf 61026184060967)) (node (lf 6375989319) (lf 1080962874132316212) (lf 6375989319) (lf 6375989319)) (node (lf 7584211047) (lf 7305649318299359805448) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956875) (lf 14228414548) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460773) (lf 131953073193006) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254343) (lf 112155421147208) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 9076680866765797359628) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 10939383880) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 810742496698466348) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1130512367516958732) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 9076843000750429503508) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 6715389541134645952528) (lf 417827) (lf 417827)) (node (lf 1026937276964839618) (lf 8855301942174068244526) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7047274535) (lf 138005219033136) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 140748628820006) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1062957271447273520) (lf 1106053)) (node (lf 10847144912192639614982) (lf 819734301850910736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 8265096203806836424750) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 1130531063107223622) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9740205143287027277828) (lf 79170072240144) (lf 1153051260133146692) (lf 9740205143287027277828)) (node (lf 35737416622097) (lf 7527136356769936703512) (lf 35737416622097) (lf 35737416622097)) (node (lf 7584096333) (lf 7822338321638029361206) (lf 7584096333) (lf 7584096333)) (node (lf 7584194665) (lf 1153029265873731592) (lf 7584194665) (lf 7584194665))) (node (node (lf 3288473613) (lf 954858784151855150) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407757334) (lf 12885606464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401625) (lf 954875276960628812) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338057388088) (lf 8560027918612425900046) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5972893717) (lf 116553870327875) (lf 5972893717) (lf 5972893717)) (node (lf 12685058221) (lf 1080958476085690412) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 1130531059751780372) (lf 843877) (lf 843877)) (node (lf 3178785) (lf 9076843001849941131286) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3211625) (lf 140753058463792) (lf 872488965)) (node (lf 1417261) (lf 1080943082922901520) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 864790089333997620) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930637) (lf 140754334580840) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 774708756306296856) (lf 9076870049835984470086) (lf 13624270987)) (node (lf 7717969971) (lf 83568655712280) (lf 7717969971) (lf 7717969971)) (node (lf 16309182611) (lf 1135007169977696310) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 9076861008551869251592) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 100060390514742) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 138552156323916) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 1080980466318360660) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 1153056754067488782) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828746454143238280) (lf 138549404860502) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 9298113870836938735660) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1130511269615927332) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 7969822192339821985828) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 7969885253729721565240) (lf 13221601413)) (node (lf 130303739076749) (lf 10201137176) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 8265060178308352278580) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 8707493781512778776584) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918813498284261508) (lf 1134996726496591896) (lf 9076897090125446414440) (lf 918813498284261508)) (node (lf 64324987297813) (lf 112161729380396) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 1080969471202017344) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513980596) (lf 972854491231944716) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117108257235091) (lf 107215269314624) (lf 117108257235091) (lf 117108257235091)) (node (lf 516157) (lf 7084333445201925619756) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1130531058946473992) (lf 1810525) (lf 1810525)) (node (lf 141303352131776) (lf 8707691946493453205524) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 204817) (lf 98965710602256) (lf 204817) (lf 204817)) (node (lf 1614019) (lf 819750794927980590) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1130534359494672422) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 9076689887159191650340) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9076897063737167347768) (lf 9597689991)) (node (lf 34637770711055) (lf 783709903281045528) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449731087) (lf 864791188845625398) (lf 7449731087) (lf 7449731087)) (node (lf 110620845065368920025317422) (lf 882780298319101960) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11745239183) (lf 15033983072) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759956) (lf 112162266251316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1135019264605519944) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259766) (lf 8560262104693537964044) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10268893331) (lf 116561319460936) (lf 10268893331) (lf 10268893331)) (node (lf 2056363) (lf 7527091331768779194412) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 1130537656284774412) (lf 6510338135) (lf 6510338135)) (node (lf 3490059) (lf 6125057705276382412822) (lf 3490059) (lf 3490059))) (node (node (lf 1466531) (lf 774698305979777040) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 954858784151896110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 1130522266074546232) (lf 7986798631) (lf 7986798631)) (node (lf 3342661) (lf 8560181054193896308774) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1044943972181000240) (lf 1597573)) (node (lf 1035927981531652258) (lf 8855256889685120040976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745223) (lf 1080959575597432878) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638249700) (lf 1130538759688732742) (lf 15638249700) (lf 15638249700))) (node (node (lf 684626317392527492) (lf 954870333050617872) (lf 8560262136579375169606) (lf 684626317392527492)) (node (lf 62126769446957) (lf 8265006119719660945432) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510157841) (lf 9298077847537477845046) (lf 6510157841) (lf 6510157841)) (node (lf 132507192107241) (lf 8781541966586139164680) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 139273) (lf 1135002774548742190) (lf 139273) (lf 139273)) (node (lf 101717107859607) (lf 13690830920) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 1080976068271849548) (lf 5973385241) (lf 5973385241)) (node (lf 2056427) (lf 1153012773601722382) (lf 2056427) (lf 2056427))) (node (node (lf 5973155865) (lf 13086933070) (lf 5973155865) (lf 5973155865)) (node (lf 4362592311) (lf 918828887755554860) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 140754333892628) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 7969741127546529169444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 140753326932016) (lf 1409392645)) (node (lf 59926672416805) (lf 79170609201168) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181295691) (lf 8265006135112823734324) (lf 7181295691) (lf 7181295691)) (node (lf 68726792233005) (lf 140754334613612) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167521805) (lf 864780748853870616) (lf 9003056061838852423768) (lf 5167521805)) (node (lf 12282388627) (lf 8265096191712208519192) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 105558351347776) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566549) (lf 1153056753664835592) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 107214598225974) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 16107044942) (lf 4362543157) (lf 4362543157)) (node (lf 1558297154291384394) (lf 1080987063388209238) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 210014640652350) (lf 738671705970737172) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 972878684850651272) (lf 1135039055815114819) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11806208975238779568176) (lf 8855446056262632734764) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 1130533259848810532) (lf 7315726437) (lf 7315726437)) (node (lf 3522863) (lf 9076626836764408348708) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 9076689898154307928120) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 10201251864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464516) (lf 1008905279020580916) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127393965) (lf 7305577260705321746440) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401540) (lf 12080930868) (lf 9076897092324469669996) (lf 918828891648401540)) (node (lf 101716973740197) (lf 131952938975276) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 8855392024062220468288) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041811574325428) (lf 1107962482066325516) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136283269) (lf 1080969471201927232) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 783720898934194220) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 1130538755527983112) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 1153029266679037972) (lf 3260675) (lf 3260675))) (node (node (lf 794641) (lf 112159850332176) (lf 794641) (lf 794641)) (node (lf 1613893) (lf 8855256906177794457646) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 138001057775664) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 8781623046772594769956) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 878285499884830736) (lf 8707755023276515573828) (lf 10134610055)) (node (lf 91277957943849737030778894) (lf 6715425574329711493144) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510207053) (lf 864791189785149494) (lf 6510207053) (lf 6510207053)) (node (lf 1080995317913796782) (lf 7231952413996934955016) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1187857) (lf 783720904101576748) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 138546787237960) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913369) (lf 9076861010750892507148) (lf 7986913369) (lf 7986913369))) (node (node (lf 100615582834823) (lf 131952334995528) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575917) (lf 8264961094718503436332) (lf 4362575917) (lf 4362575917)) (node (lf 778319) (lf 1130511268139532302) (lf 778319) (lf 778319)) (node (lf 3244303) (lf 7305649325995941199894) (lf 3244303) (lf 3244303))) (node (node (lf 10773348927598900822020) (lf 783705504831881232) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687948871) (lf 1135002771931070510) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 1130537659237564472) (lf 15638257863) (lf 15638257863)) (node (lf 3260743) (lf 9076870032243798425638) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1107994367903711280) (lf 1597575)) (node (lf 1400875) (lf 864770298527350800) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 819754093060210740) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 1130534362850115672) (lf 16040960235) (lf 16040960235))) (node (node (lf 83572548509828) (lf 1008895936393117712) (lf 9076770970644182138950) (lf 83572548509828)) (node (lf 11216124826914795126800) (lf 1008889885857742872) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396644405983100600336) (lf 1080963973643878454) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 132507124990184) (lf 8560262102494514708488) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 79724123619464) (lf 954862087988478004) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 15033172040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103971162662587912732344344) (lf 116554004594766) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436585662906428) (lf 7969885230639977381902) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 119307280507029) (lf 138551552344142) (lf 119307280507029) (lf 119307280507029)) (node (lf 516151) (lf 954857684640317484) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1130512368188047382) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 891802890870849572) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 140753863868464) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 8855391997673941401616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 954862082686779444) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 1130538762775740532) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95117487743115) (lf 107212584845336) (lf 9076897081329353392216) (lf 95117487743115)) (node (lf 31339638579237) (lf 1134990677303279640) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045589) (lf 918839882334961728) (lf 64327672045589) (lf 64327672045589)) (node (lf 64328208916533) (lf 738667307924226060) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1220629) (lf 918841539252813888) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 131955623329876) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 1130481580922486792) (lf 2056413) (lf 2056413)) (node (lf 141304224686305) (lf 7969732111551181389844) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6241296397) (lf 684626313029550096) (lf 6241296397) (lf 6241296397)) (node (lf 1153027620231151800) (lf 7822230230848925761582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 140754334023716) (lf 7315693637) (lf 7315693637)) (node (lf 3260721) (lf 8560172045895129923620) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 9076770962947600744504) (lf 2617319431)) (node (lf 1433647) (lf 6641602569237720039448) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 8265096207105371308084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 6789077433839769534472) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961448974183116652550) (lf 1335368) (lf 1153056760509939822) (lf 9961448974183116652550)) (node (lf 101716973625493) (lf 112161863598126) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 1135012667535835200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974935) (lf 7305793435686459179020) (lf 974935) (lf 974935))) (node (node (lf 7822230218758660702340) (lf 112161125400648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548467) (lf 810742495758942252) (lf 1548467) (lf 1548467)) (node (lf 1024093) (lf 1130494775330652172) (lf 1024093) (lf 1024093)) (node (lf 3482023) (lf 9076689878363098628116) (lf 3482023) (lf 3482023))) (node (node (lf 1297089473536000016) (lf 123154966773776) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 97926681079912863791333380) (lf 864786791201767470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 138004279394352) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 9076843009546522525732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 783715955024183312) (lf 8560262135479863541828) (lf 13355901063)) (node (lf 855780147877691534) (lf 7822230218754297856024) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583948873) (lf 918834384642572342) (lf 7583948873) (lf 7583948873)) (node (lf 131407344877742) (lf 8707691939896383438856) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26939175854089) (lf 107213927071788) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508503) (lf 12214403126) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603593) (lf 123151745466440) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986683961) (lf 6051198666989325418510) (lf 7986683961) (lf 7986683961))) (node (node (lf 1253401) (lf 138551552344136) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 7822284272944942678060) (lf 499765) (lf 499765)) (node (lf 794713) (lf 1130534357884059662) (lf 794713) (lf 794713)) (node (lf 3162391) (lf 9076536757075279380502) (lf 3162391) (lf 3162391))) (node (node (lf 810742502000967812) (lf 7084360451406527102992) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15436669122) (lf 8855355985369596788782) (lf 15436669122) (lf 15436669122)) (node (lf 16040911015) (lf 1130522266879852612) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 891813885987192880) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 891820483057057840) (lf 90119)) (node (lf 1368103) (lf 8855247882485865283600) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1080959575597367342) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841))) (node (node (lf 9740205138888510980100) (lf 107212047974416) (lf 9003056050843736145988) (lf 9740205138888510980100)) (node (lf 35737416622125) (lf 819738700836945944) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510190665) (lf 1080963973643829302) (lf 6510190665) (lf 6510190665)) (node (lf 7584211049) (lf 8707745983091911983112) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140957193) (lf 878307492130979886) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 112163071557696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348761) (lf 1008918473160114252) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338862825560) (lf 7231862345302922264590) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 31337759301641) (lf 1080976068271767619) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559221) (lf 94563235069996) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 1130504671472320532) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473693) (lf 7305739397988488773654) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3309923) (lf 1071984262045827120) (lf 1597587)) (node (lf 15772000427) (lf 79170072281104) (lf 15772000427) (lf 15772000427)) (node (lf 7047159881) (lf 8264961099116549947444) (lf 7047159881) (lf 7047159881)) (node (lf 62129722712109) (lf 1130534363923857512) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11476770955) (lf 1135014318145765392) (lf 1153049061244076102) (lf 11476770955)) (node (lf 3557187603) (lf 8855355973274968883224) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 9298113876334496874550) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 9076842994153359736840) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731932296) (lf 864791194952532022) (lf 9731932296) (lf 9731932296)) (node (lf 9076653868811560468630) (lf 13690912844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034163352) (lf 138546787303502) (lf 15034163352) (lf 15034163352)) (node (lf 141304224653501) (lf 8707908115977032499214) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 119307280490633) (lf 1135023662652096579) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292335) (lf 954857684774584364) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1130494776941264932) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 1107975676205858852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 9002893914660080746552) (lf 13221568645)) (node (lf 130303739125901) (lf 98966247473176) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 918833285265195060) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 6789032397843495747592) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552868493) (lf 83568655622168) (lf 1153051262549065832) (lf 112711552868493)) (node (lf 31339638464533) (lf 100067101294636) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530437) (lf 954868679756595264) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461493) (lf 9002749775282748817420) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704687637) (lf 954870336271843392) (lf 5704687637) (lf 5704687637)) (node (lf 101717040857240) (lf 131956428636256) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056403) (lf 1130511267736879112) (lf 2056403) (lf 2056403)) (node (lf 141304157569216) (lf 7305739396888977145876) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 14899724438) (lf 8855121781696298680336) (lf 14899724438) (lf 14899724438)) (node (lf 581699) (lf 7084369475098456277038) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1130522264866586662) (lf 15906709733) (lf 15906709733)) (node (lf 3359031) (lf 8707755005684329529380) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 9076861034940148318264) (lf 2617434119)) (node (lf 61026184060943) (lf 8855211858086892765208) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 1135006070466068532) (lf 7449731143) (lf 7449731143)) (node (lf 7584211023) (lf 9076536749378697986056) (lf 7584211023) (lf 7584211023))) (node (node (lf 96216999387275) (lf 1335382) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 100067638165556) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 954875276826345544) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577872102) (lf 7969885229540465754124) (lf 16577872102) (lf 16577872102))) (node (node (lf 47832446984211) (lf 5235081283) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056383) (lf 8264952087519248678956) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 1130531059214909452) (lf 16980353237) (lf 16980353237)) (node (lf 3227913) (lf 9076861015148939018260) (lf 3227913) (lf 3227913))) (node (node (lf 1351843) (lf 7084324422609508073488) (lf 1351843) (lf 1351843)) (node (lf 954875284410613892) (lf 9298023799943902789678) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449927751) (lf 17181925424) (lf 7449927751) (lf 7449927751)) (node (lf 3227973) (lf 7305739406784581795878) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1071964470836232240) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 7527091316375616405520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286983) (lf 8855392014166615818286) (lf 5973286983) (lf 5973286983)) (node (lf 131957033582820) (lf 1130533262130511942) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 84122371432583) (lf 107212048023568) (lf 9076870048736472842308) (lf 84122371432583)) (node (lf 62126769446959) (lf 864774696573861912) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510190609) (lf 918834385313693750) (lf 6510190609) (lf 6510190609)) (node (lf 62129722695729) (lf 7969885227341442498568) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 139277) (lf 95663283527726) (lf 139277) (lf 139277)) (node (lf 101717107957927) (lf 123158187999296) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 8265096220299510841420) (lf 6510288981) (lf 6510288981)) (node (lf 1693417238545760312) (lf 8781388847497343172622) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31337759285257) (lf 116561319460942) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091061) (lf 1135001672419442732) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 1130533258775068692) (lf 876645) (lf 876645)) (node (lf 3211553) (lf 9076861016248450646038) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1071986461069115440) (lf 1409359877)) (node (lf 26941055131685) (lf 1134986279256653840) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 864790089736650804) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1130534364192292972) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 909820592747806859) (lf 783715955561054232) (lf 9076897071433748742214) (lf 909820592747806859)) (node (lf 12282405043) (lf 1008889885857792024) (lf 12282405043) (lf 12282405043)) (node (lf 1089987672217763986) (lf 8855446061760190873654) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 9224480056519836713138) (lf 1153051256106614792) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 100060793167926) (lf 5570207763) (lf 5570207763)) (node (lf 3825655861) (lf 14227767374) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 1135023662652112980) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 6789077440436839301140) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 972861642219094152) (lf 138546787303491) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592313) (lf 1008900880974135340) (lf 4362592313) (lf 4362592313)) (node (lf 1990819) (lf 1130512369127571492) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 8560118002699601379364) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 8560181064089500958776) (lf 11074183301)) (node (lf 130304812884109) (lf 112160387203096) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 9298077846437966217268) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 9076428662987640897544) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7527046280383705464964) (lf 1135014318682636312) (lf 1153056760107286632) (lf 7527046280383705464964)) (node (lf 93089501971846011145191444) (lf 11543363628) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 1135012667535769664) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513849524) (lf 1044912086343614476) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516071190661) (lf 1008911876090232867) (lf 99516071190661) (lf 99516071190661)) (node (lf 499763) (lf 783720897994670124) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 1130533257969762312) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 7305793440084505690132) (lf 3162371) (lf 3162371))) (node (node (lf 532505) (lf 100065222246416) (lf 532505) (lf 532505)) (node (lf 1630403) (lf 7822239238048180518958) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 1153030367264423972) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 1153056756886061112) (lf 10134560903)) (node (lf 61026049777679) (lf 783709903817916440) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 7527136373262611120182) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 891787497708060680) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222795) (lf 16107462768) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 12080234548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 5772001352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577773750) (lf 8707836057283482812428) (lf 16577773750) (lf 16577773750))) (node (node (lf 100615582834835) (lf 5771952195) (lf 100615582834835) (lf 100615582834835)) (node (lf 1126004373065187498) (lf 819749695416352812) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 794719) (lf 1130538755796418572) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 738672805482364950) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 8855211853688846254096) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 95663283568686) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130531062167699512) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 9076689888258703278118) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1062958370958917680) (lf 1138823)) (node (lf 1035923583015338118) (lf 9297978747454954586128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 1135002771931185198) (lf 48933166964745) (lf 48933166964745)) (node (lf 16108036326) (lf 140754334302278) (lf 16108036326) (lf 16108036326))) (node (node (lf 79174032212100) (lf 89619862044688) (lf 8707836089169320017990) (lf 79174032212100)) (node (lf 62125695672337) (lf 8855301930079440338968) (lf 62125695672337) (lf 62125695672337)) (node (lf 7583899665) (lf 954863182198456374) (lf 7583899665) (lf 7583899665)) (node (lf 141303419363565) (lf 9002902895471056437256) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3288473609) (lf 1135002771931029550) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 639048) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 1135019264605601868) (lf 6510288969) (lf 6510288969)) (node (lf 2072701) (lf 1107963581577953294) (lf 2072701) (lf 2072701))) (node (node (lf 48932092846089) (lf 131948912164931) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592303) (lf 8265060173910305767468) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1130493676490096662) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 8560036937906308562980) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3309933) (lf 1108016358136594480) (lf 2483134469)) (node (lf 59926672416781) (lf 1008885487811280912) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 9298023803242437673012) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630956) (lf 1130537662861443182) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3020005381) (lf 864774695835664408) (lf 9076843038133824847960) (lf 3020005381)) (node (lf 16308920467) (lf 9298113859841822457880) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 1008911876090298432) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566517) (lf 6051171644292049518604) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 1135007172595253302) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 16912449614) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 1135030259721961558) (lf 1827037) (lf 1827037)) (node (lf 210014640521278) (lf 6789140490831622602772) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 172045) (lf 1135039060579942512) (lf 172045) (lf 172045)) (node (lf 141300197728441) (lf 9298167914032467279916) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852597349) (lf 1130534359360454692) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 1153022670682914852) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1153030368606601272) (lf 1105927)) (node (lf 1062952877763674252) (lf 123155503644696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 990904631520952460) (lf 1080962874132250676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368016167116) (lf 7969660047360073564168) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 12215148598) (lf 1153055660864077932) (lf 1171471)) (node (lf 134702591025331) (lf 100067235512366) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 9298113881832055013440) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 7305739392490930634764) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 1135012670153392192) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 761941) (lf 140754333794312) (lf 761941) (lf 761941)) (node (lf 3293443) (lf 8560181044298291658772) (lf 3293443) (lf 3293443))) (node (node (lf 794689) (lf 9664315408) (lf 794689) (lf 794689)) (node (lf 46734412161093) (lf 9297978763947629002798) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 138001863180336) (lf 16443547813) (lf 16443547813)) (node (lf 3522875) (lf 9076770951952484466724) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 9002902928456405270596) (lf 11208351879)) (node (lf 131403384971431) (lf 7084360455804573614104) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583948877) (lf 8265006136212335362102) (lf 7583948877) (lf 7583948877)) (node (lf 1080995317913796782) (lf 7305739390291907379208) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26939175854093) (lf 864785697394393132) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772796967) (lf 131953475846196) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038389123694614) (lf 1008922871206674504) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913337) (lf 1153051256375050252) (lf 7986913337) (lf 7986913337))) (node (node (lf 12282159251) (lf 131948912115779) (lf 12282159251) (lf 12282159251)) (node (lf 532541) (lf 864785691287486508) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 1130512367651176462) (lf 1843423) (lf 1843423)) (node (lf 3326223) (lf 7969732112650693017622) (lf 3326223) (lf 3326223))) (node (node (lf 88255274414894044026257412) (lf 783705505234534416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834057990151) (lf 918829986730311726) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 1130538758749208632) (lf 15638257831) (lf 15638257831)) (node (lf 3293511) (lf 1153052357631524902) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 140750776483888) (lf 1204363)) (node (lf 3154485291) (lf 864770299064221712) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 7527091336166825705524) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 1130537661385048152) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 1080953530431176720) (lf 8707908146763358076998) (lf 1138699)) (node (lf 11216124835161333678096) (lf 1080947480969412632) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716463577138528272) (lf 1135007169977630774) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 140753663541484) (lf 8707836055084459556872) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724123619464) (lf 954870335466537012) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 16107044936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493337) (lf 1080980466318344270) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711436585126035516) (lf 8560181040999756775438) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 101715094462601) (lf 116554004594755) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 94563771990060) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 1130531059885998102) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 972867685371478052) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3309935) (lf 140753998102576) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 9298113855443775946768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167996997) (lf 98961818452020) (lf 5167996997) (lf 5167996997)) (node (lf 132507057873069) (lf 140754334679156) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112709673787531) (lf 918841536568459288) (lf 1153056759033544792) (lf 112709673787531)) (node (lf 31339638579221) (lf 9298167903037351002136) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 7822338327135587500096) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 7231862344203410636812) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3556974613) (lf 105564055650368) (lf 3556974613) (lf 3556974613)) (node (lf 106115288719513) (lf 138552693194836) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 1130493675550572552) (lf 1827027) (lf 1827027)) (node (lf 141304224686273) (lf 8560027921910960783380) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1279072875734794252) (lf 7526956208386795044880) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 140750441922748) (lf 810743596210094126) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 137999849750566) (lf 7315693605) (lf 7315693605)) (node (lf 3375413) (lf 8707745998485074772004) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 8781695115361749106744) (lf 4764803079)) (node (lf 26941189349415) (lf 7084324427007554584600) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097415308) (lf 8855392017465150701620) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298226494919463764140) (lf 7305586267904576503816) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593089371192508422) (lf 1597512) (lf 1153056760912593012) (lf 9961593089371192508422)) (node (lf 134702591025317) (lf 11677581358) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 8855446067257749012544) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974903) (lf 7969876222341210996748) (lf 974903) (lf 974903))) (node (node (lf 954862087049461892) (lf 112155286896707) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548459) (lf 7527082324569524437036) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 137998104920076) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 9002983966861419020308) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 131951059927056) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 7822284274044454305838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 138004547862576) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 1153049058962374692) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 819744752043212816) (lf 8707836088069808390212) (lf 13356032135)) (node (lf 1071961176664260774) (lf 810731501582188568) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5302198289) (lf 100060793208886) (lf 5302198289) (lf 5302198289)) (node (lf 1974385) (lf 9076626821371245559816) (lf 1974385) (lf 1974385))) (node (node (lf 1140973577) (lf 1080958479508570156) (lf 1140973577) (lf 1140973577)) (node (lf 30239992635415) (lf 12214517814) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 131948912230472) (lf 5973401685) (lf 5973401685)) (node (lf 7852597337) (lf 6051207674188580175886) (lf 7852597337) (lf 7852597337))) (node (node (lf 1677910037) (lf 112155421147203) (lf 1677910037) (lf 1677910037)) (node (lf 8389107765) (lf 864785692227010604) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490649) (lf 140754333843470) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277079) (lf 891795194289455126) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682631049378) (lf 810727102596153360) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13356253318) (lf 9298077843139431333934) (lf 13356253318) (lf 13356253318)) (node (lf 16577781959) (lf 1130531062973005892) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 1044936275599491120) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 972885277557686320) (lf 155659)) (node (lf 10846928735012479320070) (lf 9297969740255699828752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964805) (lf 1135002771931119662) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161893) (lf 140754334285892) (lf 7584161893) (lf 7584161893))) (node (node (lf 9740205143286557491204) (lf 918813493921603600) (lf 9076843027138708570180) (lf 9740205143286557491204)) (node (lf 26941189365777) (lf 8264961083723387158552) (lf 26941189365777) (lf 26941189365777)) (node (lf 7583932489) (lf 1135007169977581622) (lf 7583932489) (lf 7583932489)) (node (lf 62129856913457) (lf 9002893888271801679880) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175837705) (lf 107214061240366) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 12885540928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401673) (lf 1080976068271784012) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862825528) (lf 7305649321597894688782) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1677893641) (lf 1080976073842098252) (lf 1677893641) (lf 1677893641)) (node (lf 12953559213) (lf 954857684640268332) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668568) (lf 1130511268542185492) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490077) (lf 8560172038198548529174) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 1099005860212703280) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 79170609152016) (lf 11745452171) (lf 11745452171)) (node (lf 5973286921) (lf 8855256909476329340980) (lf 5973286921) (lf 5973286921)) (node (lf 68726792478765) (lf 1130537662458789992) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624254603) (lf 10939990040) (lf 9076861042636729712710) (lf 13624254603)) (node (lf 7717953587) (lf 9298077831044803428376) (lf 7717953587) (lf 7717953587)) (node (lf 16309199059) (lf 1008906378532274230) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 1153049057083326472) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 864791188510081078) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 123158993305676) (lf 1515577) (lf 1515577)) (node (lf 123159866671256) (lf 1135030259721961550) (lf 123159866671256) (lf 123159866671256)) (node (lf 9445872513900345131228) (lf 9076861011850404134926) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119309428007061) (lf 1135023667417153620) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564855) (lf 8265096202707324796972) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 137999715532836) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 7231952429390097743908) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 9076680890955053170744) (lf 10000375941)) (node (lf 103915460010125) (lf 100065759117336) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 7822338320538517733428) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 7305541231908302716936) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552835717) (lf 1008889885857439768) (lf 9076870068527682142312) (lf 112711552835717)) (node (lf 64325255864357) (lf 105564659515436) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771155) (lf 105558888267840) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664330421) (lf 882782497342357516) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 83418980840614172431630340) (lf 105564055715904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532897432) (lf 138553498501216) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056395) (lf 1130512367248523272) (lf 2056395) (lf 2056395)) (node (lf 141304157438144) (lf 7969822183543728963604) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 14899724430) (lf 9297843639466133225488) (lf 14899724430) (lf 14899724430)) (node (lf 614467) (lf 819750794525327406) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1130531060959739942) (lf 16443580645) (lf 16443580645)) (node (lf 3408183) (lf 8781541981979301953572) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 9003083065844430651448) (lf 4764917767)) (node (lf 25841409253391) (lf 783709902878392344) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302181903) (lf 9298167918430513791028) (lf 5302181903) (lf 5302181903)) (node (lf 7584210991) (lf 7305658325498614562824) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 15033720928) (lf 9731956871) (lf 9731956871)) (node (lf 6936804533563976614036) (lf 105565196386356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 1008918473160097864) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259766) (lf 8707754992490189996044) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47832446984199) (lf 13086867528) (lf 47832446984199) (lf 47832446984199)) (node (lf 1466539) (lf 9297969755648862617644) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1130533258238197772) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 9076870022348193775636) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 774698305577123856) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 918829986596061230) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 1130511270958104632) (lf 7449927719) (lf 7449927719)) (node (lf 3260741) (lf 9002839861568947552294) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1107993268392067120) (lf 1204357)) (node (lf 100617059360903) (lf 819734302253563920) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028807) (lf 9298113871936450363438) (lf 7047028807) (lf 7047028807)) (node (lf 131957033582820) (lf 1130534361642156102) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 84122371432581) (lf 954852740864573456) (lf 9076897070334237114436) (lf 84122371432581)) (node (lf 62125695688721) (lf 7822284261949826400280) (lf 62125695688721) (lf 62125695688721)) (node (lf 7583932433) (lf 8265060179407863906358) (lf 7583932433) (lf 7583932433)) (node (lf 7584194609) (lf 8560181037701221892104) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288473613) (lf 1008901984982138926) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 131954281152576) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 9298113888429124780108) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072827) (lf 9002749776382260445198) (lf 2072827) (lf 2072827))) (node (node (lf 3825410057) (lf 10939449422) (lf 3825410057) (lf 3825410057)) (node (lf 16980091053) (lf 918828887218683948) (lf 16980091053) (lf 16980091053)) (node (lf 843811) (lf 1130537656821645332) (lf 843811) (lf 843811)) (node (lf 3244321) (lf 747687701318516772) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 1099008059235991600) (lf 2483101701)) (node (lf 33538393350181) (lf 9298077826646756917264) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 7822284277342989189172) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 1130537662727225452) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 810737553325326360) (lf 1153056757825585222) (lf 1155085)) (node (lf 12148170899) (lf 1080947480969461784) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 9298167919530025418806) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 9076870015751124008968) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 100066497577014) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 704590) (lf 4362543159) (lf 4362543159)) (node (lf 778323) (lf 9298167936022699835476) (lf 778323) (lf 778323)) (node (lf 9335178535360133824700) (lf 8559964871516177481748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 972878684850667668) (lf 138551552344150) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575921) (lf 1080958476085805100) (lf 4362575921) (lf 4362575921)) (node (lf 8929278100447367282850) (lf 1130522264732368932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 8707691955289546227748) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 8707755016679445807160) (lf 13221666949)) (node (lf 846771849111306380) (lf 10201186328) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 954862082686828596) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 6789068426640514777096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401546) (lf 11544059948) (lf 9076870070726705397868) (lf 918828891648401546)) (node (lf 93091568025198314593337364) (lf 11543429164) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 954868679890862144) (lf 134704738771141) (lf 134704738771141)) (node (lf 1103514964915290292) (lf 1062926485121531916) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235077) (lf 1008911880586788928) (lf 117108257235077) (lf 117108257235077)) (node (lf 499755) (lf 783720898397323308) (lf 499755) (lf 499755)) (node (lf 794717) (lf 1130534357481406472) (lf 794717) (lf 794717)) (node (lf 3195139) (lf 8560172037099036901396) (lf 3195139) (lf 3195139))) (node (node (lf 794649) (lf 105562780467216) (lf 794649) (lf 794649)) (node (lf 1663171) (lf 819750795464851502) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1130538757541249062) (lf 15906676933) (lf 15906676933)) (node (lf 3440955) (lf 8560262117887677497380) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 7969885260326791331908) (lf 11208302727)) (node (lf 91277957943850287122169894) (lf 8264925054926368129048) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644899552838074382) (lf 864791189248278582) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058031) (lf 1044909887320358920) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222791) (lf 16107724912) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 116560312827956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 123151745400904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 8781695091172493295628) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10268893319) (lf 13086933064) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 7822239236948668891180) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 140754333827084) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 6789140491931134230550) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927599370608674) (lf 6715398548333900709904) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 47834058006599) (lf 1008901980485648430) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 1130533261190987832) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 8707908129171172032550) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1071965570347876400) (lf 1204359)) (node (lf 1035927981061849222) (lf 864770298124697616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 9298167915131978907694) (lf 57729259986953) (lf 57729259986953)) (node (lf 16108036324) (lf 1130531064315183192) (lf 16108036324) (lf 16108036324))) (node (node (lf 83572078723204) (lf 79170609111056) (lf 8781623065464292442182) (lf 83572078723204)) (node (lf 62126769446929) (lf 918817891968155672) (lf 62126769446929) (lf 62126769446929)) (node (lf 7584096273) (lf 100061330128950) (lf 7584096273) (lf 7584096273)) (node (lf 141303419363561) (lf 9076689871766028861448) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 401425) (lf 864790095440904244) (lf 401425) (lf 401425)) (node (lf 135802102669463) (lf 14227767368) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288921) (lf 8855446073854818779212) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585663037532) (lf 140747018207246) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 84122774184073) (lf 131954482479182) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 8855355984270085161004) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 1130494776001740822) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 828752495148138532) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 140753461166128) (lf 4630618117)) (node (lf 59926403915789) (lf 1080943082922950672) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 918833285130944564) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 1130538762373087342) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167751181) (lf 878307490654584856) (lf 9076861052532334362712) (lf 5167751181)) (node (lf 8929043885775664726162) (lf 1008889885857857560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 1080969471201968192) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 639588116121894924) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 105557948653632) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 14227783764) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 9298240000213807661152) (lf 1810643) (lf 1810643)) (node (lf 210014103650366) (lf 7231862348601457147924) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 761877) (lf 83572547584016) (lf 761877) (lf 761877)) (node (lf 106115624304824) (lf 810743595270570030) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258181) (lf 1130537657895387172) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 7305793448880598712356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 8560262128882793775160) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 131951596797976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 1135006070466002996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007368016167084) (lf 8559955857719852957704) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43433863553039) (lf 12886237248) (lf 1153056760375722092) (lf 43433863553039)) (node (lf 134702322573477) (lf 105564793733166) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 1008911876090413120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974963) (lf 8560117989505461846028) (lf 974963) (lf 974963))) (node (node (lf 954846693886673028) (lf 1135012667535679552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1414164371881738282) (lf 8855220876281263800364) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389369933) (lf 1130484879725854732) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 8707754996888236507156) (lf 3350935) (lf 3350935))) (node (node (lf 4362280977) (lf 116557896908816) (lf 4362280977) (lf 4362280977)) (node (lf 46734143692805) (lf 864786790799114286) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369543845) (lf 138001997414448) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 8707908128071660404772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 9076689904751377694788) (lf 13355835527)) (node (lf 131404458746023) (lf 810731500642664472) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302231057) (lf 8855301946572114755638) (lf 5302231057) (lf 5302231057)) (node (lf 131957436268718) (lf 7969822176946659196936) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1140973581) (lf 918828892922937388) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 138550545711156) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1080980466318344264) (lf 1777753) (lf 1777753)) (node (lf 7986815065) (lf 1153055654421626892) (lf 7986815065) (lf 7986815065))) (node (node (lf 12282159239) (lf 131954482479176) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 7527136367765052981292) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 1130531059349127182) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 8560027923010472411158) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499013) (lf 8855220860888101011472) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 918829987267182638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 140754334187576) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 9076897053841562697766) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1062968266563715120) (lf 1335435)) (node (lf 3154468875) (lf 8265006115321614434320) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745221) (lf 819754093462863924) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 1130538760896692312) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 1080943082922860560) (lf 8781695123058330501190) (lf 1006739467)) (node (lf 11216124835161333661712) (lf 918817892102406168) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12396716473472877428752) (lf 954863182332723254) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 140753663541480) (lf 9076770936559321677832) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724123619464) (lf 1008905283517022260) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925142) (lf 16912449608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034163412) (lf 1135023662652096590) (lf 15034163412) (lf 15034163412)) (node (lf 14020088509751603462204) (lf 9002902898769591320590) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 119307280507017) (lf 116561319477332) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575607) (lf 1008900880974069804) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1130533258909286422) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 1044925280483147812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 7305793459875714990136) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 9298239956233342550032) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7315497029) (lf 1008905279020531764) (lf 7315497029) (lf 7315497029)) (node (lf 139104127639725) (lf 140754334695542) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 83568118751256) (lf 8781713156148537688168) (lf 112711552835723)) (node (lf 29140480991253) (lf 9298239960631389061144) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 918839882871832640) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 7305649320498383061004) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704458261) (lf 105558351306816) (lf 5704458261) (lf 5704458261)) (node (lf 106115288703129) (lf 15033172054) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 1130494775062216712) (lf 1827019) (lf 1827019)) (node (lf 141304224555201) (lf 1153011674492731412) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12819030159) (lf 684626313432203280) (lf 12819030159) (lf 12819030159)) (node (lf 140750441922744) (lf 8264952088618760306734) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 1130504672680280102) (lf 7852564549) (lf 7852564549)) (node (lf 3391797) (lf 9002893903664964468772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3506557) (lf 9003056044246666379320) (lf 1543626759)) (node (lf 34637904994343) (lf 7527046284777389129752) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302214727) (lf 9298113875234985246772) (lf 5302214727) (lf 5302214727)) (node (lf 9298240007367613317292) (lf 8707538817509052563464) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81605370723237347941498886) (lf 13691543628) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025301) (lf 11677646894) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 9298167925027583557696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 8560172032700990390284) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087250813060) (lf 112163272884296) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056381) (lf 810742496161595436) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130504670935449612) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 8707908119275567382548) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 138548129792016) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 864786791738638382) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 138004682096688) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 9076861023945032040484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 878301992559493136) (lf 9002983993249698086980) (lf 40133852274697)) (node (lf 1071952929991475342) (lf 8264952076524132401176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7584096335) (lf 954863182198407222) (lf 7584096335) (lf 7584096335)) (node (lf 62129856946281) (lf 7305793433487435923464) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288473615) (lf 1080971124496269356) (lf 3288473615) (lf 3288473615)) (node (lf 65424633258023) (lf 123157516910646) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603545) (lf 1135030259721961544) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852597305) (lf 6125057700878335901710) (lf 7852597305) (lf 7852597305))) (node (node (lf 13745439023113) (lf 112163272900684) (lf 13745439023113) (lf 13745439023113)) (node (lf 499757) (lf 8265006130714777223212) (lf 499757) (lf 499757)) (node (lf 141302345474265) (lf 1130493676355878932) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375389) (lf 972859988790083606) (lf 3375389) (lf 3375389))) (node (node (lf 1026915284114751620) (lf 810727102998806544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457193447558) (lf 954858784151945262) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577781927) (lf 1130533261996294212) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 1071957873766367280) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 1044942872669356080) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 7084369458605781860368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 954858784286212142) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 1130522267014070342) (lf 7584161865) (lf 7584161865))) (node (node (lf 9740205143287027277830) (lf 89619861979152) (lf 9076861041537218084932) (lf 9740205143287027277830)) (node (lf 62125695688749) (lf 8855256894083166552088) (lf 62125695688749) (lf 62125695688749)) (node (lf 5167980561) (lf 918834384776822838) (lf 5167980561) (lf 5167980561)) (node (lf 7584210993) (lf 9076680864566774104072) (lf 7584210993) (lf 7584210993))) (node (node (lf 1140957193) (lf 95662746656814) (lf 1140957193) (lf 1140957193)) (node (lf 93696104703966975552176150) (lf 116561118134336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106505241) (lf 1135019264605536332) (lf 48934106505241) (lf 48934106505241)) (node (lf 1693418338862694456) (lf 7969732108252646506510) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3825410069) (lf 1135019269370642508) (lf 3825410069) (lf 3825410069)) (node (lf 16980123837) (lf 1008900880974020652) (lf 16980123837) (lf 16980123837)) (node (lf 140752589652184) (lf 1130512368053829652) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522845) (lf 8707908120375079010326) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3178857) (lf 1108013059601662000) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1008885487811231760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028745) (lf 9297978767246163886132) (lf 7047028745) (lf 7047028745)) (node (lf 62129722662957) (lf 1130538761970434152) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11476787339) (lf 13087473688) (lf 1153051260267364422) (lf 11476787339)) (node (lf 3691405331) (lf 954846689524039704) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 1080963973643943990) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 9003074032256896827400) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 878307492667850806) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 131955086458956) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 1008922871206690900) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 1153052356020912142) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119309428007049) (lf 131948912230467) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564847) (lf 8855392013067104190508) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 1130504672546062372) (lf 1925283) (lf 1925283)) (node (lf 3375405) (lf 7305739405685070168100) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 1153029269094957112) (lf 11074117765)) (node (lf 130304812884133) (lf 105563317338136) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 918833285802065972) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 8559919828922833928200) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 774698310208405636) (lf 1008895936929988632) (lf 1153052362060709992) (lf 774698310208405636)) (node (lf 64325255864341) (lf 11543314476) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530389) (lf 1008911876090347584) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980628) (lf 891789696731316236) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99516071190675) (lf 105558888177728) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565532881048) (lf 138554572243056) (lf 105565532881048) (lf 105565532881048)) (node (lf 1126021967398977738) (lf 1130522262853320712) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1157563658807279808) (lf 8560117993903508357140) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 122058542596238) (lf 94567664025616) (lf 122058542596238) (lf 122058542596238)) (node (lf 680003) (lf 7527091332868290822190) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1130533259983028262) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 9002902910864219226148) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 9076870042139403075640) (lf 4765048839)) (node (lf 61026049810471) (lf 7527055291976643887128) (lf 61026049810471) (lf 61026049810471)) (node (lf 6375989263) (lf 9298239976024551850036) (lf 6375989263) (lf 6375989263)) (node (lf 7449731119) (lf 8560036922513145774088) (lf 7449731119) (lf 7449731119))) (node (node (lf 96216999387271) (lf 15033172035) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759972) (lf 12080185396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 1080976068271767624) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577872054) (lf 9076689873965052117004) (lf 16577872054) (lf 16577872054))) (node (node (lf 10256632912558071889926) (lf 116553870278723) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 2056371) (lf 7084369473998944649260) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 1153056754470141972) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 95662746697774) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798663) (lf 1130512370469748792) (lf 7986798663) (lf 7986798663)) (node (lf 3293509) (lf 9076680881059448520742) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 972886377069330480) (lf 1335429)) (node (lf 819750800901554310) (lf 8264961079325340647440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899528713) (lf 1008901980485763118) (lf 4899528713) (lf 4899528713)) (node (lf 131957033582820) (lf 1130537660177088582) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 684626317392527492) (lf 954842291477438480) (lf 1153056757691367492) (lf 684626317392527492)) (node (lf 35737416605713) (lf 864774697110732824) (lf 35737416605713) (lf 35737416605713)) (node (lf 7584096329) (lf 8855355989767643299894) (lf 7584096329) (lf 7584096329)) (node (lf 7584161841) (lf 8707754990291166740488) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288473609) (lf 1080959579020197934) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 138551351017536) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385289) (lf 1008918473160179788) (lf 5973385289) (lf 5973385289)) (node (lf 2056435) (lf 9076536752677232869390) (lf 2056435) (lf 2056435))) (node (node (lf 5972893705) (lf 5772001347) (lf 5972893705) (lf 5972893705)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1130538756333289492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277089) (lf 7305658340891777351716) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 1108015258624950320) (lf 4630585349)) (node (lf 26941055082509) (lf 954842291477528592) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 864790090273521716) (lf 5167996939) (lf 5167996939)) (node (lf 68726792429613) (lf 1130538762238869612) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3020038157) (lf 819744752580083736) (lf 8707908156658962727000) (lf 3020038157)) (node (lf 16308936883) (lf 1134990677303214104) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 918839882200711232) (lf 46734814781461) (lf 46734814781461)) (node (lf 64329148440629) (lf 9076897037348888281096) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12013707411) (lf 100061330038838) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 15033172046) (lf 3825655833) (lf 3825655833)) (node (lf 680011) (lf 9298239993616737894484) (lf 680011) (lf 680011)) (node (lf 210014640652382) (lf 8707538824106122330132) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972878684850667656) (lf 1135039058432458864) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543153) (lf 1135001672419557420) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 1130531060825522212) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 8781478931584518651940) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 9002902921859335503928) (lf 13221798021)) (node (lf 1062952877763674276) (lf 116558433779736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 98961818501172) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 7231790284410349322248) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 11678277678) (lf 1153052362329145452) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 123156845821996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307415701) (lf 8265096213702441074752) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298262528114529304756) (lf 1098955282677366796) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136316053) (lf 1080969474624847936) (lf 117110136316053) (lf 117110136316053)) (node (lf 516147) (lf 7822203208151649861676) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1130537656016338952) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 9002893894868871446548) (lf 3219847) (lf 3219847))) (node (node (lf 532497) (lf 9664266256) (lf 532497) (lf 532497)) (node (lf 1728707) (lf 8264961095818015064110) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 140754334040102) (lf 15906676901) (lf 15906676901)) (node (lf 3473723) (lf 8707836070477622345764) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 734170311808974864) (lf 8560181070686570725444) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 8855220865286147522584) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231113) (lf 7822284278442500816950) (lf 5302231113) (lf 5302231113)) (node (lf 131957436268774) (lf 1107960283043069960) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 783705509597364358) (lf 16912769148) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 12080300084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 131948912164936) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986913385) (lf 9076842996352382992396) (lf 7986913385) (lf 7986913385))) (node (node (lf 12282175639) (lf 123158389325896) (lf 12282175639) (lf 12282175639)) (node (lf 4362575925) (lf 819749695953223724) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 1130493675953225742) (lf 778327) (lf 778327)) (node (lf 3162383) (lf 7231862349700968775702) (lf 3162383) (lf 3162383))) (node (node (lf 10773348923200854310916) (lf 7084333429808762830864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47833655336967) (lf 1080959575597318190) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577798375) (lf 1130534360702631992) (lf 16577798375) (lf 16577798375)) (node (lf 3227975) (lf 9076861025044543668262) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1098987168514752560) (lf 1335431)) (node (lf 8486322024707295297670) (lf 7527136352371890192400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286981) (lf 7084369478396991160372) (lf 5973286981) (lf 5973286981)) (node (lf 7449976939) (lf 1130533263338471512) (lf 7449976939) (lf 7449976939))) (node (node (lf 83572548509830) (lf 107212048089104) (lf 9002983994349209714758) (lf 83572548509830)) (node (lf 11216124835161333678124) (lf 83568118792216) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12396716473472877428808) (lf 1008906378532208694) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 141303419347177) (lf 1153030365385375752) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724190736521) (lf 107214463893556) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 704584) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973286937) (lf 9298167931624653324364) (lf 5973286937) (lf 5973286937)) (node (lf 1711436585663037500) (lf 9076680867865308987406) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 101715094462613) (lf 138549404860494) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 9298077842039919706156) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 137998776008726) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 882795691481890852) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3211631) (lf 1108019656671526960) (lf 2483200005)) (node (lf 90671650296583557193433100) (lf 1134986279256702992) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1053954476615417994) (lf 98961281581108) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091627) (lf 140754334629998) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81000834017446539126980612) (lf 83567716098072) (lf 9076870059731589120088) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 1080947480969527320) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 1135012667535720512) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329169461) (lf 6051207673089068548108) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 945853788350218387) (lf 107215269199936) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106115288719541) (lf 123159530176596) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130480481410842632) (lf 1810635) (lf 1810635)) (node (lf 1720439936224313406) (lf 7305649324896429572116) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 4093812749) (lf 7084234350616960499728) (lf 4093812749) (lf 4093812749)) (node (lf 1153027620231151800) (lf 810743595673223214) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1130538757407031332) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 7969876235535350530084) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 9002983986652628320312) (lf 1543577607)) (node (lf 1062952877763625100) (lf 138548666662936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464460) (lf 954862082821095476) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855504637150434525356) (lf 8707529810309797806088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43433863536651) (lf 13087801408) (lf 9076897093423981297774) (lf 43433863536651)) (node (lf 103916265447589) (lf 11677532206) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117540287063797563540) (lf 1080969471202082880) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986896951) (lf 9076626823570268815372) (lf 7986896951) (lf 7986896951))) (node (node (lf 954862087250813074) (lf 1135014321366990912) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564861) (lf 7084360466799689891884) (lf 1564861) (lf 1564861)) (node (lf 761933) (lf 1130493675819008012) (lf 761933) (lf 761933)) (node (lf 3449251) (lf 9002902902068126203924) (lf 3449251) (lf 3449251))) (node (node (lf 6510092305) (lf 9664380944) (lf 6510092305) (lf 6510092305)) (node (lf 97926681115943860034904130) (lf 7527136368864564609070) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 138003205521456) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375425) (lf 8781695104366632828964) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 774708755769425936) (lf 1153030369411907652) (lf 11208417415)) (node (lf 131403384938639) (lf 810731501045317656) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510207049) (lf 9298023804341949300790) (lf 6510207049) (lf 6510207049)) (node (lf 131957436235950) (lf 8560117987306438590472) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1140973577) (lf 918841537910636588) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508519) (lf 105565330604086) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 1135023662652096584) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986815033) (lf 1153056753933271052) (lf 7986815033) (lf 7986815033))) (node (node (lf 819738705199775878) (lf 138546787188803) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094074925) (lf 864785691690139692) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 1130533258372415502) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 9002749780780306956310) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 6715425569931664982032) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 8265060175009817395246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 882806686598234160) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 1108004263508508720) (lf 1597579)) (node (lf 11745468587) (lf 8855301925681393827856) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 7822239241346715402292) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 140754334449752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9814001136676590682123) (lf 1134996725959720976) (lf 9003056051943247773766) (lf 9814001136676590682123)) (node (lf 1466419) (lf 7822338305145354944536) (lf 1466419) (lf 1466419)) (node (lf 12396716473472877395984) (lf 8265096208204882935862) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 140753663525096) (lf 8707908112678497615880) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731948684) (lf 1135006073083625524) (lf 9731948684) (lf 9731948684)) (node (lf 9076626847213796245654) (lf 13690847308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866671256) (lf 123151745466446) (lf 123159866671256) (lf 123159866671256)) (node (lf 141304224719085) (lf 9076689875064563744782) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007063) (lf 1080980466318344259) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575599) (lf 1080958476085739564) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 1130534358420930582) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 1071946878650023972) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 7969876246530466807864) (lf 10000343173)) (node (lf 95119232770189) (lf 94568200896536) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167947789) (lf 1080962874132201524) (lf 5167947789) (lf 5167947789)) (node (lf 130307900154029) (lf 5460866824533992112136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743109) (lf 107212584894488) (lf 9003074085033454960744) (lf 95117487743109)) (node (lf 64324987412517) (lf 95669054717996) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 8265060184905422045248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576181) (lf 7969732107153134878732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801155093) (lf 107215269249088) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532897460) (lf 16107044950) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 137997836484616) (lf 2056415) (lf 2056415)) (node (lf 141303419248833) (lf 1044916484390125588) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12751913102) (lf 7822104113566684741648) (lf 12751913102) (lf 12751913102)) (node (lf 140750441906360) (lf 8855247898978539700270) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564517) (lf 1130511269750145062) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 7969885242734605287460) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 9076843020541638803512) (lf 2617368583)) (node (lf 26941189316623) (lf 774702704026288152) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214671) (lf 1008905279020646452) (lf 5302214671) (lf 5302214671)) (node (lf 1957999) (lf 738665108900970504) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105863934074886) (lf 1335374) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103915996881045) (lf 123156980039726) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834291348) (lf 9298239982621621616704) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 8707745985290935238668) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 5235081251) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 7822230229749414133804) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1130511268005314572) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 8781695095570539806740) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 8265006131814288850990) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 138005084799024) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 1153055656032239652) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9739988966106397196292) (lf 864780748316999696) (lf 8707908145663846449220) (lf 9739988966106397196292)) (node (lf 1071961176664260750) (lf 9297969744653746339864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510206993) (lf 100061330079798) (lf 6510206993) (lf 6510206993)) (node (lf 7584211053) (lf 7969876220142187741192) (lf 7584211053) (lf 7584211053))) (node (node (lf 139279) (lf 1135014320024813612) (lf 139279) (lf 139279)) (node (lf 34638307581975) (lf 131953610063926) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 954875276826361932) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852466233) (lf 738668407435853838) (lf 7852466233) (lf 7852466233))) (node (node (lf 1677910025) (lf 954875284275494988) (lf 1677910025) (lf 1677910025)) (node (lf 8389107757) (lf 8855301941074556616748) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095064) (lf 1130494775867523092) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391773) (lf 1098960780235505686) (lf 3391773) (lf 3391773))) (node (node (lf 1026919682161262724) (lf 7822230214356251344912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 126457193447558) (lf 95663283617838) (lf 126457193447558) (lf 126457193447558)) (node (lf 15503777959) (lf 1130534361507938372) (lf 15503777959) (lf 15503777959)) (node (lf 3342673) (lf 1098979471933243440) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p30185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1a90bc3c10b7a12cc1ed51938796464a90ac07b22a1484e25a83daa42317442669194a1e70f24879520f8bce13a41fb4765903a1d92906c19d241701ac04a43ff8bf60c8603783fe863f0c7c1af8320a3cb00f408b91e4a2ef1714308479f83b645da3b8c79f10861dc2904c1dd040e470404243f987960fe23bdc7a105df20e43bd42eb85de0d64175480980f62022903d20718660dfc5ab520786ea0dbc1b88b648da3078c02381f88d9704b40a9465d8da2165436546598cba164c32c52058abe480e39c8582907f216c3d5c83f0f55480635986b519a547fe8ff8aad08ea2a8a8ffc48d09022a728fec7430b0947ee2ea8200a3f3186433851f78142031a8fac6a30d9147ce35185d10d9147c61ab91ef8ae607128f6c55f0e8547ae1768340842f0e941d38216a3d316442c98670905f1f5441751e7825a05628f2c0a101951bae38687448dcf1b9c2ce86eaa3c719443a0510da21a151a2c3c3c90ab615741f445858b0e14cc2c247d390da0d543ee87d2a3c30c148efc8670f8f212c3e351dd8b2219c21dfc1d1077d476e2b9857ea3b3028406451d7894a1aaa75ac0ff0216045475a51d583ce088401251af80b646ba8e9c2f7041147461cf83b4a39f005c2d651cd8bd6472a339c5f90ce5472e1e183f4a17342e437e86fb20b142e68348701217107be01681eea39317dc33751c78786019c1fb4841907221028b8c19d22e1415637986f120a9471617382ed034a05527f4c1e50bf216b2733cfe91d1a019c7334fe980b2016c7f451c38412470633b875ea37f04d42555179881e45e28dec11f012d46462fc9190a377096433a4a3b9476281435889fe94771acc35a8a3aa373130c8ca41ef83b6103c02c81ef236f020c3c9c793236b21443b047b790861eda8d9c609040e46ae33b88268f67213c3d95179a2f246ac04151b1a30e1fe28d7c3c307ea46b604187eb2357213c3af486190c2218c40051a99bbe1bbc6f051a7884e10346a251a5843e09e28d1c4651445468623e849513a5467e6f882c31b1946763588d8ca3371ac45765199897a465e42c8805909620128cac3c92327010c1f351918d2619ba8c7c5ad0e1e1a9c2a35179878607743cd87eb04121b741fb42d38b961a4c38f865305a6113c8bc865483e7076c89f81f2a31b0e4c1d8484990b21c1c3abc7571091462e1e083d8a3131e448c3c84f0fd5460e17b8af8a303076c0f7517f80d602428bec9b5066a2732795c18502fe063479550e784f219ca169d17f0d26172c38f86550ca61c7c34987410afa15ec3a183850b960b4c22985450cea44b4873911d043e45f2169c3850b96030c22482430d4a1b1c36484c50a8e0d8c16983b48d4b1c3c35242d385a6446c16e836b012e184c8c091831ba634fc20c91858222273a8c1c68f022a276a8c0cdd91a9237ec6c48115030a106c4dc517f8d26172c38f86550ca61d0c3a083850aba45e42bf82430a7e19d489690e7223a45f636482d306d545ee1e085b508320f628bcc743070a19d489690e7223a087c36482db04991a963528546a2ef0b0c2db803703e145d6362872881a304b40aa40cd819a002c06850f7874a43da35ec6c10d7a16b28b9c6d90e5d1cae1bf86310e350efe0e481cf152105762b2872a82af055c006815c877b078c02085d305b607fa04cc3bf06ae0ef204bc0990012025a8b8c06b012d1d3e02683e28e9b001c3a7874ca2a701e48a9516f8b8e0f828b6c1e5062208528b5c5b703dd45a62f98214a2cf158422b51658792078c02780248eeb21443ba4835909e20d28b1c5d5009e0f923f3c81d0fcd458642887928dd31a8c37447998be210023aac7550f31457e0558024902320e440843fb87960fea8aec6190cdd456e0f28216a2b305240a68024a2af168c3645155843e09fa8a9c5fb08030f2c2005151879617fc200514f8c9611528a6c7e30edb210c3b6514b870e0eea8a4c7e50eef20e43bb4831908620c23e0c55d08a51d763ae87c0a28f1c34395514590a21f82404c5ff04291fde43188088eb31d643fb47a990ae1ea28a1c80910c6214a407c81f101d45063ab880ca27f1f9c40e8796a27b159422c513b870a445a89cc7bf10961e0289bc7e110a220a289ac6b306f61c62899c6190ca944c610f827aa25f17bc30546158b221b92309c6130b221852896c59d0b4619ba895c5910b2619ba874c57121d144a63ad885ca24f17d4372415182a20f7c26f510386fa440a892c39921fb0cac87e51238ade1ccc890d0e310a5447e2b886630e5d44761c283b4a2230de4888511b867a437a88cc1e703d20daa88bc21f04a5445621a8546a2271c341c686510e5944462ac86b30e31443e1c890fc8eff215c3bf50ffa1fe0ec2886c13503851ef642b87bca2170f341e78546a21313ec25184c0a20f128c27643fd80f20ff2882c62b0475440e2ac862b0e354406155821f07120daa87fc8550fb143f61508304a1f7156438c50f9829e06c287bc16f038543d62e2860aa1e717441f34677909e1e6a33ac6750b3619da878c86d07621f6e3ae87da8f631d743d850ef8cca1b6c39850ed8cc615c436d872ea1d71cd413788690f5f20fc3d750e98cc61cd2873c39f0e851eb643187aca1cb04b4012485590ae2152871c86310c143861ac831aa1bf0e0c1da50dd8712093a3c2c86110c61f5a3adc75b0f09) (ReplayFast.packedGroup 6 0x10e421f84411f6a3f0c95ec5cd07c93f56347868d1fa949ce03583fb241a4af493992c10b0a2c4c96192bea58b4ae430952c187f62c4c962846525823c1a962c3251f323c147df83af08d215e46598fc501324b0e34a8612a4e749cc58952c18af22c6295fcf0b1e0a11a47e252bd812603c48829173023e11349269179a2e6441495e92a708163e6c7838f9122f23f3a95ecf991f1e3c147e183af04be017c34687b30bb2474a959c1cd19d949ce9599272a57744b43f552b98e7e026295bc3a523dd4ad61f385d11e194ace232927b9e0e1c0478452739f7e1c047e0525ba41e288c909846524ab3be40d98eb2a4273af40d98f36a41f03fc0858eb29e1711942318f0a81bb03743b88206a20b44147df840d1f99482629d84d88feb1fd43d28206a2f317ac1d7825f0d1a1eca8bac5f9042545ce8b98fbf08063eda8b9c41708163ed28b5c5750a45443e7cc868f1f814416211840b1f81415607f81151dfd218e2f4917888d7017c235485780b248223f0c5e10fc121462d8927a909f019c92a42d38c320b4a425c37f2209210e02a928a90731a04939482580b2489a411c3c3241d207e033925a903b1bbc82a481b83b645aa40cc70d22e9205e2b7917282a315840a841ed83b607b20f8c1db03e10f5e1e083d687bb0f041ee47dd864e443a105c1dd041508160ee820487ef0f0c1fb420783ba081a3eac41d24251e1e3ee87868f9f207c3e7409f903e027a3b9c7d50ee51d4e40e87528fe720743f947bf90961efa3e6c8570f991d4642b87508fa3218c3e847c390c61f0a3c7c8390f1d1ff642187fc8f1b210c3c6476b90a21daa3a5c84f0e95163e412858e902b208c2c74531903614c2409c8170a611f4640985308f9f206429847cd902a14c21aac7d106a91f2e3e683548ed31f3c1aa47518f960d5204fc769013d001e3a880068e971d2c00347538ea6001a90dc71f0b96486a958c5eb00ce4abe23291caa55b17dc1fc525d80c24972955c1a7012d48b6033922ca48f104c923421783ca085a8fdc1e323f5475e38791d6a37f0f3c8df51cd80ce47320aec70d02b91d3e1e4874ea5530e7c88e516f879245ba355c70f0d55089e0f3822684270794109421183ca084221bc3cd086d08060f1820083ff078c0ff41fb83c607ea0fec1e303f9083e0f2820e87c70f241f143e987920fa230fc7110c3d1ca638687288e4f1c3439347258e1a1c9215ac1e9056912ae1e784aa83f3078c0fc472d8e1a1cb287dc38121f50f961e483e487c30f241f0522b80ee48aa8b1c3c922c5444e2b29112a54f01840338efca54b0d941b0831aa54705a401242578ede1f7a128c25106b6095a91ec53106aa48f440c52a180de0fea909c03924254a7e037929d8bee10021ffc3cb07fd47ae1af835723d511362e6844ca53715cc29151018746440291ec81f0fa1056615b8158a36701b491e47a58faa1e92406c43508ad1fae2fa86e28fc307741308685236512de8d58608895f010c90643f582ee006c07743db815203ba1ecc039078620a44138851109e1f843f583d907b60fdc1fa84b7095e15b42168531101a13b294cc1e5042e06fa90fd21f0c114a5e1898344a47b079491e480390ae200a909c3c10b6a484a374c5fd06261ba294ac07922a14a4e25d929187820f6a104c1dd041148de2e5923690130794404521d83ba4872947c4cf034a1482946c531101b2034425881690130c44404528b8bc2489a944c07508014a1e2da85db0d0a1822942c3150dcd4a0e17886e6a47b17f491e52818bfa1b8a93fc04d01a120be08780828ecf1d9c4178608a4fb20bc3b3527b8d16182293cd1b5010914962688a9b0a4a1ce432e526b834249aa93bc0790f3120de263854687fb0f2c1fe48218b1e20dc4288820a4eb158426c483d8be20c861e5832088d7097c2f5846b24ea20f43ea877301bd49d623586170d0219a23b7c84f0edd49ce11985b9088618d2938c79b053149be12c82988f6707743d9526d834649ae01f8094a4d3133429052678cd21e943ea883ca45f171c9174005800a059a932c3af053548be267922e8f93218c3e48354a4c7077407c825f010e470410252618bde18442ca86e4a44f0774913525589c6495292fc2c70976051292ec5e308d6472a92ac3c30bd6495492dc2f5245949660f28808a2d3065404a44df83ca45a226dc4db0a6a137a2f3c0670bcd495e1c2824c87cf0f241f35255a4460fda929caf9249e2c02504ca09249e0ebc50a47b3840e0a6c3cdc7b30f35494630885950dc5493e1ce831906b20ed2926c5f323a51de64278778889b0f2422645e78bce488c044c1dd011118d630b8634a4970c341b5524984b203ba911d2230fe51136024844f07c9111e22684470a8d491e02d85e6a48b1c7c3a15243831e021a920c8511042163a10ac1e5042948fe2f891d38b8e184241dc7f30cd2207441d40898bd2474a043c0870002022291ec313042948ee1e0802f07b548e6348915ca45f0f249175219a432194a91bc6a30e3e1b1a8dad1b50fc148d60179216a46707742f48301041148c635186e2a45f01341f3522d83ba17ac104522b8be645b2914c3170dcd470e0ee818305ea470c043522784be081a2f3c3c30bce13841fb51eb874a47aa912d1450fd9488e40e87a2a44314f4228521fa30e209a90ec261040d486e32a92198b46)) (q (ReplayFast.packedGroup 6 0x3eac0d381a302f2059c1758a3308ee11947da8f371f4e3f1c16384bb13fe146c500416780ba3ddc2328f371f4e3e3c09382f51f32059c12f877b04093dde51881bf06be0d5c1d08a0f05ca3ccc36c8fb085df1a5430540db8252036c77d82ef25aa3c142058f070346069c908924d1df23c0478682eb1dfa0b1c17a8f3b1e163dda177c06f0f320bba7d6cf9b08163e6254bc06d0125283e2f7923081b7001c22683c9007a4a8406d81a30342441454b80ff0b8e0f9c1f2814f0292283c04580bb22f207940124a0f8252119c07f81bf23560e941d086e7141d3dbe0368f6d8be64a6206dd2a1000e00f409480db034e48447b785c707ce46e428d8f6c9eef307418f85ef23a53db62e38f6d007a0f941f38561089a0f247bb808b017618442d08025026e0d7c0df4f7781fe0bac0df8357074a0e8439686e70e8a283c7d94f6d9eda3ddc37986110bde3de27b7c0db242204a495081a725ae07042998007089a06fc1ab872d074246ac3a292d125a61a7c1d78b0c941f3ccc23b8465141e0be47e44f3393fa0cc450c4eb383ca17e410a802512c30ac409b40dba542001c1e4803d0252441407f85c707ce0f9406d8f3b1f25036e2b09105035a258406d808b146706fc8d583a11466074c50c40db8ac2441401e80930176036c01249618b4245dc90481c081b7129c09b84d906b20d7c15882b3055a0cfc30986c90e760eea003c0db03464954094800701b6068c759920f2542496c4b08a2312ca02347994f358976338a759d2a12426100c75d81b31e6928967b884031edd036e00381290256036c7598f031df63c1c7d68f0500ca138c7db8f09025628927dbc0350bbe4b2491283f69f5b01bc3cc91a31e113ce62b084d712bf150422940db81b620f4003812b0252257c7df8f7308ca33ac27481bf1fa60e94373495fa41e036c41e8007025604a44af8fa51f523adc7c98fad2586161275bd1ab19d9257e75b8f711ede15e4232843f19da33842ae845304af14f42bf40dba542001c0958129241e095c02e895f007e3ce42328fa501b53ce67da8fc11d7a3ea495f803525921f8c3fe910f0941257e094800702564a84907825700ba457c7df8fb71f9a3afc79c83c308ca00d4964809d024e257c963515fa4263e9623284e319d53dd627184e51f91095e75b8f731eea3dc47b7857908ca10fc01a92c909321ff43f140db9f6e3f3475f80db006a095c964412ba2e601bc3cc8fa51f6e10647e64007a2be3acc095812922be001c78392731e12289678381291df620f478284e3241e047c51252739df6010c0bc91a31e0a019427185df07ee1fc44088579247b146437d84ad2569468e1ff86f51e1d457e003915f107a468c0d19272a347457c41e8007234616149618f932479457e0038043079204a4950915f0346483c909846514462584799c08b038214ec799515fa542001c8af81a124e748f492dc465242548f6907811f144546ae2b981c0a347483c0038fad823e3eb206dcebf013a036a8afd20f2542001c08f8a2308ca3f2e7e08fbf0e023e9a7d6ca2723463ea62bc8fbe9f2711a42328fc488bf134c8794007800e117c759883d1e0a102c783812b834604aa22fc043000e171c1f383e50ac204a422f808b00de483c30981c10a7a115c34b8fcb08ca274a79dc5ed23a53cce0df81c106be0d8429e813722bd2a5e7d3840b1f51119e7b9840b1ee1001e094845f00de01b400392d488bf010c08f809285df3c2496581a724223c0437e8f0c806336ac2a34007a20a069c96b81a302f2117c1e1840d00c23dd47608f931e760bd4093809d006207740b382ef000d117e8828fc125ae484437e8fc682533ccc01e8129237906e68c58589239504a60dc806b02521e64799803f007a496a0dcc06b02521e647998043001a45cc0ce8177074a4a6c0e241b79e0a100c78141299e6600f40218027001a01ac7d691ab24e605dc04b8a97025248a418881b71e123c147598f030bbe4b248a28eff10521a3c96c41b788ca3f047e486f71f4d04a6078803f007a010c013812924a904ae0d98ef88253119422f84671f823af47da8f371f1e02741e092c903ba017c3ef874b0ede04ac09480d9037206dc132826924792a5e939806b1e6600340bb83a500863eb49598a96a58f1d2c3ef52b3838a15cc9595273a3563ccc021803d1f5a00fc92dc08d24b53eb60358faca35701ac1fd4fb9a26e4b627d7d1ab25b13eb61fd8faba58e3f0420c8fb49f4b108c20b8fb89e6701ac93983fb1e66024c04a920d01e2066c7d48f011f4e15e4205846519da16149618faf24ba184c3f7867b25b53cce03583fb24e6024c04a920d01e2066c0ca91051f523c047d58fa71e6615e403085df08ca472c3f687ef228a1ff43ea849f09323e943448439257a3eb2973d2d90b6a00e441492e5a28a4a42971cfc11e0a3e3c7cc910f0bc24a2c33b88270c124b642d88fb5089a3f0a970d2cd23994b7e2ef91caa517017c94552dd8bc2081a96dc7fd093d4b662da8608a5af3eac2068fa6a5ab3c242068f04a5a74b44887868f1faa100c2268fb8a5a33e642068f9ca59f177c34791cb259b46c424f52cb9e0e108c784477180be097c103877101bd488e911922c81bb119412f809d0bd60372964c43f22f54b1e20684031f714a9e9538f071f363e44960c5eb04be1fd63fa91cca57f) (ReplayFast.packedGroup 6 0xc94717806d249a3f44843926d22ee3f747b182eb05862b9c20187f8806700cc1179180a2a30bbc86a514d80720b0c0f8510f80824832880c06305ea08227e5c05d0b6a16cc843921121a13eb640288129eeb174c0ff445b8b22100202ed02f00ba01bc7ba90c11f96116c58d8f93880217dc34c4f75907a017227fc0c308a9116e02e806f1f26108c85a405d9eea429485a840b00ba3f7422d80410b9207fc1c484ff205e44047928069022e0254129836122363eb48319105875e2c027d6cef100ba3eb47ee51019c5e01747ee8fd11fde172485284ff01e242d481784650af24b8433d86870c1e17b48664fd1808201b47db4faf8b9207f222dc05d1fba010485a81fd0b92174c22d90c09f5b0b647dc4f75a18201747ee90b50df6434438083bd20c5127e8b088290c11017685a84ff00ba045c0f58251205e3bc4117849f214a102c563449f80d24a743cc902f219a1a1c860869908462e2202ec05d1f163c9485a857900d6127c02f80611d6f3fbc3fcd1512149127e035849f08ca11a47d790a4893f01ac85a849f21821e64852840b1625127e27f80f1216a40bc211868f259e127c85287f90cee4a2c7ba405d9e4a42d402e90c10ef23adc2058fac9d6f15e40af8eb68ef311947d6405d89fe03c4792805d216a15e40af902f08461de4852806f1d6e11a47d7477988ca4b3a002c05d0ede1de400280d89f8f14ec2bf4a318336482a27fd0b5205e28c48528fd11fba13fc0138043007e00f48438f631de2101425a822f1f8d41560d98ef09fa712d49484fd1808213fe27f8fcd80d6024a518c4ff00d642d48178a31004e010c020803f007a421c7ee8f631de212d41178f93083a3f1a7c9c799218128c627f8a3121693dd67f788091ee928c603580910336418c5188f929f971a147d74a3180d61e62122c24503f113fe27f92a1214913fe27f90b51f1628c479244ff89fe3bc401e8fbf80d2024a177c5ed05dd13fe85a84ff1f7e3c927e4c04104a13f1e2e09181227e4a427dfc069015a40bc04980430082421c7ee8251045e105c08489e49f7306cc7b14fb78be6172410a821303fe44040fe4fb58baa07fa27fc097205e03cc06990b503663d8c0d09063075e13fa7d9c385076a286e1b0825289ff06fc8d583a1142a287427f8a1a9f6317540fe4fafa53a43327d6c83d21493ea691790869f4f45447f74a3181fe11945184fa58086024a7c9c70121813e46192831f05ea2bea7c7c6fd21a13de601d85b70c1220a48a291612316460421c822923c93dde347902e9eeb1c04831415980764a440f884ad02b11ffe2f087fe88b71bec868445588aa14dc22d47f58bd6019c13084630fe93dce2f580670cee49241034f718c961a62504c5df081a472c3f791870ffa209c5044f6f84ee17e48ad4f6b84ee45d241bcfb910211aa625486a9026d132e26588368c3b0cec1da40a3848618740514f69873a0eda0dcc035087e06e23b4c7ab0ed106e624d87fb0ff245148c381b89e6f17f41094f0fa28a462a786c13700493c2636c8cc49e0f098c3344f058e461962781c59b0ca5028e051822681bf017406f4f0180da454277ec5b9013a00d411980b7229a462a77dc5ed24713be621e917a893347348d884989463138c518430d861a05da519c55b09ad1ffe945868f1f5d036e2ae8450800f036c03680070ffd204601a92c8836f1a8c3f541298b7a4a4206dc0db000e04a440881b71df5289689b83d693ff05841fb48118252036c95089ff000e06de0db88109413126c3048439144927fe7b884651e6d20465248b1702c22be23ffc095007a46f206dc00701b604a48d585228fab010c3b9c5c707c914660c08a4c893b14f42c1412b82021dc206dc0070256036c9658f07107a102c782412b8256010c235c06d0129119e2f7861081b7001c09492a1220a025c078812b0086171c1f2843908ce3eb408f844d01b6102c7c88fcf08d608147e840db80ba3e3c7d48fc304be1a3406d8f93040b17b430840db81be12743b987fe800f04a406d8519034e0814003808b0fe23c0477f83af1df63bf417a9252800f1464102812901b6001c01e8a97034e3c0477d8efd05ea3bfc82a8a08840b14640d392a101b604a410287d48fe306fc1d283a7041d1f567d38f99075e2c04374c3a1037d146695086e91e0a04a477d8f0709c6146406d857919f2161467592c31e151ba628c81291ede04a406d92a10dd2119495386e908ca3e940308a331ed11ba67d491ab1631146695080db000e00f40bc81290faa27fc77d8f091e0e3c142ef84e300ca0fdc3f888110af248f428c8f0309661bd43808f0d1e1e1ba47804a258b5e0f924ffc7d52542036c09489ff236628942328ceb1df23e942748fd29df33dcc2708f78944b3dc47df8fa91eea46ac67c49ff840a3f2a3ead2a101b6001c01e8179025228940d089ff1df63be47848efd1e0e3c142f0806709c615e41fb87ed0fe2451440887d5247a3c0a79bcf6900be3dc4519d2c11ed528964ff927b1e0127fe95080db000e4b8c102c465162506de1d281be82cf029406440db800e04a406d92a11f563dbc09581a3254206dc7d5803d02ce022c10289fe940317bc92849ff838246ac29d85330ef7137428e4205a2ee167c2d085ed1f2607048d5853b037e0d7c09b802501762c7c2418b2e82cf28940db812b01fe))) (q (q (ReplayFast.packedGroup 6 0x4be2d185930d99037e86680df218204bc77884b50ece3f7481787ef8b6e176c342849f00651d9e86680df218245e43b390b50fde1d9441684b5219a037c86085db25b2182484385af0b66013c86884cd07cd1d9e91c87ef0eca20b425a90cd01be43042ed92d90c12421c2d785b30e02013c868876720c51fbe02e8ea90fde014c02c805b1d6d1fbe25a805d1d5204bc77880290206020a3b3c2db03fd162e02783e689a71d9c04144b580ba3aa406f842721810f660058436825f037c860805d1d52109c06f90c1096a3f742db90cd0bb60f640978765105a472a1ecc3d9214a0174754805700b23e2c94a8fee825f04bc02e8fd11d5112d6097805d1d5212d4792805509a603dc04144d3896a3c9486680df2182176c3af8765106a20b481786850c12162c2348f06896b12d47b1812f07b2429406f90c100ba3aa4050807509a63e9c3f780850ebe19dc3fe47ef80ba1fbc7544fa780ba061475444d387b2429403a84b500ba3aa4078902f09a61fbe02c8fa689a7433402e8ea91ec60614043875f0cee19847d344b5808e078c09783d9214a0f2c86680df2182176c02e8ea90fde3c940508075004a04b47c5805709a6020c3b2882d243a1a0c96c8609210e16cc25a90d0a43b0174754804707b242941e581e30fde3c9403a80a1004a04b47c58057025e134c041875f0cee037c86087fd80ea03bc20082590bfe487a3f7c047025e40bc02e8ea900aa433406f90c10bb61a1413180f901061d8c3b287b7105a0a6496c86090452421c2d991fb05c64342097c0df2182433434187ef025e4874269c05d02223aa2097c7ef07b2429486684691e4a028403a80ef04b21ff402e8ea900563d8c0179087005a3f741ec90a50baa43342348f25014201d48b2812f0fde03bc1d380df21821a0c01385db1c5e18242d990d109a60b8c32e8201071a470611f836a8ffb000406f90c1104e19dc96e8fa68fdf433406f90c107b2429402e8ea9005e421c0168fdd0d0600ac7b180270bb603c425a90d10b661fbc3048469105a3c943b280a100ea021c8b2817f23811fbe06f90c1004e0174754802d1fba00bc843802b1ec612d486885b301e243342ed86830c1220ac3fe849b0872458a25ac5d509a60b8c1f480c304010f6602e8ea900b6433406f90c10bb61fbc0138049008a421c7b185b524721824973882d096a1d941ec817d010948e606f90c122f2433290fd2dd1fdd487634c8a34a41f1bec85a474f899e1d3a8e5c60922f31a148174fd18106043c81747ef80ba3aa402d90cd01be43042ed868308c614947e88111239616bc2da85b300561fbc84390d11ec61ff4269849b08720fa27e8c05d1d52433406f90c10bb6118c08891ae8a4b176c34184631fa1037e02e8ea9205e043c29290a5048a433429290a5205e037c3fa8fee81bf483c84390cd0a4a42942f1805d1d52037c7178073243a3f740169178a43b013c7db5213809a117a907d0cd0a4a42942f1805d1d5200bc8bc5209a2ee43427d4c05d1d52109420d8fa9216947060968f8a8cc3179490e4525a2e6037e81790cd00ba3aa4792826301f2198483185250cee1dbc8e08fef24563e2c23480de8a4b1984831920900ba3aa481780f900aa1d7c041807f048a429402e8ea924ee1492904c05d1d52009c016802b1fba3d8c8dec5c90ee30b640ff466180ba3aa481780f9219a1984017802b210e3d8c91790b503261dc43af8425010d1dc602e8ea90cee461c8e092091fde1dc4852466180ba3aa481780f9219a01548de875f230e482433090a4a413091492e51c18bca20928bfc2c522fd198681790cd04c6017475480f900aa46f43af87630f6e499433b8661244e1dc47f751bd80ba3aa4041807f0326060c0c590b51f163d8c93b922f214a102484351a38b82462a8bfc5bf03e145ee2f18029020e45e623191ae8c3f10cc30f517585560c728b9c5f12511457e10190631f160c7c17a8af8a26f020c8e082069f73107c85a4f6d8be218423fcc05d1d5205f493b8f8a8ef34a4c868477180f61e62292c17f1f1511ae2ff8212848b01742078ea8820301740bf8ea881bb0b5c122405d80ba037408090a500de00f4292410181ba00f402e810120c6069c3b885eb08d63fba3b8c0dd007a01740809063034e40bc95580f1022e0254792806d08ca1dc47f745258202418c0d380948a331a3c206860881bb3bc402e810120c6069c06e80951de240bc0218041210e3f74128822f0a310376817810d00a601bc0368069214a3fbc06e8f248a3310fc22a8ac8825706748bf41018202149402e8fb91e4a1de43fc902f023e00f49068f8b0a32022c0958f6d1fdd04062928fb91e4a1de4817810113a53ee60348fb9007a045c0494fb980d201749368fb91de1440602080929fa3487c8e54fcba31644dc30445258a4a43027b9c069022e02847b94525a05e017437e90d12422421c3fc84190d1e20dc778803d25b220ac3db85251fba174c7e58fef00da024c0fe80f104520ebc14e4fcba05e017437e90d12422421c3fc84190d1e20dc778803d25b2209c33b87ff22023c947c5879f80d2045c0ce80908a4b1fe4817805d0dfa4344908908708321a3c96c882922c243547e5879f007607c47b182b70666068c29247f98ff243042ed85df1fa11fe63fc8fef0bd617947e8d0a5253e43323fcc05d0bb2) (ReplayFast.packedGroup 6 0x3fbc2f5805d1d52016401580850ec21d7c3b28677105a081c12c812d05b643442d9815a825b0174754802b228a0b5c0ff804f008e421c4088ef081ef040406f80cb01ba3fbc02e8ea900b2418c07b812d1ec600ac0428761228a0b5c37e90d1040a16d4843804f03fe07f416a82e1019638bc0de836b047e4152102c0df019603747f785eb20c60174754810100b204b47b1802b010a1d94416885704b2056e30481598cf619d2096c2111f1d040602e8ea902020634831410180ba3aa408082d9030a3d8a080c17902023e2c0968fa71ec504b607c81e30196012c096827503fe07e42cb802523aa028412940f980ba3aa406580711f1605fc065807100ea429402e8ea90b1a430420a80f701be03747f785eb1f1601640ac82d91ec600ac042875f0cee081c093922d072e0174754841500b20b647b1802b010a1d7c8c391cd08c21d843ba82db21a20adc0a284b101f1056602e8ea9019601d4852858d2182105400480df01ba3fbc02c81ff0b5e17542e9908721a200bc57380850ec21ad497240f980ba3aa420a85eb078601640ee80cb01a6037c32f82b705b20b6c7b190d1005616cc04287610ebe1d943ba874d0cee461c4168145040e473428c84b9043a117413787b10a6103de06f80cb01ba457c7f740dd80e63daa065c15b04ca01747548f2500aa03dc843802f106a020c3af867701f203747f780cb1fba012c8de88248197017475480f7210e00bc1328f2500aa20d40418761228a056c07c80cb034a42d490b845f032e3e2c0bc832522c204e406e8fef230207c41bb902f0456498c17d82ff0f921eec16640cb84ca01747548f2500aa03dc843802f106a020c3af867701ba3fbc102815b04ca01747548f2500aa03dc843802f106a020c3b09161228a03e406e8fef0b1217848c590c108720b7c7ee9181045240bc0198ef1008a056400d81210195056e831826500ba3aa4792805501ba3fbc0c6815b1f160bd4134415b84ca01747548f2500aa03dc843802f106a020c3af867701ba3fbc0ad90a50bd608120adc15b061e03e4096877980f205da187c05d1d52418c0c682651e4a015406e8fef05e209a6931902e82b7418c132805d1d523c9402a80f7210e00bc41a80830ebe19dc06e8fef02b63e2c40f91c3214a17641fc415b84ca01747548f2500aa03dc843802f106a020c3b0914501f204b40cc90b5242e434422f8269061e03e43bc815a84d3117c132805d1d523c9402a80f7210e00bc41a80830ec2458407c82b704d11de602e8ea901ee421c01782651e4a015441a80830ec245148c5916101f2012c0228fdd1de202d48c0445f84ca01747548f2500aa03dc843802f106a020c3af867701ba3fbc2c4820484d307c41718fdc84cb037c02e8ea901ee421c21090c10bda10241fc90a481ef03e406e8fef00ba3aa4792805508be03dc85a922f21823c1c7ee802d04ca1de425a42658b6e00b42f080550ec21d7c8b08677103607c442192dd04120a841bb826504d21f243d3823a9e0f03e402680f7216a133c2ea83e681ef03e4792805d1d5203dc86080fb1f523c1a07bc05d1d523c9421480f71e0f3c1c02e92431d513c1e06e8fef00ba3aa4792875f0cee3c1c412d0c1108640ba22fc0f9009a3c1c860845f21a2483c78390c101f2013422f90d10b6603747f785e100ba3aa479284cf07ce17547ee8f3b0f3a209279dc05d1d5200a48b0917f03e2418c15b81a502ad2096412902e9e0f3cec06f4eb7808e07f2102d227205d03e67b18205218203e481748358ef23c923fed18b0ff348948e6458b8baa162a07cc0dd1fde0174754802b1e4a015407c928b0f461d9425ac4270105081602e8ea9005603747f78f2500aa08143fc90a50bd640bc07c92270f461d942078082840b0174754858d1fba00ac7928055205e03e425a90d10b8a08123bcc05d01ee3aa22c6c5c9040b081406f44b58b7e0b2403f879303e10b7e02591bc81bb0b7c86080dd0c2505662e08158861f0174754802f095a13447dc929085bf3c9406e805d1d5240bc07c81210d1e276a16bc5af0baa174c3bc908685a301dc8b6427580960b7c3654153802a054a108c04b0ba60b8c0ff418b80920f8a0c1c5b700650376792902f01be0374860869521a9037633d805d1d5203e406f85f900aa03740c1818b106a3f720c5c05d1d520844023804f00963bc48438f630842062c0438761228a2042108c0df0bf2084c12c867b00ba3aa40c6805d1d52084425a418380ba3aa402a807b00ee42947c584150bbe060c043875f230e4aba108c4150bbe021c3b187650f6e20b414c8609045216bc0fe40dd80ba3aa433d80f901be17e402a8e2f20c60b5c1089259042a09d413990a5002a00243b38fdd01ba0dac16882b50b2a07fa16bd06300ba3aa433d80f901be17e402a8e2f06220c3c1858f8b05ae09cc106836b0ffa009c75b8fdd008e013c0258ef1210e3d8c04e83c1084216d409380830ec21d943a6882d0b1a182275bc05d1d5220d63b384b48ffb418c02e8ea901f2037425ac4012149037602e8ea900aa1d9c7ee80dd096a3bc23b3c5df082a1d9a16bc30b061e037c2fc805d1d5201541098013001201ec85284150bbe0b5c7ee8767805a16dc26942d79c5e0b5c25a8ef101ba470225ac5df00ba3aa420a802908ca46ba16bc1f903fa0b5c2c9822706d5)) (q (ReplayFast.packedGroup 6 0xc1a98ac5cf048e07f290cc5cb24314c4e16481f0a6230adc32e530f80ce149225bc0090801081e25b8206a61b16d420e87e0a617030c3295309807617048c053078c9603228e7c019239d491e2319246a4371a5c90d514d8b824532982c0590fc14c0e30c86930ce14c063478766a5ff011c97f476b8b861daa97fc5cf049207f297ec6e306394bee2e0803b236f46dc8c04f6f8b621822235c5591edd01ee03d846a8307060c9718298a5f3097c55f517b881e45ea938c26124e21982941c677250648b297ac2f515a500ce01d85c125ea00ca97bc43f006a08bc2e0918108064bd689f918a8007118c21f80028ed71a5c306449b8b9a010c1f240b7858a2b02001c403006a126c0dc87fb00061dac05b52f1849a19624f1d2f125e6278c1438a1ea5e70a0c14589eaa5e3277c97889f4a2af455c32a52f1852227ba923c5e3235d46b602d91ad248d047607c811ca5df10fc58852ed8b46196a3b3c05b0ecd4bae03387e08d97013436543f780b60fda974c6191fd10c4e18986e4832712ec1648aec810b016c0c9808495c7166c32d479385ee2b8a03fc79300fd05f602b817d00fd027604e80f3016d134e02d868b0b6210542ef84d2a5cb46d40414efd88863bf2419c8330fce462a971d1610f694b8613180f305314b762f98212a5b709842f2805905321e6c103449f893e206a96bc73705fa09b240cc5630716206231cc6390c8616b296ac5cd0b961352969c56b0a9a1f32968c22504fd4b261e483cd08a1190632086370b59035610d80d525914b3e2ce85910d994b2e1d2816f037d4b2614292c78736199c87552c1874a05d40df52bf83a221fa289c5130a0a2ad295ac403083639ca959c61b086d32c625184fd098108ee1b88283047510ee297843b097d0a062388cb084fb0a041b0827c8477086c11d52af8c8e1142955c331065a3062953c7330f4e3e9e1988fa6a53b1b64904529b901621543e752998db2128c216854f0e161cca94ac6b30d6a33da92cc55f24b14a4e2a59134944711f4511528b807e024a93dc387228d49e61c3873d077549ce1c1833d07714996039820ea4c70a1c10d862d016a08ea8e5d1cb10b13cfe36c8b169d973b2c0d98f3ea4bb173c0fe525b873e446a90ec37d06aa1adc3c3885f2439496639e9146a4ab155438d42cb8db60a843e98732845708ac16552538d66494636c884921f5492638387a70e6507ee2e781faa48744843fe523d857a06ea91cd21d225206ea912c75b0375487e19e8098a43b18c42aa871ca41f438c874472b8aaa1caa904c4a309f613b2426c65f0e691d763ae884ca397201426051c3872a0ec231dc6450c7616b28e0c08d024546f61ca902f8ade40ba8bcc3950e6518761ce861ca2db0b5c276515f8ad6117a430c4a309f61b6426088610e653c961c68f24a2a315742bf50d5817e4352872c6650e69435605c8024a1a3030c3288f8aa19b14f422b50c187a2114a85ac453214b17341f35099a1fe1c62843c75d100d1efe35b837b0f7d3c962af8f24903f07ac40f5063894e04da106c20d01ce09e282ac787100d3c9639c8f24a05f1b643994fef90a644d23dfc2cd0f7e3f7642c87189fa30e042ac8fb98c421c6a7d4c3850b193e9e35a87069f1f053c35682e89f17095c22b4f778aaa18a47b7c3810e353dae0a782e89ec701cc0124f3b8d621acc61c425b84b60c0a792c649228d3c3e36d8f078f62117a16fc06905bd3bc63258ea98186094a717c551226921ae2b990f68c1f1b84150860e85ff0e9c17f48578bf60fe2421c6670e6920d64328855226920961768365049d207e0568250901f02b40dd47fd8aa21ac438c47cf8d6243ea3e5c2d70e6d1ec638387a78eae219a3a5c4a30e6e1c2e3e7886a8c1f1f4c39b458d873e0eea2c4c505213113162628546897315c41f686e109f2128c27544b18dc21cca230c57108bf0e6436d873286ab0ddc2a780b5061f050c0dd42ff81d247ba17dc55b0b010b86074827e85bf010404a42d7901e21aa16ac8590eae1c2a13ac4370a8d09a612682230ca5099626c84d504bb013495e42458b961b242d18652847f0e7419b90de845b134432e421d809607e2102c5c903f501e603c83fa83df0e7419d83b88067170401941638b92056e02081fc825b00ec8bf913f242d03de03890e481bf17ac10340cb8142033a04fc0731edd017606f80cb01f2429407b8fdd01be056c86085ed00ba16fc904405d81be056c8608205205e032c06e8fef0bd601747548059025a03dc7ee802d0226020c3af8677040e096c12e918707ee48b43b09161235e117434a83c303ba034c0f781f1006608b414182a10f960d5458087c7013e02643a5832502c60c12102c15b2182037c2f680cb01ba3fbc2f5812d00ba3aa407b8fdd005a01643078b1b0b5e171c8438205235e020c2398f0f0ec10816240848d0ff9056e06580f71fba037c06e8fef00ba3aa402c815b0cf604443b3415b825a3ddc58d412d8196037c07c8245214903e603a929c81ef037c02e8ea901f203dc94e840f214903de07c80df01ee4a748524129805e064c93c921681ef037c07b90c10b924542080c4bb025103de02e8ea901be032c06e8fef00b2040407b812d1ec6012c10882d921a207fc2d985d5210e00bc04287610df6451485a9291034a1ad4521412d81ee040406f80cb01ba) (ReplayFast.packedGroup 6 0x50862e48466a83f0a145ee4f9b80de0482764c59d0b221b1a546cec9046a3e6a28ac5150a162a32a0ec28314814d369cc934ca65b004c99650f1872a43c481744ed89da44d2a0dcfb103f61b4422a5419a1ca448492a514d85420afa185c36b061609e289fd13f229950162e986c8a68b4d14a028c64a68b1acc9a24201a3f608042e78450a82f073c4a653a380164e8aa0ac19b03851a9e88586a70a8d0c3e1bc8553061d4cae107932b00ee06a28c7d0e3102d3fbe8c78fee8f4f1e9c38447838f062d0aa09c33b01311e0e2408b2e846f1e0c11b81baa82315bc2518531198d4eae1cc93aaa68b1ac462c4fe184d63f82166c36f05991f760af87dca67b0dd438d518f86f64fe2899c5fb231d345e29e9344857f086c1bb875084731ea43a882bf04713456899861923b92ec65d88d17176618b469a4bb1976218a499e4bb19a2a2ec2225c38d0895503e1c6836aa81b173c32942b5856a0daaa05c01b002a03baa04c3df00a1501e1948304a80b1ad46964769871a19449e591128d571aac3b48c308d570cc41958c72895312a43555403874e16842d3866f275d50062d085a70cdd4ffe2b785711a3d4ff63a08fa8a75715bc9d553fb992e4fe6150935ea7ef19d481a53cd82864f329fac66318014fce01e80c8a7e305849ed53ef85620c729f6c3a127d70e141dd535f8db64d7a9f4c6470e494f9e15093db15694f960a186b505994f8e2f885aca7c3128c25f4fa789f63e9a3b4c32d184508de16182bb0ed208da3c1c3770f0512961d09320857b0af411b42b5894e129415a53df872e19942b7860e8f071df43c187c90f560d4a9eec35b07690d4e1a982b9046d493e0b7924ea7b70e6437091e10961455e2e59156a6ef4b2c0b7937726354f5e2e793d6a653011c99453d982d6418a9ebc04103fd4f5688893d3a24240ba3dfc55902861efa9e8c5910d913ed60278fb4a79f171436453cda2720b329e5c253049e4f260238f74a78f4e4c3a453818db64e029e2c39f26414f0e1ca90e8a7830dc411c53bf87164cfc39640d181a207f29dec6e720d54eee00f8011018d4ee61c586c50ac61cb29dbc04308a94ed60fe804105c94ece1c191d09a2b18c468a44ed8a5213b29d8c5c90b8a0baa26fc06d09bd4ebe0f381e504f507f6172939903f920fe41f823ca75b173c32a53ab8dc21cda0bac17502e600929d4d3a500ee09e2777d3a91dae1bf477753a98de61bbc76a53378e1e4cda9d3c045008e0baa9d2c27f04f217e410a53a3801203ba351c00b2661185635186150d8d4e8616b84eaa73f15bc37084b109fa128c0b0916ca73b44849b64eb7a7323adc172539b90a61ff29ccc2e50ba60ba29cbc3a506354c4e1559312a67f0b9c2e7933ea72b0dfc3fe53938aca191c39642fd87361eb417e535f872e438c3e1935f0f914e4602491f6a71f10f48d1426f87361994137538d8ac211429b9d373046d437e1d090dea71717ec37253898742446a9bbd37706394e1e2a1853909ad4e162b88cc6a6974d2c585537383d64dca9a3d347161543be1cb90eea707167c2d2866ea6cf0e240fa9366a7031b64652520f8732483a9bfc2ab06314c1e983824ca6fb070c03881c4a6f7214c87184b0a6f300f404753778bfa01cc109537590ca12c29b9c13905c94dc62f786e4a6df12ac2a3536d873640ba9b5c7370cce331a9b4c06b02ed4d9e01e824ca6cb01b410a46458ade43920fbc64503ed441e27e9106860f05843708306a6c70dd438c53618db62dc29afc2670e6109561c4825505c94d76325825082bb191c0ae48438ae2210a9adc04909ad4d660cf81c2a6af053c1569354a67707a499d4fb990aa3ee2866c53321990bf617e826ca54705b4951535582d2418a7e6c1b11f9a06b28b3c0ad22cd099e1a9826706054d4e42a871aa68703b49a1535183ea052c175534f838a0284998534d8d8e0ba29a5c335065a2a129a4c32d15f94d1e19a8a52a68b10d4998534381d600929a0c14700494cfe17382e9009607f299ec62b17254cee1568024a25344a438d443384f64cec13f4227886610d4113533987264ce299dc07304294ce61c88bcea66f0abc1b553358b2a1852999c8310f294cc60e181c500e203ba997c04907d14cb600d81768d4f1a9c2d6532b80da083a98ec0a7044d187e111861ea6270e941b5530f8a82114292ac62924a909561b2825483ef0e240fb821f049d19ae335866d0b5906e620181b89edf1034987452b8bc23dba21dc52b087502162098084a35b104c8d650d18abe4342292c40d0a4914662ef8518906f106441b47ff88321ffa872c39b21c94bce2b4931c8b7f16fc9894efd85124bca289c5170a2503562b880d482fb00ac0be40f381e63bf27e9c0391fa50c36099830ca44f017c91344b1873212c28d1c03b23454c0e2fa930281bf019c06f5235883e48d2080c03902014ca62e481fe9047019441150b9874247ba82bd0b90dde1bdc37a9056888b173c2224fb1809e3ec292cc38724b147ee02791faa64f15cc28d8580a64b458c226824c896315bc25842fda1c61cc417e87c8a6470a2c8c653218e76452a98fc5730e7e160a98ec4f7220d14c6216854f0a614c6e0b783a506313d8e13d827f01423d8a98cc3750ff94c5e3258252889719440ae4445808e0924100434f888a112c2a343098b964ba2183c309069e)))) (q (q (q (ReplayFast.packedGroup 6 0x17547da948f22c651342fb8ef1226253ec21194e71bae52f46e194fd84c22b82a7dd2110f49533e020806f012a4404a778dfb1f6217547da919322c6053c06194cea9f3527ca7784271bf6532ea7781e30baa51346e294cb1f6153de37b86ef1bca501470054f587961c442a2853f0a72078c6ff85d50b1644cc2668e350dde38caa79c1e3293e350c2ea853f079614e4388854522663544a778d490b16108c6a384cd29e31bbc6a7549f8832527aa61cd4d1a7a0da41b1827b298634fa02fc68500be49c23d2d26d034e0ba22c7d1e71aa1082e0ee86a10602163c3d2820aa93f53bc20d8d4900de116ca77841b1a9201bc020809507961c442a2870f0a7e0d8c29c836703c6513489985ad1c4e17dc20b8e15241a069c6cd831d1bd60be4a4f54ef83c617249f154c384c22b4a6f8d4c31be21bec6f4549b8bfa379ca4d8e08a9db00bc77c544d8e221c3c1e5944ca9d7522c6f654e99bca37ec37e8e00a9cf1a3ca4a46ed8e1e17f418b86eca9cb1c3c94054e1a80a372c8f386ef1b99479e38794e09b2b14fc1e481e30baa14e4388854522663734a0286ef1b95208ea028dcb0b66105402d948f009e149428c81131b92209c41685f5230e1d946e688230106021c6ca802b02f235fc16c84cf23cd4e2e387938aa9c7108c6a354e18bf61b8a9d6c7110e1a01746b582492759537ea4785d507921c442a2853f0a72078ca4985b31c1e386c89986f51c715376377805ca927109c304868f2925536e70786ef1c2153663889496a80b1c3c3869404a9af523c02c870f0e1a3754a6b94051bbd535e2d986ef1bc217d42928ddca4fb182493e91c6a9ab1784387870d0ebe1d948c3882d107219d433d86090dba16cc71c940585b65012a69c5f71c1153462078e08a99f36240d98d628d031a0493854cb8452523c02c8dd90bee388ca658d6304923884a66c681022649c2a65d48f0bee388c11480591bb204143cd54c98e1e1b8aa63c6d91c794aae9558c69065630a2911c6d9244620e29f1c7110e1e0f2c9f154c58e22151429f85391c0637dc1e59132a9871c0437e8e1aa98300a40158d548cfb523c2ea83c90e22151429f853903c644cc2fb86f71c6a19f402e4bef8cc62fbaa5fc4cd0d8d52f67038df91c3217dca4754bb882a10846fb54b98db22f32a5bce050812354aa5ac6d9126152ce1ae83630e1a52c61da8742a95f52bc6a38e07081237e2a57d4af1a86104c6fb54af880a107c6a253718e1e4dc2a56c423083237e2a41c4d10d8d21064208df30dfa38e2420c6f729051e8642087a0a957380ca54c6f71bc9529e6fa86f71c795296a429480a947103420c8df6a90352046f454a18ba61b1aa4fcdd91b8a0da41b1827b1c4609846ec8deb06ba0d8c1da83af178552763708838a9371bdc70854998afe1baaa4bc5f70cf152563418ddca9271a0c6ea85f71bb952462c886e2a91f1c4438781e3079217542d6548d84b219e28e4c711291a36f46f285e1250e4b646f7867b239152361e587110a8a1c3c29f853903c6523489985ad0bee523c37b8e02a91f4a1c37b8e34a91b173c2e9948d0bc21bf46e5548d90a2522e37e8e2ca913177c2f08dc0a90f1bdc6e654858e021bd46f954838dde37c2a40c6f71c3951fe7048dfb08123522a3ec5b50b663802a34c38728d151ee0338206a8f308c48c0547780be097c1034ebf84623afa971d2e30539257e2b0895f09b9081e2f08206a8eb15cca39c3a1038507ce2e081f2a7930b6c9e4516980d600fc8b4479b8d0e49c214bc06704c219843cd8296a8e301a40484103805a020a040c029020602028e3c059010520e62f591c69067110c01a8833107151be12c80dea8db1f9c1ee41f383e60f72a35c3870e4d51a639e8728a8cf0a849f84f6b85560ce47b5536390924d8aa32c3850c39518e14883b082bb0e1c39d815ca8c317c41fc53ff866243c2326c64d0d821cb29d7c57508971d2422547d384361f4c87251cb9c5e1adc8e553558db213c2927c33b249d02160168084a64f15ac9ff484382924d522dfc39b108512a62ad9326806f00dc2df42b3856612a27b1d3af1ec521862b788608c1f0e6430742cb87320b2a7c8c15f1f21218e0338862a54f0e54953545f87322f0a31cc3cb03ca18e2a2ece7f08323a62a2dc2e724260b92a2cc37f0e31515e1ab831ca6a70dd49a95455802600240675453a6da2c22a28c5d107d1513e0098009018d51362ff85aca65f113c9975445a88639fca228e98a8970d7c1ab82e6a89304c40aa544783c6511a3f7c4270fdd4cce32493b88c674ccc3195443a88641e42049090a88f079c1275445880e3a2aa21c415084241b2a20c5cf0cb550fe2c584548c7317fc31c5175a4ca3cdc8ba543d8b8a1724173543b8b8e0f9a720c11102160454720536f8aca1142156c2ad26dd4bb62ca92eca6df0d9c157936e90f350ec43c828310ed50ee147828911e12b8e060802482b7173c0ad44c98b222b8a262c4c9098928560e981d1142950e60e981d1139950de1c482e8a68301149a05435819e048a412c389104950ce2e683e0a65f1734997543186be0d5c176542f807e0bb2a16c1a103363c32880c06f220150ae0208fbe940f07445034a45948a0cb452354298aea074c1df81cd136d509e1b2835b05d95096280850b199912ae200859d0955508e1568147026d) (ReplayFast.packedGroup 6 0x81e1d78b02800310f43448621079652f40fc87110e1e078c7d685f70b5a174c0008dcb040e1bec6e142079b9601bc29c854324da35fc26e8f34800317842fb86890b621c443048829228a3be4000948d040d3cfe13f83cb0e221c3c0f18d491a9a17dc2d685d31a9e163e377858e84ff09fc6a1843d0cfe197c3108f3e9f5b1a64593427f8cfe197c31094bd03f201047d6910f0d3209fc21e8b2684ff16c433f865f06d20d8c89b82d904fe35c403d94771b7d44de310836906ba094c6af844104662e52887c1f9297a19fc32f86211ba61a6421e8ce69f5b19fc3108dfb087a197c79fd4bd03f21a646734efb9bce0d8c1b385ef0be638448c18dc09c6701641034d8d9626197c333921504f62b5a6c2d1b3077a536a6aad1b5238d04160828059226d2cb6a7b94c496431c4438694408cdf1c441b483630cde19d42fc827891db17e433c47df80820b6608b91d8843b045c9bc42118e221c34a064053932a1a1c6ed4003a97a07e4388800311da361410887df1bf6177ca3e8b211abe4bfc6fe86890c12209c41591870f6e374c08a8b2d0ee20b642c8821d04520a6412c805308c619e46ff4053a39a4b7c6df805304252cb66e9835d06c61c346c68de480c3018423292de964302b43ef800311da3614108804b295a0b64a7448ed800623b46fe92ff0366357a476c00311da164459094c91c052c8600187df29f523b63ef80031bf623b4a7b8e02963f461c33b949d245923b600187df1bf616c4388870f03c623b42d685fd0bea36fc7b78dfe91db1f7c0018dfb0d1218843878d5511d91f7e00181f903c61724388870f11b616b42f68dff0d23118c5894003800606dea5e8e3280071a44a5e81f9000606dc3ef8b1f221e12ec58a4b1f887e2c8425d8e2d163e3bec71247dfa97a000c0db86910bbe1f7c21f883716421a3c25d8dde8fbf1a44a5e8003036e177c09c81f906ba1c341b3910f020212ec37787df16762c8497391870d6619ec347847315da4eb48e682e9062636ea0dbc70f0e1a5282001c691027252f40fc85390a8613742e99405036e07e479f800296531b6459640038ba607e4388870d144a4bfc329865b0cf608a45948e271ad6378477d810d000638d2594c70f141e53943718dd91b8a17d43fa8e22944b3884507805c836f12b4388870d0bbe4b9c33d86830ca637b471586f7036e0172348d4bd03f24bbc51282110a8614e459484d5297a07e46c786909aab1fac34c469184221a447d684ad03f21c446aa877105b216442e7821d1c4208a46ed868f0a3220a4413882b228a461c3db929107ae000429292df1c5611d493786789aab08448878691233a4bfc6aa519d9bda1bf4710510f9c5a4bfc6b44fad8b6a16f47124691895a0844719910f0d223eb497f85bd1c59443e29f8363221e49b40e3c069038d3eb60fc869125fe352c6ed805b005e48ec08992e49c6707e46c7c43d162136361da83af161e2c0c318829c96532894a5e87110e1a2ba421e843f165217246c692ff0ca61a5c6b64d8d8b9207e4388870f03c6376c46d85ad0be617b46e38d818fea38aa348c5c903f21c443868d371aca00bc3298d5b0d22044c9238d66965310fc21e82111652355410892ff1bda522c7104d559aba35a437e8d62965308440fc870d0ee20b642e795011c592c8e2518fad19612c7e7198463163d2ba6a5e81f916212896a5e8d55144a2ba4590870d165250148ce4a259aaa52f429c8543095a13742e98b23144a36226aac43d087e362c97f8d5496472c8c50786d91b1d2896388870d0bbe28946aa88370cf61a243298d8a944b16d40fc92ff1b16360421e8a2510a12ba6a5e8ae90e1e1c3436381f906ba1c341b38d8d05d25402574c35d0a721c341b385430b9e174c9cc8d8b1b1a137421e8b2116521adc57443138e1e17f418955019e762c72a7fc53f06c6070a6fcc5d31bf153eea7b8dfaa3070c6c8c1477180961dc2a79ce2929a31bbc71d46f19c5a385c378805c9bf31c3c38682111bf14e1e333866519dd4d3e1308ad69bf34e1c36341f983f237e48b1934f293f103c2018d42a69f07e46fc9163293e4c5e6a2841b1bed37e66fc836906ba14fc1b194bd1f62523c2f985ed0c264c5c778827b269d533602c94cca97b151429c845325fe1142a5dd4bb1a8a109470354bb881e102c6a353178a8a14e498b8fb108a54c5e1b4835d262d37e66fc81f9293e52aea688d489bf3527c0fc91a6943b52ec6a284071a8527061df94291382072c50e41f983f201ac3d2c06906c614fc0e341f98082527c04a81f90792165c2cf81ff06ba0d9c6fc94a30f4a45dc8bace09080637ea0fcc041012a0d741b381f9297a53ec7da41f98082024ca55801b012a527c1ae836703c637e493681a722ea435475b81f8a2eb010404a949f0a8a0da404994ab1bf2069c936920d06ba0d8c05580e3076a52b48ba937f29e6100c6e08de71baa3664a7cc2f5075e2bdaa79cd5f03663612a55c04106ce150c0f18025295652f60208093293e0da41ae8df91f62458c7788613297a108c2058e08a97b381c2068e149bf337e420b84031c0d37e66fb840b1bf152b61b4835d03f207fc2e78252a95748349368136a93f527ca7c94f3299e01040378095297a52b40d383ff295552f6a4f94f929e6533c020806f012a44041f5836906ba0d8c1b381e31f62)) (q (ReplayFast.packedGroup 6 0x49c46ef41b780023ed404e82db011e35146a794ef0b1e352204ec08f0002523c2ea83c90e22151429f83630a720d9c0f1809d1a8a3504a2691330bee34f418d8d5105ee530a04ec08f0002523c04e85f30bfe526a04ec7e1011e00047d88229291e0274a658e091baa37042f680590f36383204ec7e1011e000c000948f0bb207e416c92ff013a35846ea8de71b8200a408286f704c238442fa8e0c813b180c3f08001291e17647d882290baa0f240fc87110a8a14fc29c81e3226617dca7381b7013a12646e88def02c636f224cd48700b21bdc6f092711c690b660008fb10452523c7058ddb1bda371c2fb867d00b249c4715408f8002523c2ea83c90e221c3c04785f31fd20b640008fb122c63dc40fc84990edb539c58d44998006388471192ff22f6358a16cc71100020f2438785d5011e3fa4a4785f300063ec46a58d3f1a92353497f94e708c634dc08682d90c96458a16cc1231469023e000948f011e0b6469f868f0d0e35242f68d4c85b3023c33d80030002523c0fc87e105b21a3c34384991c4638ac3b68dc889330004a4785d903f217b47108dc525fe358c01491bb02090b663f0805b011e19ec0018001291e07e46ed8dbb25fe08446ad843900520b646ec94e701061d7c33b946f0ce90b666dd867b0e1a17b46ee84631bc612642ba8740811f000c000948f03f2023c3ef82d91bb6376497f85ed1ab645ec6ee42d983f20004a47808f0fbe1f8400182d90bda17d47108dc51c4e4bfc04e886285b30b643f080030002523c0fc87f51c56388c3b6d2ff0bde1db471a802910c51f7e1b483631a7e34f46a485ed04f63534231826117cd023e0fc808f0fbe34fc69e87f51a991f7e30183eb0002523c300800303f2016c16c87df0fc2020c014876d25fe36046ed47e18006044c0838ddb25fe356a3efd2830ebd1db66ad87f51acd0b660018dc71b924bfc8bd8d58811f180c0018001291e17d404782d91b8e36ec6e692ff022602748d68dc310461bdc6de42d98002523c2fa83eb00061d8416c8de10dee535c6e842d983f2044c16c91c68ec3180c00085d50056027497f805d1b161bdc3b88dec85b30004a4785f51f6208a40fc875f0ec619dc8c387b7245a037c41c829d04b20cb436e94d51be5027600085d5005253043b881b6811f0004a4785f51f6a354437b8d4105b653c2001c001291e17540f18621000602740478d490d121d8416c8d448ec334fc1b48363289a17dc69e86991a9a09eca7e42d9800207e4a478003013a023c6a486890b6217641f587611a7a0b642fa86091aa22c7c4134761813a000c0478d490d12000431085d507921c443878fe90d3235342318b30811f00047d8862106d20d74129808f02030d8c29f81c4811f00047da804f07920d9c2a181e300d2045c050808f22ca4a8c9a08136813b00047d8862106d20d741298003291e17640fc853f06c6180ca7785ed0be6027413d82d902021f52295c46508c635e216ccd451a7e353469e861708c6098441d91cc853714fc29c949884ff529c71441b79ac635ac37b8d5c8203030c05e9330813b1a3433f8dd90bda377203dc77109b1000e00085450c42458c7d8853908ae030c0fc91848003027490a8003013a53bc00081f900f61a242d881011ba636fc02c8e330fc20964a6c8dfe8203000c0fc8001013a53bc03d868929da4514414852b1b7653848e4407b9bf637646e2802f0b7210f40898d552315000e04e94ef000207e40018dfd1c4200bc2da807b1b8e376c06ec5e102261a3c93e407b8006078c3878711013a0f2c0db8e2b0bee16b42e98e2d000237f401794ef1c4207e403d80dd04b2376c6bb81130d1e015404187610ec645143db923502020a6c3778e171b160ea402e94eb034a4a5a0dbc003013a03cc0018dfd013a53bc71085b5000207e402c87e11bb5000e574809d29de0f2c00094bd03f21c3c0f192ff0b9e0844590863b289a17dc001843f1ac6359c6ad8d590b6a4c12001c1e3013a173ca778003165a37ea0b1c261020903ce90a8dc6813b52f400181f91bee027470592ff25de358204ec003036e37da000d4bd000607e41b4835d03c600042e494ef1bee35140b1809d01e6382c129843d04fe383467087df0ed909fe388870f0bda16b44c286951c2503ce00194ef297a084434b8e12813b000c00094ef1baa52f433d868d0422382a000c003000235140018df71c1202747058041297a07e46ea80f31ac209fc6e087ff05b235ca3b6c4691ae509fe0018df71c1202747058dd5087a52f41ae836304fe35fc6f3427f80063612079c6890b6a20cc079827f1c1a03746b9409d800637dca5e81f925fe08445908d611baa19ec1148035087e20443f191450eda20a404e8d7304fe03749438e0c84ff522441b4001a97a000413f8ad91a96350c97f82111bf234dc33d85db106d37e61e594bd0e221c3c0f192ff0b9e08442d6867b0bb217dc41b8d6695b32b641e594bd0e1e078c6fc8e1b0df61bd47168e3904222c842fd863a9c370f2c38885450a7e14e40f18e171c36173c37791331c392b66020853f06c648340e1427f80020f2ca5e871106d21c3c1b181e31c4237ec97f85cf1ac651342d68dd9087e37142fb8e2304f6098456c400184fe3cfc0008e231df314fc1b18dca800314fc1b180011bfe372e07c81c480033c040004d7f876a) (ReplayFast.packedGroup 6 0x228e20684271cf9225e01183cb21b2118c8564891a93e4c5a440c5730b05208e890872a8047008c4749383079a0f24411855d1022114c3258891277521c63648d6a9047208c9c1802311d221c439f85a50b3e165c33c8fa90cb6184434f4823a706008c47488710e7e16942cf8387104521c601188e90022007c43889391122032444080b1116a18342cf85a90792146c4a486e312421b64770487190e2224601188e90b4a167c17f867890fb442c1ae836900020932438c02311d2073c47e860d09ea228c0e588710a3621ac44b889110fa15bc4bec6b1065a3c3a490c921126d257619d92a88047008c493c92712fa120c4b2492788e211dc4ae491b86be446a46bd48305c9232e1ca8399124d220e1c18d449047163433c45778b6a00ec7e54023a7060f341e48883004611449c685770a6616942cf8679102f03a441145779aee197c0e888910f9e214c8718817112d008e9c186930c42220c32f88cb08d615dc0e881cd10a6438c0118d8510e21cd404c8399067621f2011d3830d26074c2d2859f004619e407483a7037e048446b80990b1a19f447fc35b062209e2465c5a50b3e00640e981d1039a255c45188cb0742026419d83bb0cf20d6c07493a49067246c41948f791ee26cc47f862d130d362e0d284dc916b22040e488b49b0b07440e988809b031b6ca5a4d7f8002093a50eca1d28fd35e6000836906ba093a41cc949107224da6bbc99908fe228a6b5c3c9079e158426e4d5d862a02626aac5530d6a4422393c38d0c921c9a441c565110535462cb85a90d921b342b1873b0c9249ea6a2c3371ed13416180905099c30e2c1744c83879a0f2432880c322792cce1ba9098965b0dec87f8e2e92371ac448d4b2185560cdc1ce831892371acc48d4b1f85da0694173497f8dc6531a4b7c8b9039a25ba4b4c1d110e12416871911e8a631e1c2984883879a0f24957460da3b6218c2ad89690abe25e435883810a9218342c2873f0e32220c429896505fe438c2df890491fb157c38683cd079e25fa306c8fd0b2e167c30648fd91fa2c7c8fe89858abe476a47ecb1f10c6161439c893712f2220c8ed82ff0ab6259448289690b7e448498c488390c6220c0e7893691ef23dc4c2863111f923de314862b11ed2c7e43185a50b2e16a42c2873d0e7e25e44ba91db0ab615744b486c712ba194c3588629205a1a3c85f47bf85421efa3efc7df201d2ba6386874295b3404c7cc82351d8d28961cf91a493ff3b740d98f4c934b2894801486393fe218c41d89a4944b0ebc81e49ff882e218a4d2c3cb0792102c211906e83c3118c30b81e092ff15cc2a341e18bc60782490c93907a6250a431c59f0b2e0f2c43189210c224242490c3cb10c60f2420c906c90c7167c2cb86110792218a45dc22f1dd5218e206840320f120ee2cf85970c2110a6a2184130852107c83746338b7200ec118863328f1101620284111d0120e61f6893e83e700ec0f94833934a1ad4490482b883a3a32411c3a7038920462ae92c88cc31b6402e41e180ce0984933866083bf077c0f087508fff438c2df47f9874e070a3fac57d0af6442a3f8c6b112fd1f8e45d8471117d1f863f0897d091226523f0c47108fa26120fcc46303f10f7625d83dc8fbf407c2748f7c8f3700e42e0913f07b91dc62c8859b0cad1db6036926a896b015407d84b4841319dc8c389ff04111d8602d802d236d1bde2db86088cfb066c9b446198d8a3daa2f3c37f0c56152c38d45d590d61b9a019c43f006516ce34c82511711163e08b819b00da1fc2295c48908fa338224cc5bb28f10bde241848f08ee341216cc55b0afd084604c83b5070e1d020fcc4030ff24e3a0b1c61923ba194a04ecb430c0e2c62047c03b252101ee2af9468800737d43808e28800300047da8fb1009e0d741b3808f02c6000c90884cf22c60ba40d38095012e01a4061811e800701ec37381f9000201eca4785f5162e02743018fb1000608447b8876c80070004a4785f50e1a2ccc2fe800306d20d8c13d8adb273a11aa108c001291e01ec2fa85fb013a180c0018fb505b2084434e823f05350b6670584631c55071e70b87011bd901ee04e807b290a0274a40807b82c6023c00085d50a72150c1de807a836f37546f084e11bad058e00085d5232a023a04ec08f013a000c000948f1f6a3ec402781f906c60d9c8b1858b02c606dc7058e091baa379c32585ed0bde17cc7068e110636370434382f7190506de1b4835d036e053c04a809700d23bc4337852b162506de1ae836705d248440db86130c9628946f686f91c2d06de6f58dd91c2a06dc6e285fd0df2389a0dbc5e70fea389c2fa8e2282c700042c59163011e1754027853f06c6150c1de877124ea12bc0d381c70129027600083d1299d023e00180010baa023c04e8771036e0b64a658001291e17640fc8e0b1c12361c97f85ed0be600ac6b08dd51c1a058c6e042d9836e00042ea809d0ee23ed416d808f0006523c2ec8fb104520f240fc87110e1e0b647058e0f1b0e4bfc2d9802b1ac21f846ea868f01ba524c6e0882b105a3fa43db87651c1a0a64970817d04b235cc6cc831124c90b660f180010baa513404e8d950002523c2fb94e71f6a06dc0f185d50fc214fc1e485390e221514899809d05b6023c00185d91f6208a41e881f900b21d840418765105a537c30485b329ea))) (q (q (ReplayFast.packedGroup 6 0xb44168765105d064e71e80851c26177c6f18193045a1074702422d8c0608b20c9c0851c26180c203822d1c0902160428193247e38a2116d21129e5064e1168e1f032602148f38e3d24d253420c9c0030a7e0d8c9ac40858326354c13f80011b7238146f18113010a38a493b8da100ae4bec1188e310b863db2042c1931aa6378c13f80011b7238142e0803b01ba02120c9c27f1c0a479c71e81931c5217746f1841d800236e429f83630d1e00cc6b683b79ef2071213fce0504fe1064714427f9c0a064c20d8d52832717c4702822d1c3e00046dc835d0a720d9c2a1806f24da45dc6c882ed1c7613740c9422da3ce38f41b18367045a381413f8da109ca48546e78323060231fc20e841f1c5220f46a9427fa3ce38f437a92771c5108b68f3822d0be209fa18bc6f51c7909fe13f8e3c845b479c71e822d04ff1bd4714422d8e221c3c2e391cf0801021690a8dce800702146fa800326e238f437986f91c7620e470f40039bea0004387835d0e1a0d9c71480030dfa529c70f8e3b0dca18542c886ec810b021411692151c2508b6008808503ca09fc6fa80011b721c441b4870f06ba0d9c1168e290be616b42e285c70b8650f471d94b71c62378c12782c504622d62116c0850e1e0d8c1b3822d25020c72116c085062e529a042c2f11bea00046dc827f1aa600b41b183671b9e0c6c18c91531c2648b43ce87a322c21d948bf80851c76387c11681f1141e16dc714427f9bea0da41b183671bc609fc034806d00d635ec13c8dcf1b420c6412f92f484ff37d41db827f107620cc000835d0a721c341b38543107238ec1738851249a49b457a84dd23352146387836306ce0c6c427c5ef0dc520e6000870f06ba1c341b38838907700046dc870f0e1a0adc16293cf1c7520ce13f83b700020d74387870d06ce20cc41cc5c511ae4f3a419d3711c7a37d43798e3a84ff37d41db822d04fd1bb68fa84d105c908b60008db90e1a0adc16282c31c7608b46c8427f9c520edc13f83ff1c26177c0008db90b6e378c38686ed2422381401d840703e21e5c8b087e71052023c8c5860910a212b421c867b243238c2376ce291bea1bf471d43b7876e373c70f94ff1bea1bb441943b79c3e37d41db8da11072384c205884e90730d8c1b3820306324e2c6d082031c3e37d471e84e51f210ede70f8df5076e454c41943b79bea378c70f820306ba0d8c1db83691c2620e43fa8e3704f6098420583af17a920e670f8df510671be471e4195807e01ac0ca80908feb17d4a6447e186c60d9c36991828c1b0e0405a9238830708bc0c145cf802202ec57145a99e5639340bd8e588a2b39cc2068e768a1b1434523833114851436199833515c9140e28a850d166e140c59a450d8a1a13f459e4515949e294c27b8a50879714541e545a58022173c97442f785ee14ac673459f8872120c238852b19dd0f3e1e78441087a3b6a1e7ceeb087e41ea1e5cccf19aa13f45484023852243c200fc6d9254d00461e788e90c1a13d4008851b003e008c4ce89910ae221ac47e893112fa26b2011c3cf11d2167c2d486e3003e0e5430680110a361b64817886510aa008c4c588fd0f9e2662011c60d00460f2c44b87f51c6a118c70843cf83a6007e00f85a511d2252436c859f0b521b8c1e7802307960bfc481893f1072199c85445a5803e24dc23b893e8a3b03a496543cf803e00446c288e90c1a21ac47e851b1292360446589571286448c3e743c98d62154443042e181d20e9c8aa4297874e0b82008c5a50c1a0a5c1e7801107921fd21e7c01f126e072c45c43c987960f2444842978c1a15cc2c180198ab61482008c0190022025200fc51d079e0a5c00f88e927da1d0464187e0902315ac87247e39e2a3f8481a4653873e44c21e7c01f102223a21e6d0d71fea098481b4297879a14741c280230b3e187414b839f043e10ca14bc59f0b5214741c283cd0c3a1b94329801907920f3c8ad83a1076a446c6c08d510fc614cc14b88331b16135214bc51d0cf608a41d48023079642ac86b8ff5052e40da3f1d35910c6236a329c3cd0a3a1cec393921f1aa10f36329801f0a3a1f8c1e683c90186453a3f1c8e9039a1f8a408c1d110e91f4e1cd87d28fe30e0c48d8b1e8ca7007c4748969003e073447445a591d207344534597a28a468a28ec51d0b2e25d400f88e908fa25922cbc51d003e23a423b848f13291476011851d10761a6228ec7f10ca6218c00f88e90b4a057423b85970a3a26622cbc01f11d20f341e484530a66073409188bf033a51ca28ec621003e23a4235885d0eb6194c23b80ad003e23a42a5865310c616940ae85970b5223e41bf81bb039a04e445f83a1223621c428e47f18ca6007c47487f108ee222a3f8c01f092223a2329c5a502ba25e400f80230b3e165c1e585a912de0e8488d896512da245c37186c90db21acc855846321ad169600f892711d1014e0008dad1b5212cc6da401f804616942cb83cb0c1a1fc439f873d0afa15ec00f8655102223dc8858e0b1c56118c029401f8ca6008c30687f10af615f439f859f003e442c1b194b328ea4cc416891308ca70e1430687f10af615f439e873f0b4a165c43e80c30ca61fd445ac3691afd1fc69f688810abe156c2cb85a90d8e008c1e5855d0b4a00441e4801f0cb6033c34d88f7214e3bcc867908921a6118c21f87f11331) (ReplayFast.packedGroup 6 0x4fc02b92151ae636646c380a1008a03da0f0d2151c19060e20c868f00020da41b181831b4634f40898b1b0ece1a4c6e08d8d1b91060e20c85b50d1e00041b4836316361a4c13d8ad704c236cc6a6803b01b9017e34780011b5216dc02f8229045e357c0c18dbf03c2350c180c427041700b406e41e19b7e00046d485b7007a0784a3b8d71022e47da0f0d2a12945060e0008da900be08bc6af81831a8600f40368a970b1e02520c1c0011b521a3c089876703c1017e0008da90b6e1a3c02f8d43084e044c01680dd0ece07846df405f86d20d740008183049a36a42db868f007a082c6ff82d11b7e3dbc6fb806f012603c408b805f1ae10b46008803d06ce150c0f2876d00da2a5c518813721a9082e008836906ba0004126803d0a861a4c33a820b0bf20b443b6806d152e02e4759420b9b7e00046d485b706d20d8c12c827901f237dca51947a83071a3c1058d43158e528c08a81830d262b420c1d2151bfe00046d4836906c636fc13d826100be277c0c18d71022e357a105c0011b52109c0168b8910361a4c8b08dff1052176c37b41ed806e000c000836906ba093c1058da91bfa08c456381ed0b2237ec21394a30642350a0f6cdfb000236a46fe82310b761a3c387870d0626109ca5183011a86380403786c9022a0adc0f687950f6e0a741d48f930e850c4e0008da91bfa08c41b4835d049e2b1a180d4a323ce1bbc701420b8a72151422880370002082c18085d7062600441eb868b00021c44387843d0832339c11689590d3236d42d685f50dde36da1ebc01100020da41ae824f0e221c3c6d78231087a1a345c08b9511ea100c34c94d30b590c4e00885390a8a1144000836906ba093c388870f0bb216b41898daf046210f447a4313883210f44ac4301806e082c29c854508a200041b4835d049e0f5c18085dd0bc2106421e8b81046236dc1898da287af00041b4835d049e00dc29f83631b5e08c421e868d17022e5420186991b963822180c4190d1616e4116843d00021c343048fcb105200e48a28d7d07ae0b74256865c845b1a2c2dc803b0462127a105c0010e1a36c4710868f0076170420c820b045a4b64414914522c2023c0f884ad262108b62ee85e100ba0c4c6e3420b8022388400087110e1e175c716820b0bb217842d681e51b8d082e0008db10b8200ec96c8829228a458404786b503e100de29f8363006e48ac0e141e1a42a37da0eec2331aad00de001871106d20d8c01b81dd0be203e434a90e680a70da41b1827b00020d7412781e10416014c20b841b1a8d014e563805304624d3c6e340538a8614e426a80011b46014c1308be8841700041b4835d049e353470c827f084a2b1a0eed1e706ce0d8c93b83230be200041b4835d247e1dac8bb86110866093c2d781dd010a36cc6d18db11b6e364c6d48db504c2179430b80630782082a042c5390a8a11441b38363064602146e68dc71b7e08c421e86db16d10216116808500c60c0402e8e35022a08c434040859b3e02146ce422d95a62b0c130827e83bb14e42a2845106ce0d8c19180010e1a36ec6ed8da51bba37846e98d971bbe07742f28617087a00ec1e083010d42324440a86b128d907860008dbf1bfa350c6d48dff0462533201bc00300020da41ae8363045a064c1fb86130cf61a5434b827b049e0784208841d03f2107c6df8dff006e098456d441f8bc6107c6e3840308c608c45c145e384fe100c563441f84c2100c56b41f99b76376c6ee81f91ba510760d3800106ba0d8c1b3922f242212bc176832306851046000836906ba093c1b1827b07861c346d28db31b4636c46db85e308c607741308617169a301433486d50c5e20820f0c00106d20d74127836304f607842078ad716262b1c333827f1bb9078669e8d3f1a9a07846a543f7800608b40ed8192862f0c5c333866318210c5e5ff86651a410c269c38bef17cd076e000836906ba0d8c30986950d2e09ec12781b703b6370c6e68dc90816118c2708cea836f375c0db8ddd0816118c67541db83b609fc1308ad715b60fb456e427f800236cc1188e2a83b72b2c56383ed1599064e6e080011b560da41ae83630c26375434a869704f638341278e0b010b09841188abe806f118c6ff4003832638a411680851c26064c71481db04fe38f4001836306ce1b6c57d83230be6474c184400383b6064c71480851c26000c9158dcf0db648b43ce9161006e102c70f403783b602147098003033e00dc184c4031c0900de0018001006e36e213fc1931c5208b4a634037a4d24a3c71d80371b2108b6387884e83b72c5c0ed8dcf29ca531a0edc1931c522c5c0ed8e370bda1c3c4bf41db8cbe080c1b483631bc609ec9a741938326387c18b80030626373c0428e13045a38dc0c98e1f082200046dc85b703b508b60c98e1f0fea0c5a0c9c0851c26103400181930626373c0008db90b6e021470994c90bea38dc0edd2eb1bc5064e0428e130326354c20a8e3d045a373c0ed82f12445076e0428e13082a00046dc802d0bbe16dc13f92230dba076c1fb91892301076e114860329e610540008db9005a177c2db83c303b61c3436e86d707ee1fb43f99161248220b40f886250dee0adc718867b22ad09fe38686db190908b60428e131bc6004420a85df000236e4301870f045a1bdca7986850d1638dc1848e30845b10540008db900b6)) (q (ReplayFast.packedGroup 6 0xd9c90a80331b8a37ac1b183671c4e0c6c3c94031800236bc6f5835d06ce3524016808f05ce3894162917f15ce1e4433b8037005e485450e402f9bb200046d78031158208c4117802e806f35246f58dc500b2022471380370075023e6a48deb0196023c90a8dc5006e1f8471340cb9bd637641ae836301960ed488240cb9a92382450e841301223852047c425083638540488dfa806f1c3c1b183670067454c2fd83190dc900be6b1844d1c4100a60008029019600bc2db8da4805f03740018029006600dc047802f019636ec079882d0eca01640008da50222040a079c5e1292a182206ec0dd005234fa06ec0cb000600dc0148033011e00046dd8da51bba16dc7b792a11ba9032e01b80291bb100be01b80291bb200a401b802e81231c3c38685d1297d023e6ec808f005f00bc2138423083234fc6eb8dd323ce48448d4408f9bb200046d28dbb0bc21c3c77c8dd5011e48b433b88270fd61bdc6f086890dde376c1698dde811f1c3c17891270db63782043c42729c500ce019853f06c6071429f8363013e0c440e14033806e00a40198ddd010e1a446ea40878a7e0d8c40481c280bf528c8ba403ba34e52aa019d215005f37642068dd4805300bc01480430a7e0d8c51881c2805300bc018803700060004014803300be00ec6d78d3b084e2b1a01dc03b1c42352470481130b76103c3b0405f806600c4388870d0b9a113432a8693007635246b18e0922f6388a01dd1a7158d00ce01880010e221c3401985cd089a195433d8693007634ec6d58d5722f636ca01dc22f1ac634dc6b081130ecd00ce0008057022600cc6d88e212602382a019c01100ae044c0228049000208c43468daf1b56109c2d885190bbe016c2698827105a1494504802b0eca09fc2328d7d010e35bc05080331b46236410480f71b2500ce38885f904ee19e2014c02f006e000c00080290066015c01d8daf0462388202bc0011a7608c46a5403b800600dc017802900660004213803b1b6216dc01680dd01e500ee213868f000216c411892151b462c6ca3b869901f235ba019c033006200a4347803b01f21a64568403b806600c4014803b242a34e41b4836304f24be469e403b8d1e109c0898b8913ca1a6407c8120806700cc01480010e2236bc7108d490d1a16ec089802d23021e5441887b70532096401d84390c6a525c711403b809200c401d80cb1ae900ee12f803a806700a401885450a72115c02280331c4235246b1868d0882044c5ca89e7023a1a62019c029008a14e42a28457006200040198d4b1a6e110456440338d1e109c0898032808b000402281dd1b610116118822f1ac900ce2d9811d13c900a601887110e1e1c342e6844d0caa196c33d86930c7200cc1b4836304f600a40008d3d1b4637243f78d58805300042f0804500ae34ec6d98d57084e0984014810480af16dc11783011a6d01165638abf084e09846a64033800236bc6a48d631c463714089822f25b500c6000836906ba093422688b4805f00dc000802f1b5e37ec2e08031045200cc6a4841b02264bec3b080591c1200ee90a8dc480670da41ae8001049a08a46d785c100760b446e291810f221e5c33b87e7008a382401981a7034238546c484171fa501168c3840325623dcc6ba4033807a01bc04881171aea489c2f491e71c4d00c601b802f1bf607b429f83630062100c20d8e091a9201bc080803307fa070a019c5450a721c342d084c900ae114a018c037005e37ec0008daf0b8200ec0f680030e221c3c29c870d0a8600c470a80330cb610e48d187e90eaa07c415b86c91c4a135425982b70e1e1c343678cf70d663892019c0371c2a00046d785c1007614e438685430b964b5471292170fd21d5494a81f080631c4429f83630e1a4d64018867b0d0e19548958e2280630d8c29f81c3038a04540008daf0066358c01d870d00be388c01880450872165c3fd405f8d26345440b8a28808b00c421c916b094100c638684c923ca0ff46a492471c1100be0f6800300020da42a2835d0a721c34347805f083200bc018869312e2011422992f0808b01143378057802200f41b38543022e0284a168090808b01a43374031883200c402b808f1c3214fc1b185390afe04540e28579022e289a018c0310bb610643478001106e355c0228db5011e1bec6d6408f807a14fc1b181c50f3e070a022c0010e1e1c342e586c70d9212b416e92e71af900c62ed84190d1e1c4429f83630e1a00cc2bb86f7087220a48b093090452196c2e583b70b6a00ec8b081f1228a023c35a8d68805f000c0f6805f083216d4347800106d215141ae85390e1a00c4229824d0cb21a4c022802f0226037402b85db248e20dc6b092151ab1015e0008db30066359a022c0451a9900c600181ed00be10643478711030600c402291911a9901160008d3b007616d4388870d0bb64a1c2bb8829087245148b0808f261207c4114865b0b961ad46a74031800607b402f818308321a3c00085450a7e14e42a1802f0226011409f86931b664a1c923882d00621d942ff808300ae0ff46c9413f88320004388853f1452205c33983091b65011608980030306106434787110ece0114514813f0ce609dc090413fa42a33bc7068469061203a46b9404580221a3c0898767005e079420c85b50d2607849438829105a45148b08765011e07c425a80870106) (ReplayFast.packedGroup 6 0x16ac46888ef0d921acc7f28fff20c21954349827b20ca098446744698b4207942d581e911a20cac46986e3063511460f381e9070a0daa219c651071a511a20fc3a1083b0e1c88c4191839a072c4a6418f883a06240c781911c99107620e8e75030e394a20ec18d030a3d12208c385001e079c0f1801d260e511a1fbc5bf0f0a46321ebc1cb10fd0ede2b98017003a46ac0e183a701dd0da60e481cf11610d9e2ae8f8a86c7057c9ed435d851e0a5447d427f8dc209fa189c313081e106c7a543139ca2100c7274309874e2442180c8ad0d662322169c8d105a31acc47742c5923e1ad44d0429b86ae0c6214cc6b1123109fe1509406848f09045118a28848312442478477146908b6116849508fa26f2116c9c308fe2ab2105c4051cf902de0008369116a093434980b68413004c00480c883f30e8493c4193802600240c941f185560ce417441ed87da16220f0c573023907761d391ee83b70e9c07481be83ab0dbc9ff41c7850646320dbc6b510c1064e2b980dd01ca07020c1c45d08c61f34432872e82eb4da4006812a82e3087c13c91170b4a09320a9c4d90d961352008c57323de00440e1413f8482091c1b5412d881a125c8d892de825301d41fd411d8aba160a089c16b02e2173a082c049265e0fa42e8872c81ef186c052c0a5086d004600880f68207004499d410180224d02079c01102e9037600892a2819700449a140b780223d8a048c0110c75023e008866a811300448ac408580221902030c01121a9017e00891d48097004435e4033802216b2012c011004900c620692cd00c100be0258fb6805300a401780310066021402f807900be0d8c1b3831927160224048808f0832380a047c419012252a2044c05f06c60d9c18c938b1081017e1b391a70c06017c9088363095e0c643738840810b14fc1b1937d07f600a41b1835d076a2c04042808783962922042c3630a7e070c018819d010d00ce90a8089010e0224042802f006214fc1b181c3011e01b4109920d095e00f41b4835d0002093430185450a721c3422984c90066539c2d94089810a00a401780310112180c90a805f008601b41b18367012a01b40ce803a811f1c444764089805e48548d34085805e485404291a7010a4854043c02f005200043868b1d000600c4a59867b06ba0d8c1da86eb1602021c52483351b4e379c6a081d50ecd021e1ca851b162a2c5c9e99318810b000c014803106ba14fc1b183b50dd60bfc04b819d0385016600884af00863c3202bc4a300a715448e5404580860f8a01dcf37063a083a01bc7ff10a500c6018802f00521c3c94094a4806300bc0188087005e00a400080310e1a000c1ae836306ce52946f8803b006e52c201dd21305ca47ca01bc67b000200dc3808d471bae36b46e185b7041500dea5280011bd2369c6e88d411b7a37942db8e330bc20164986822d04b237bc98181c6806300a4017803729fe45a41b1835d076a01140188053075e1c046eb403180020d9c1ae82e506c614e4386854315ee2b9418d8031007501161ae800106ce00a41728363076a00bc02b804515c9015e1968053884637a201bc3630a7e00dc014800106ba0d9c1728ae7008b00ec38785390e1a150c364865d0ba2135a018c65d23e6135a017c02f0052000c00083690a8a1c3c1ae85390e1a021406593cf006252cc34b824f00a6011402b803b245e1144044808f083637941628e00811f1c3458e8ac70d6608c47164089800236a46d8841b1b1d015e000836906ba093c5738ac10836103c02b82311b5248fc6d540579bfa48fc7054053811234fc573841b081e374c91f8dd4808b00046a08d3b00ae02dc6a74031800600a42a1870d0e1e032c9e78539011e171c26a85c30c261a540188dd71bbe02246e98d3f0966109461c403180624854029403180020da41ae824f0e1e52bc0189281008a03746f38e071b5637dc0968e0e81bb000437880dd1b4e34ec6d68db51b52016c09440dd84622b1a018c00100a600c46d2408f80221c44387808e8197004400087110e1e0d741b382e7287a20e4047c08f27c616b42f985ef2976076c77d408f8b421842042c02f0052000c000835d06c60d9c1da808505ce20e414d4085800600a401780cb06c60d741da800106d20214047819d15d21a5c127920d007a00cc5ab81cb14b10216001802906c60d741da829b06c61c34001802906ba0ed43a280850b8e010c1f3851b0f4a0252042c00306c600a41ae83b515d220f406e85ef0be6021206ec00300520d8c1ae83b515d220f4387836725fa4dc49b2808586d20d8c34a827b0d2e00041ae824f0cf6064c20880850061032e387870d056e4f3c01d803f011e068c0a9926d0075023e1b1835d076a0a6a044c0011ba236941628dde808b06dc6ea403b800200ec6d38db5058e35f201dd19f058a0b246c14033800201146d28d5b046a376a018c1f91ba900be0148031000236bc6f5853f06c600bc6fd803300762b9c16180371b1100ee018800106ba14fc1b1836705ca00de8b481c2805f00046f5835d06ce00dca2d802e806f00046d782c5058638949098d88806700cc1e8805e806700c40008daf1bd637641ae836306ce00dc01982c31b1245a46cd9215076a371418c94f8806f01bc0008deb1bb20d741b1836705ca00fc8b480951b36446c90a8dc526fe53e2019c70f06c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x500c4758671119e19946ee41e3879a239424b81e305a2030c46f847111b9078e0f381e324ae0b422cbc21b04dd163e98c885321c646f22c3c331166514ae2b2872c89931b6481785090f4d040e0fa81028967011c8ec4175833a05d2228c55302861302224c54b0d66212489a44338b8a170c392441d86761b9a208c2db1ee905de006800902ed101605c806101124f621eecfb508a90ede0d186a90dc504fe2b793548003000409f42f78b3e0bda1b4c5570c1900be000802e86a7050c6aa430b80720f72173c4130809099e247852a84c70ca4a33424d8716186211cc5650c9903de22480f6846f18fc30f41e986ee08e20f2c37d046d075e1d1830a832315bc30740c986960d4a05bc39704cd00861ce9320803b0e343288ea8801f23340078017882207a2007c017119a079400783850712098c00e851905ce00840eb824b076e21ac4a2815f12460cac264402190fe092c0e98898803b06441b48519049621fa007d4470c96079c0f1824d001e007406480210a32098a010c00f0042233c2c6839f016e10ca169c73f27d9079600b88cd03ca11441698597119d0b4ea01826283cb07940f38357070a0b4c131c90103a6092c4864017919a0964131858f119a098c00b83cc88230e3420e429d81864d7200bc8cd08223c9412585750cf6166400785730b06161c2ad88cd04c625040f1801701e210440078021053a1ed43dc91610f1e07640bc813d02aa3cf49848f50802f104412c85a70b42079400b801d01de19e412f441184c610443a181e983ce07a418485a48823098c208838d07120b9c3a2824b12a624ec01b91108823098ca23841d0c421d14125895308d6214c87184b2879b23540e988e484c70e14a2382630c964fb439f88df11ba11c44724263870a511c31083cd08a21044235885321c6098c14688ea84c716fc443425f84c63c9c12f8ff28823104444f828d135d1696386940e8b2f079432984112801132615093da88a3169c2cc81e703c609349859446861313241e68451061113261848519119e169c2d086710b4216ac4758665074a1b9426488d28b1f2354475828b119d150e46a81cb1149114646a88eb0516146446741918a86064445843d788a20b42184c0c7079a21fc1b9830907ae074c437889910d6224c43d8577865a43c2264c6db206512ce2df893a859b0c9c15082cc883b1924a2340c7883a031c0ebd41701e2075c95f4433873e11421aec6d91ded0c26007801d08660c241ae44658aa6107e0a181b6883b157c20e87391101031e063841e8867079c0f1841f06ba0e34126441f83ce078c1c3824d05a1107606380f10e1a079c0f483b7083a0dac0de8eb4883b03c42b9801d06ae500c99843cd8e1a107a063c0f1001e0074063830988660322180c19f06890b9e48a824b0aed00c6232803085a7500413d42c58ae6070a125c24b0b56168437181e503d20b141929396858b0b140e5886b11910b1616281cb10d62302162c39506e6079c0f181cb21e240bc432885508d643ec31081cf10d60c0443790dd05fe22a414188aa8497092c19688d28533156c29c424b872a092c817892d08c22632125c86d0fb6219442a839503960dcc1d8824b083a0a642ad85390db622ba14cc1cf0b2e0bfc1d490fb0532078c0f3846b0c42437426485a70b42166433c86110d31092e1b9839510da1f6c1d8857310ca21540e781cb0b56168437183a90b4e16640f281e903c6163c12581c306ae0e9c25982d30ab6157436385970cf20b9c18485a5079a2c7c16245a593520c244cb89a10cce13ec85b42e7801e07a40f1801d08d643ec14c862105da0b9ca2381a128690b4e2b981c306ae0b4c29cc51b23b512ce46488ab08d60a0c310944711510b4e2cc800f004216ac0f481e30d8e476c27a87b1238a0b12125c5ab0b421b8c2cc80170042078c0bb824b0966476c28d81990d8e0bac1699068896741ac2cc800f0b56156c2c3857d0d8e411482c906909662382125c1e7037a07a42d585a10dc6008400b81770a720dac43288550b4e19f40cf91db0ab6165c17f867923fa219442a855b0b2e15744338757001e007409180cf04961a641c48603058a1c122cbc89f0f9e223229cc5391be6067c8ed458f90ca215400b8021235647c40bb858f288e188423588ee8b1f46ac0ee800f003a21e4090811f033a033c2c4c55d23b515de0e9891c8a8706440e988c68a4b2154949451983ca079c1d3827889a715ac39a42fd8436199417e435d89a60d7443b82911135134e43f894f052623ca264c4c911e22404148890e89931324479828b11f513261418287129d0b461d082d084c7197c3f1826304c23c4225ac4c3088d12b61bb84a184360b2a20ec6db12650b46014841d05a1127e0e88782892f0744439446988d208d41198fa088d33b0c1188ece85a30b44234849707060b4c2cc85ab03c61b24466903904623f7a24bc3bb08d30b440f381e908d20daa162c2c505331acc14c446987660e0c0f281e911a223bc466862b11d64ae447291110ad6214c0e690e3114a117c98d88d285a344641c182d1076611a2168c38306da125c46882d101320cec47788d30ab21c7442990e308c2237a24bc4970706234447788cd093e229213cc0e904f1125e24b88e4893f04ec2ac86b30c1a078446e4497839a2292234c4690132169c2cc81e503ce) (ReplayFast.packedGroup 6 0xad615a885310b2438c3d687570b6a301c3268beb0d62143c2eb45b5a1de165c5b742b58f9e440c5d140a78c82178c33b8609005251d40af886b21720e841c28691014e19bc87d88530f861a146088ca718c20e6c2da40a790d615cc2ae93310152029c15a85468d0b19bc87d88530f861a145e68bbb0c9a4492348c5730aba42e41d0833d0d22146c87c86a31f7d1a461c283a1266202a405382ad06d51a1659a8afb0f9e448487746098c121a062f186770e7e19044eb83a127da12a493980cd016219bc32e8ef48c132cfc2f186770c8221ac2b989d72712078c33790fb10a6438c246860917e919de4eb81cf0ced19f628d83df09b519de32085e30cee19ce33981518ae60e9c43581c5038631c407580dd198a1184432885521f644443e786ad185e333428d81508cf3344423a8d208cef275c0e785e30c822f742b9867322a2146c66687cf10a6438c2df8cc48ce717fc4eb45e38bc62cf2338c14d035919be35986b118ad195632a866b839e275a334c7d721c6196e2df8d1e87230e4c1c8465593ae074466a46358c6a0f02329c54b1799193636d94b8816302c40578b908c5718a43158b908c83275c31fc1cf0bf118ee2df8d208c73124c2408cea87830f0440a463587821d4a317c3c10e99189636d8c948c3f034c0af91aa8c1343bc64545f98c122a3c2fc86198c320f144eb8aa108ea2aa230cc60913ae2adc2408aa88c2b181c384460f873e0e1410f924b2551183621584568c1307244eb44bd87a212f22ffccbd08ea33121c8c391179917e62f189d703922ad22f1c1d113ad03565d68c1101aa34822f0c28f283d177656e82851599161e35985868b9f0aac9bb45b1a4ca083c03b86e883bb0e9c0ee81c302d2032a11dc0b5047516b61d285a1014247ba1e3c7fd2242457a1e2c55d263d0f061e081d10a9a0f1c1e292d30b5a173c432915f112a24bc28e85b08b9f16b41e081cd118516b61e0854d0a0216b21e0c3c111cd17061d381db01d2147410f816d274916d636d90fc88db034c23645af84360b42288c84309f203740df44f981ca038401244f3874e032c0df445b81ca4b021e1c6d90b6901be037845b23250f06279855307860f0439e84f30bf213e44b543c3878622042c284f509e6157c2e0897687870f0c2c185670b0a13d42d683c109e60f1c1e2898f08f211bc4d389811026057440285cf13550f0e279855f078613e62d789aa8787161427a85ac878313cc28883c7078624d44a384f9078222cc2b7886b124a0e6437085dc878314444a384f30aa604f41e0893509f20f1c25f8801078e0f142b787d08b6b0ccc38344f38a220f1c1e185b50ade1b6427989350bc214142ac84eb12aa4504433801712a2447c49e45d78c0e1c0a279c5b50ade51d40af85d709e615242ac914110ce07e44bb85e31142124c98f89b08bc70bfc9b689128b6b178c4c0899b0aba14e42888947118607e44d58559039216d444a45e38aae178c2fcc5e10bae057ca3a45e18a2224d44a385050b59175e1e383c50ade4a3427945ad878e0f0c1e2856f0b5916d617f85b19216175c4c745af8a1e17022c0c55f0e7a1602288c5110aba17e42f083950b62269c0e588c3002e476c2da85af135514462f08511072a16c44c045f98bc20e5423c85b1131d16be28785ae8bc314444ad857322a213d42f0896a8beb022401283df09ad17a69a988648bcb012487945db87f20fec2c8800907c916c628285da8a2315cc28885e505b114462b985e50b6214444cf85e9134615540e7888f05fe24244c485d7878e0f142eb45e98abe17a2288c5e5130a14442d785e1135514462fa85730b62143c4b9801712ee144487b93191252214c871846112c517d64b38505133514462878511116d17a639c85808bcb13d42f085e392d611bc4c745b589ea146c2f0899a8b6319ec21c85b50396155c17f85e3072616c42b988bd21ee24ac4c783c7078a15bc38584b08b630f1c1e285b08bc70f1c1e28907072a16c62b885b08bc30e542edc3c70786176a2efc6d90bbb4e8481745db8db240bc2b793a08b6f1f342db45d78b7e15c438545cf8ab20f041e386b1097917062ac83c1078e1f3c35891988b771cfc9f545b98fee2002279c3c707861b6427945b790ca40ba2dac5b50b6e260c24088848b6f11d4239889c8b6b25ec4c9848d111116ce3e8939a8b631c2c87445af87820f1c358855123324c622d6c7cd101616b2294c2ab19c1149e29485270b5b1b6427545ab865a0cbc1958a728b4f157c39645a18ae6167e07981c28b330dc4a31454b8a9620d48af454382de4b2c0d480e101ca022228cc64b2275125e0bb8a30880b03a413e400f801e10120c9c00f0325044e00781128023003c0084059801e01621ebc00f0b9d0f3600786a68203003c08040f3801e03ca06ec00f01b9032e00780ca8123003c048408f801e023a044c00f01110216007808480c3003c030404b801e012a019c00f00650096007802480c7018c91943098aca4fa2168c39b21d5092e1f690aa83cf132c29041e38a360b62063c6b3206d005e2b99204801f003c46a81e30ae6005c466837103ce1c3406388730a32233c10d920511d60c2488c8543071621ac46888d327be238a0f3c1e3001e092c46a4017801e23540f180170495003e0f185a70b420b44114838507420f5c1dd873f001e)) (q (ReplayFast.packedGroup 6 0x1ad49e647e999aa1f9e187905506a51f8e04580248f9b16641d8828b16a51e961b787a90ea20ae49e0417183b60e9c074816902da05c23aec2cd22720c3a36ec6dd1f4e1d74166c1430599052e1988598828f051c0a58024859b1ad4166479d85162b7a12ac2eb0e3e09522a7c0b516f914be529852f0c6a153a2fcc32b1fdd153e3ce854f0ab64c7a2a7c79d0a9e2a8454f947505a607e40af8a5d154a0dfc3d2454f8752153c2fc87cd137e11d455347cd870251d40af87a58ade1b649048791a2861ff22a7c1f9014e2acca3a815f0a9e128c2b787912412202c3e6842d155d1d2e21686670e951e763ce91ff13751e763ce81f90f4a029c3f1847514991f8e36c8f7710a624144de47e18ade1b6494d92088c6b14bc31a8a530e7e161400c931e8f733f4434f474b8a9e1b643a547b786a641541aa47a78abe1cf42c146358a5e294c17f81f90c6a1e9c55146358f6e292c3d283810c691ede2b78571155118d6a0c86348f4b11cc55744c1894613022d9c4a30b6514be2978a468de3208c817452f8a5e073c4da452f869a294c3d282ff14ce0e4c2b986f1153e0b645508a9509ea15bc36c902f10ce21a48a08759153a11b61f68667027e13ac0af852f08da46aa378c017154a0bfc53386f126311ed610d8283258d1e96526846f1491187e0308fc9024500de01b872a869b1e94525434b8dce40ca137c32d21de21b43ed88690f5e219c3e386db26460d341a5826f0c3e0c123d2c7a50f4f2ab42378a9a8f4b11cc526479f90060d4a3cec9c308ea2ab2354c79d0d522a4a3cec28b050e296a3cbc3a70cd91e562b885bf23be096a298c355094614c23c9d3730375096e36d832b0ed60a8412d47918db22ae23c7c06104a117de2fb83f88f0b50cc8b7869e8f0702148a345b7894616da3b6d3f90fad1dae1bc82ca8ecf0aac1764761871a1cb49dc93ca8eab0e3432785c50e59100620092891f3517de09485f684175114214820a8bef17dc90a827c8ea70a2c523463588e629a21f9c6dd08910fc61f883f30c691d362b186c5277d1c2625881610e111cbe11280248e4f1294689472582c21b848834721844a1bda21dc77d0f0210ec3e84247848e278a38ec38926251c2e23884891a4110ee402843a83af0e740eb82108e131b848b647018742087c336c0e92752076a202c1db052e10141ad831123a1085699b808e80ef076c40b853f01d20e9c51291550c1e01dc336821482e34554030838d225a05c237ec5cd0ba251aa073c0e301ce009237bc11f024200f406746f585aa44d2378c85321c616fc54e46ed8e824fb2375c73b070e1c9c32482532792093a372c1d113891b5e24186d588e233c233ec39b229916f61b0932087831f9c1e0448b847e2eda14ac48b0529125e026867c857b0e6415e428f8336125a142c03924bd091e14280f1051d090612082468b2f0a1c2cb45a1874a168213fc39904fd0876034821c861716f418541838ae2060a13fc16104fd1b3e06982d08d970e34324872c85030a0465c8477195d0a0624182808d932a242388a8a8d7b18a499e42238442088c21b46a98506298a1fbc37507ed071e1b881c68d4f018408f428d946a19944f94285850a2f841498b48850b0a341428b7e89b71994664429589b6285a147c2951dfa0a3c5aa46a386f2481a34ac3990d291a8682b90b087d3010c1f44695873627b2348d163264a093a31ecf571ea61bf47a1425f84be1f8a259c21f070a12ca13ac7210c7a09d2342c64b23c51a06299922080bf0d9409b805e8cfb4af4909872c896744ec259824e8cf3010ca2846778b223c0a134c26904a119ce6378c6b07a631a2335c47d1431195629a930e8c8311dc4f9463988fa280a315c9fb08ee27f2304c58b04a1090623f8241092a33ba2ffca3708e228b22d5c6090b5617fa304c5ab066a0cc453845ff95020ccc60b45e3a40230cc3588c2c865f0cbc57b44c18d6213022f0c3950736517a2eed15f1935175e1b0937d00bd122e23f848b197116ee99086490e761c9c1b0824f01320b6c9e544db88e22862240c5bf14310af636d91e122bd0ad650a847714310a261c3861c82a3029c063873d0bc5031e05386550abe15cc90189d7039e335c2408cc481631ea41b7839304360af415f40a79682029c32089d70bc6031c05885dd073e054495c833b083a0354084810f0ae60f14a0a80cd1c9505464eb80a7018e0ad2058c0b1039e0542122c6db18e102c62f080b0818f178c053864113ae0a241c2861d018e0354084810f073e16ec1c292a924b6087c30e86e70ae642e4a3a9359282a03ac0cb8e4b01ba0314024824509b619bc75740c78bc6029c14489d705a6031a2dac6db194d0a2633582890bc619cc320415182a217fa144c9d7014e2c241448adc856b2b341498b3e81ab1b6c57d40c795ba0a3459f40b196a20a245bd40a7968219dc2f180a7078a1a02053c6410cee178ca3a80a7217203ac06e886b070215644eb80b1018e03546538d21175a118405788650efe21540dd87cf28b204e469486ad0cf9031e2b9839f25524d648a840b193ae031c06686590cf202c43158ecc818f178c33b80a70c8217544358385043e496c12280d5194e318436d80c6848b09149e540d58c72275a053c5e30cee18241e285e30c12190433b89d70ae642e443580d3014e035415a851b22a1) (ReplayFast.packedGroup 6 0x2f3c60480b505421faa126c21b06ee2bf415087c90f761fb459b423b95e208ec355824d199e31cc150879d19a90936010823b0d5609340118afd054209fc32383291812076c1b18d2686531d7405690cd102e2b7a13fc1790162342c36e8d0e849b08ec35583cb049908ee010823b186214749658bbd18a24c9c06987b48477008411d851d17be3024607839508c908ee0108179004643dc13f8647219a02b411d832884ff0d2c667827f197d0d2e058828303aa343a194c7e9199d09fe2a787e8845731cc0588c8c81672c2c0588b248043008c252802101662df2010c021069630c2010c3b9152204ec010834118e61b6c1cc82a106521b9c66a900104fe08ac3e243b98042072c1dc43cb86ee1db40e343b9a6960f2c0ed815f08b10cde32382a884570ddc3de822b0ea100860118021066e2c2a1a5c1cb14f90cde0e58a5285a30a0c56f42a987ae1e520ebc3a508b60fc40df40d18a9e155c0dd40239686008c0eb838723a20c94068861d24b6089e57e80df0db60e6411388670f8e0c140af81da844f12c459e41d7804603440eb833b0cea089a0ebc023070e0e841da40df95e20a8457e40d180460e1c38981d7056e034412c91d1102e076c11f83250ace057c5298afd165e2cf49c0839921da14249f887090992219c15484a30c0a1f1c8a08757060e04fc38380df0f421aea068c67501a2089e0a58acf15be0d2c57e41e9964a11cc59740d18046075c1d083870e1a0aac98983370e9a0ee43fa82d10aca089c22b833705560e740608eb701a2055459080150075075e01181e9070e47440eb834288b34f9c54241d783d2076c07481d708b60fc60b983d7023d07a60f48ace86970a1c36d834a879729b45428aab0547086c15141e98046075c1c38a5315e24c9c56f828706662b7c59e821b07364394284886504261ab40f486210a55075e16880e903b6075c1d5d32d0ded075e16880e900460e1c386872103ad0b465678adf264e439443287a905a22c9217ec67d10c9008e0118b0a85a30df493142b9999e2a4466a83cb09461c22152c5710b5d0a8e2b8876a83f71424109414b8cca4fd2011c0231685035e2b8866721c61eb496b87c88047008c56740b383962982011c1cb05220dcc01188170ace02cc1ca80d710da1f6c9a483b081af4f0c3fd40c9a3f607ec22c40b383b6057c40b856701d20ea41b992cb156a2aac1ca90e910ce21b48a087db0762032407492cb0f25008e011837326920a448e187d721c61b3c871829105fa4f0c64b402386e602cc1d280230672173a011d0f70ace4b2c06980230756052c06b90e5181d052e434886d0f5e1f6c0a585971779035e198864480470a448e187d70f5a008c2cb8c0e81670ea40b1856505220dcc53683a508b60e4c10d93270cca19d45558ab50fa64394168829f10ca219c434886d01a6035c8a087af0fb607140df826d076214f40af817304060c941eb831b22a602cc064c74910324a7455840b38f5223141488a7d054a0a8c06487a5057202cc31086230c4e11641f891fb1f891e761a990870fd9185628286148c8b19145de479588aa115c1ef843500491e4e1988a7c8d9f4f0c60046bd86721f32167c6bd0a5e02c40b18649059e158c324876106ca0d841108511017e4702167c2b70d560b3a166c7bb05990b3e99c836f27024c9c8bc886510ce21b43bf87bd0f8e1f6c16783b1193e096c60446bd8a5e058c35e80b0859f050c35a830f103e0b3a35ec2b7071a192422d90f702de4b2c1d2853301c21b2c9e5836502e24b3c007c00f23821442109c6d90f624db20b8d23104260c8a058c0b102e218a2334c0e9024118a61d380e90e4219b22f4cb3d165e07b458c41e58f8a1f1c3a8886704321cdc32f829682e314bc28e80b195be2b3c058817103ca10b6196828306e643c433481c683cb308c1c580b504360a0c1b98557072609341928c970b7e21943bf87a903ca1d42126c1c70fae438c2df8c9683cb0a7c3c94171816205c45b8832705420dbc1c9935f0fae46343ca8b9c82e302c40b841918cce06420b8c36f0662071c3eb90e30b7e4fea058c3930a5e155c058817116c609345d290f70ace2eac5ce842d0b6d05c610d828302e20ce4400417182e2199c62840b1959e155c1c98283043602d40f280b10fb2071a2aac3a526ed02c614183730efe02c40dd423b85060dbc19887fe82c7058c5924171a1ee4b2c2b386ce82c714bc0b8816319b633741c0925510a6438c9c2941917be147466a84b118e5058e0b887470a5e058c11d8d350aaa14742e08d3119562ec42f484b08477170432c8bb10476155435e885321c64f0c8188291173908ee2398d2482c72d0c0b887470476155431486bd10a6438c9e18c0105161fbc0b19030847718b460a4171961614bc5a1823b02e21e741928331269220063e68af08f3b1e741b987ffa1e22cf211dc23b16851f361d285ce847708ec1b987cc8ff7347c64b86e122f11f363e6851d26911f363e6839507621f5c871851d264e4e048bc47f58e3e4cfa3e6c291159d08ee3ce87490f9a4d2411d47cda1ee4b2c2b380d30cea1fd49fa90348c5b19d43f7423b86e60e543e687d721c64f0c60087d90f521f5c87183950cca1cc49b0862d04751fd6145866505a211cc10d8b9c8fe7018408c47ef8cca0a2c81a47ed86f24f923f5c379061e))) (q (q (ReplayFast.packedGroup 6 0x4e92225c5231e71110e04687e2885f0734550442d82460fae08f806901290ee60468024806f00dc0e983b907d62edc23b8bb480770cec0b7861d249e0d6401d43eba7120f2a1eec47d15b50f2e5ec847717a90ef65f0847d17b10ee601b81cd14810ae62ce93d0806f0b7401b8aeb08fa11dc61f403786ca0b7401b81f507ba2baa01bc2dd07960ee4252803705722d7201bc39b006e0ef41eec47708e230d21decc430de2315201bcc4f18c600dc62343b987960ef41b283dd094a0b7421683b908ee2d621dcc2dd06ca12941ee842d085e0df41cd85bf10ca086c3a8829f10ce45042a6856b0db20c1c1dc862107d62bb2217c477187510b61cd8b5d189e315410d837d26da219442a875108d61ff414f8621189a0fae2b0884305510f7604580e502410f2e16e81d3185611dc61443bd85ba073453b847714e90ee62df886510aa1c6c57a436585ba0d921d6d3a328e10e3e03992c086cb18ac248847f186d0b760e982dd27120d921c5c66709b50d9658284771601091636c8244866f0f5c0914319902212c463a43078a9a128c27b8305830613aa16ec2dd039a11dc52442dd839a2932167c2cf03a2073423b89b8859f07440e689bc857311c45ad42a78186192ca1f829c84a71b642da405f81860e24325805e847b00f48fb423b87161b149e3881884571d149de42278dc212c416b92f2844311f451b41f58186192c1ee829c83d30ddc0dd82c3047907962ac8377016a05c4395885310ba1f243ad923c83571acc3838845108e1fdc42a84ec832315842fa4113822609fc1eb41718c6202d441f872a82cb1b44064416382d64fba0a3c62122cd05061d2859e820315442d940d781625172068ce79030a3d22058c417084610947404021809a0f92007c0210162035c00740b1801e129405840a38146013e16b93aa801f013c007408f80760c62027c1cb1615008e1118546801f00840478649001e0a7427f80232666162a011c08f0042003c14e864909fe013c7ba9112801f0084047838d0b76008431a85c10042023c007933300462f7c65f8ccf0736331c2b8874b19a9008e010808f0c6a003c324838d01a24d2402f80b9017e008c06e86cb0dce4e04993917910ce1d5c356870709ea04040d782dd0355040627a92a10bd1017e128825303ea0d8411080dd038606fc29d80e5028e017a068c00f0d7a18d2007c0210c6a17045858021011e192408080d104420d841b2800f067e1aac31a838d108614440a0800900c104065858021011e003c19f86ab0c920e340a080ad02022bc20a0c25104a63ed410c86e7270201748228ed72002110c1d68c4903222fda007c6350042023c324814101a20d941b0822108b6003a0a0c0210c6a023c324838d02de43dc22d85330d964b3c9e5836506c205c2080c2cf191a1d74685408f811e02c401080d78ca2030c12891131f660ef409140d18ac61d82058c1e91685023e010844b02c5021639d80990b7a1baa011c0dd0a6a14cc0e181c106be039427c8101026d0086011808502ba023c01081cb16f90086047802300420e2c04293930d5a191c9dc856502ba02c46678cd506fa04f42a9856f19622c8c403842b0f0e203c22b40b18396023e0108023071602149c986ad0c8e4ee40ae808f16fa2e941ca855301622eaa047c02100460e2c04293930d7e1b0c3568647277205740688ccf1522154c0f2808f0bc2035a068c023010a00841c593930d861afc0a0808f03ca0e540118021071602149c986ad0c8e4ee40b280d0811f03a41d381db011e0484968808d01b9034660480d1181d05961b880210046021432393b90506059464f85771a4d059601080850046191c1ca838b27261ab42a980b1085a32920a0c39500420e2c042802327261ab432393b91562154c0588ab481af02c466a40d18aa602c62b784fb094640bc2db88650856200c25e936e810b008c252808516fa072c0428b930042008c31a80d101622df2068c73b243d028e2b78724810b008c25280d7197e050404280211032333c1be813d01a21e1ca088cd4810b035c01180210282028c63986db073205e49a586e719aa15bc28493f102c212c426482b9053e219c30186c52772475c3e391410d26021418384f104060fac30040a381ae0084386838b262632fc66a8cc701462f7c0748720814715bc010802304b20e6c3a58ccf277218dc051931d023d050606b8021071618d40f28c730db60e649c28cbf0aae0df42a780f10e6621943bf81bb03b21e2c0b28751028233520b2c21904361e5c5ef41418eea04e44a5838b056e0a7c1538141199e051436293b9004e497417641418db60e6439988672282155c94e85b702820594217862e81af072c010838b0c6a02c40f2822b065a035c3148bf681af0e541b8821b0506071c3eb80d71a05079615592cb02de116c19c80e1028e4ed40d441919a1e32340c88d0281670ddc10d819080432b3c5788023094a0084355822718e60a841bb8399270a1b6c0598bdf03b6057c0f2830481671b6c9c283990165089e01086ab044e2bf41e58ade816719f4432936a804308ec0108179004605bc22d827f0166158c19b40cfa8aa033c044935a8697038c96843298dde3e8a14dc359053509fe158814920c50936828840f1cf508ee010802304761cec1c3809902ba4c842c6861d064a0e3c578824d17ee) (ReplayFast.packedGroup 6 0xd4055803701920644146856b0b3d0a3601a82dd015603240c880370512326c23b8c8485130e6c15084b110ca0afc5d0847717150646602847717e103260648035032215ac25282dd015600dc0e9839b048a1ccc432828918da11dc63442898cfa2ddc23b849483230b7401a80ab006e06441cd831709a6219457d867d1599064616e8035015600dc0c88aff091e11f463d41918962219433e8ad10962219433e847d1595032616e80350156032425281d30795032616e803501560f7457040ab8ac2205c0ed823b0156064429e816d02d203740cc83d707be03240284191902e076c055853b02da05a40c842858b7e077e2928864836f0a34333866313e9015e5b5847116d1014e1c381ee806b014c01a828480a700d402b81d1056206dc4eb84a303be00dc0a18053052a0a242ff429583a2275c01b829508e20a7c5064295853e282a0efc03503a2015c0db82b105ba077c144830683bf00d40e88057036e0ac416e830700ae00d40db93c505f906de0e9829481c714041f9403583a600d402b80e3036e136c01b847117322ff41cd821b0912079468d84a51a3906de2388cc281c733fc23b8ce2806b015c2a681d301c600d40ef81b6860b483c42941df89b6077c238870b1736129490e8d2283bf2fd468085bf10ca11f442a8d111c5e1c9a0dbc2dd188e11c462740358ad613dc25183550286014c26d803508e206dc3db8ba0836f11c424484a50f6e2e7a01ac143006a2fcc1cd81b6806b050c25184f700a60de423b847d07820e6c2df886510ce1dfc40192d303be45041878451097e10c418286af0d7200d41de43c197f612945fc436d99221294647435589b600da071c0e3044d0a8e65c8c6b16ea0a8c5eb4227997a11c466240e3844e0b740718143094613dc2b4836d078232e45bb843b06a90f0616e855701c50c6618c8b7686db2f5c5a4853117b1089e16e80e30ad2076c28e815f044e31ac636853116cd038e2b480370a3a30ac16b8c1680af15340e8805701c614044eb42b183a213dc4eb40e380ae0a1407181d100ae0b7415883c1060f275c2518569074210a419d816f0c3a0d641b6831d0da611640a18053146e0c1c2dc835288b315a450289fd0f220c1a214c4a30ad210a40a18053146e0b5c50944298ad227dc16b89fc8783074c0e882dd13f228840a183c100a50ac60e981d105ba15940ae864713f20ac44f784810b3a0f0625180c6856315ac1d389d714320b5c503816f08bd038e0e8805701c628e423e8a2e81c7015c15882dd03a2074c08d89d709460e84071845902de117c310846b10b220141e086b708a10f0631c89fc877b462c36f83c08563015c15883870c3a015c17ec1d10852275a158c1d303a2046e3358a1e80af015c1de811b006e142c15882fd0b5e34ac2a58c9c8b5f16bc2a58c93106a16fa2d7cba91a3a02cc65143f386560fca17ec56b0b5e13dc17e45af8736167c717885321c616fc31287328b3f32a42568bae85fb050c25180530aae2e8464d82fd0bb9142e1de811b006e15940ae82890a16167c5d38d1b194202cc694459f88fa2caa285c50b0ad60e6c2cf83170e6a21942d7847d194e19f45d645af973619f464a459f8946155c2ce90e5096232622cec14310ca1dfc40192d3061e12fc21580ad2181155e2df879f10c90ef608d803706460ef460682b10a962f2a232c66322060f1e8c78852877b0c8c2b5811b006e0de415883c709ee0ef21e3cc13078e2f321dec14309460ef40298c04877b050c25182d700a62f4a191c11b02ba0a241918c0b08fa2ff2191c56b06460ef416b83dd18050ef61ee8bd086470f7460842b1823609c61d0833b0c3a0d649bb4057823609c401b81d315aa0b7402b8b791986334c2df886510aa178ca2c405783a6050c1588ccb00ae3312158c5bf10ca21547178b0e80af13dc02b42718236074c138429f85420cac3ce4271806e0de42b582710c8e0a7c87b845b02de14ec8668681015a0f5c1e882b1026e04e4a1281bb0efa1e04871880506460e6c2df8f090e650c8e5ed93e117b90a7e13886470ad600dc2b2829f06462d9c5bb8b7b05ae2de2191c3190b7e21943bf867d18e2155c18784a3015a1834969431998da331433e9374853f15ac5e18bdb17b20b5c5ee42718ad600dc18c92cb02de0e9406983bd07360e2c39a886510ce21a48a087af0b3e086c15f859704e20a7c66b8cc919a2080c2328322863300dc1de831910ca21a43bf87af0aae0c3c056811f01a616742cfcb7f08fa2dda2cec67d0b2e31d22abcb790cfa31ba18cc56b0632439431d411b8476076c074816d02d2046a288c1d30d91046e1eb811a89b703a425ec23b024112560e98b7288bf070c25e84da81c7038c51e422d839a08b222cc713014e116422f856903a228d450882d71471117e38980a70bce214c87181d108fa12c4506445983a227ac24a847d13d110a68d0856903a2284451a82d78db612c416b830685cf208c22f428583a2275211dc1db02da05a428e80e9074e023422c4225861645241424215842a3342110c15d0475038e24a8220815708940718435017602aa105d445041610a4173882a89db103c84844db837e070c8fb90cc897b43340248680892308749db447f874e4ea40df42e1808250ba10ac663198507de1d3821f03ee0e2410a82e088cb1b4c18344598e5e)) (q (ReplayFast.packedGroup 6 0x13ec2758b5d07da2d62133c241003a003c140886b05fe099c1374281803a003c2af853884df0e545d68b6f02362d42133c56f03aa007c5d3828b169d090600e8017001d08de32383090d021794866422d84021a8482b905d0df24322100c6ad103a415c85986ff20bd035e874886d0fb61662058c0d70162109c20d907883df07bc59d86b315d907be35886b515e9077e00e8b0a83bb1b9c3a28eb1021e40ea0e9cc5518964a6462e41d18ae607720e6c01d006e34b465684fb0ade3c1a0b2c3750b1e43c41968c1e82370a2c13740e389f6465c14a40c5a6f61c6202fc32b27f1012e00e8afc806f00749c04035998e00760e981cd045a007401a804b006e0b7402f80e914f6075c2a58200806f00740e68037018a08b40ef8a6a818b073402f8035859e00762ba803501c6059410f811b070a257492d8fa9073e11fc075801d0d0a146412780c51f6a037434081c2803b00d40b2821f0236257423f81d1003a275c11683810a9a12cc310871b10a6438c2588a0b08e228320b2c1d1003a00d44eb822d02360e1430e80370d2a4f5208dc1d1003a0ad2071c035045a1c4c2ba80e327fa074400e811a81c700d40b28385006e074400e89d7045a1c4c2ba874103de038a0b2c1d1003a275c116803702ca27ba116c237045a073402f8a50845b0734372942907424c84116423783a2007401a823704824fb439d89dc848300741204237803a50e20f2c38b03c9089e0ed88170a7e183c3804201803a017c54140c98ce203220f2cbe10cc62f620efc1df0b7e2aa2071c0e3139506fe2f9831e82a70d64a2b407587f601e403a81be810b194427f405f80be007452a847d1499017e0e6801d0096017c042815d0ad200dc40b80e903b60b7429d85330242075c0bb8a7f14ee29c425882d710ca29e442a90fb0d5a48340a94085803a0b7411b405f80be021402582b703ea00742a6881701d2076c299853d0242047c0eb815f02ee080405686d9000e0dec2b48501252606ac42e82c32449021602f929310a6438c9b6801d1481017e02f801d0096057452b405f803a0792025c01d039a0d3402583a12642099c02f804b04ce00740e6803707424c842bc8085044d099e00e807703b603a41d5801d278a01dc11384050cbe073400e82671496007414083c70e550a060e68471155d099e0e68a5d08e2297a11bc1d314e507960e98a4680bf00dc0e6801d00be007411381cd073607949ea8aa483cb11c452f81e5155d02161c283a1076a0c940424227839a2aa4238842e810b02142389253155d02169298aa480bf299c2388a68809700740e68510803b00d42e0856b006a099ca328385010a017c2a68575044e4fb414486750dce1d042d8861301ca0fec30082f701861a14295801d046e094410c804b0b161dac191913d18fa31fc1cd842b0b6d035636c80d484cf017c042829d006a089c042805f03a62f54408886510aa44441338280853b074c65a42218ac6136424b84d4810b017c23b848f1661017e01a829d010a5194110822700be0a9c2a58c7908e231ea153c6d519d10a7601a8227056e07d40e98280844300d411382b703ea08840e9828128ca120c23b8d070a96321a144c38507420ed4374816d02d2066c3f942218aea00d414482a7044207d2144c1d3094a0a0202fc29d00be0a22158cfb910c9007e27d801e855315843ca42a38ac20aa20b8c37f02e10a562a884c0851b15bc94e428983ea506a142c51d0d7909fe01b8bbc84eb1c3413a426783a6099c66f847d1995099e9d78034844f170401b41e986ee30342508ca2835b057439d86fd07c106460c88a8d04663afa0c8cfcf117640720b5c16b04fd015e05a89e0806b064402b83a1006a05448a580a68323015c01a80c682270a8419393da806b074402b803513a211c44e940538e76014a01ac1d100ae271c02b854d006a15840898191074205740d682270a021b6407191350892214c42d885d21c61eac3ad902f26da0d444e5816f21ee09fc22f853d0c4207a4056845307be13cc32089f0844f015c1b241ad946e11dc515419180ae074c15a411380ae0902064c4f3029206b202bc03501920644089805703a6099c01b822719162dbc329839b03c9099e28e8c8b08e2325202bc1130322032401a84db03a6099c14480570e56214c871936d08e22f22133c0350192064408984db006e074c142826716050a160b28bc682270644089854b006d044e142819101920b7440b81db0ace057c146811316c10a3608982e7188d0a160c884db01c600da0f2c21b03c90646064803503220a140e9828d044f099c113428d9952322c63884a50912329a142c191019200d40e984db050a0a261338280850b00dc2a682850a020a242388c9b094a122464c428986f217845b38bc3205e02d410d88650ea21dfc0dd82c10576084a142cc6b06da11f46434267a596116c0b7833b01c209fc1dc8542832303240c8856b09b600dc133876b050a11c45cd4285843611c45ff4267972212b45fa41918192074c26d803703220bdc13384a505121b5c1e04191806e0bc4151847106322f62089c32b05420af2064c03505ba02ac01b80890192044c329854b050a3252089c03505ba022406480ab006e044c0b2c1df26d9044e2a58ad28113158487b92cb08b605bc29e80e1022609fc0b2802501120234a0440c985ba) (ReplayFast.packedGroup 6 0xf0e28483c289031b642519395228613aa23fc73f0b190b5616a871488fb0a74153847304cd11de3738e7a81a303440c681871cad11c636c815088db114c14844598b8e173434f4453839e077a228cec922ed052e34686870d1e42f200ec01d0295037e00e80de85a30074168400f803a003a224c01d0a5d10ee00e854e825b00740964031803a00c204ec01d013910c600e9344885f00749a34429803a4d22202c01d14d90fce00e8c1487bb00745e743cb803a32021e3c01d18e50f0600e8cf2877b007455843b9803a333a1d8c01d1a590eae00e8d1e8723007467c437b803a33521bbc01d1a65076600e81d886e30074548436f803a33721b6c01d197d0d9600e8cb286ab00745b1434d803a312219fc01d14f90c9e00e8c588647007462f4319803a30c2187c01d18c90c2600e8ab4860f007454242fd803a2aea17bc01d15310b7600e8bb285af00745c942cf803a2df2166c01d14a50b0600e8b3c857f007456f42bd803a2b3a15dc01d16890ad600e8b36854f0074592429d803a2d0a148c01d13b10a0e00e8b1884df007464b4267803a2cba114c01d181d07d600e8c0083d300745ef41d5803a2aaa0e9c01d18a1073600e8cfc838f00746764197803a33920b2c01d144d046600e8c3c81b300745f640d7803a2e1a067cec921e902ae0a786c509b1026e050811727e5022600e81cb0a5d020e66c801d19ba0bfc5f1808309ea32dc2b786d926da219c4348ccb22821d642364083803a332c66c8cdd0ae645446608083003a0a9c66e408399a6007421c856f19ba15cc17f808317c614bc1cd8667014631dc1d281c302be1b643e592088107007466e857303c6334c4358c7705fe2f8c1cb856f0e96332a019c70f0e2200ca02fc357143501563a2903b01fa3ca2015c01d002e335400e805518e6003c61883990055015600e800f186214745ef839b005700749ea8cdc803f0bfc5f94017803a074c00f8017001e317c69983312222214c42f87c30fb6071c607851d03b6329401b87dc802f007c0e9802b002e21ac17f805506620e4433a831704de035c14e405587220b02015c2ff10d600ac14c833107220dc416b8283038e1f5c02f8ca9165a3272015c2ff10d60e442b98c211776318c19682830ab22ccc0f1866e803f007400f800f03a60dc411480f10e8a022419880ab04b214740ed80e9102e08ec01b86e702d205b479481190a7614cc758906b07ae01540cf819721763d9c28284fb0056020c3af876f01b2026c0da80cf268a07340628c9e8157007416881d481130074007822918ca0e54817858f0de221b462c8c490fb6022405586ab038e09fa00fc1d302ca007c14881d4803f21ac14c81d5072a0a0c17f856f003e4f54605801703d1059643586e705fe064c0e981650cf607d41fd82b483eb074c0b2886b0dce0bfc0c9851b07f60af20b2c2ff10d60dc414c81f5002e099c0b2858f05062ee20fac371184a07d45df42679782309c0fac2830aed074e13381f503a600741ca82bb057e34cc43582ff1952046c60942bf803a0aec198867b0e860e54888855910a6161c871828b2786347c43582ff09520b5a15dc01d06620dbc33d83950db20754817828b10ca219c42a875705760afc5d985c118290afe2b7801f0e860bfc2548c0c85771acc38b868b0e09074e00e826703ea19ec3a181d316c61704316827e83a7099c0fa839503a621ac17f82be83a719ec3a183950ade0aec0f084a903a50aee1ca902f10ca21542c78f7703c212a462241f584ce07d4140801d057634cc5d5911110a6438c2e0865b181d0aee00e839527aa2d12140c01d15e107d61338281057607d41b98c630ae60bfc0f18bbb189e315c92185be83eb15cc0f181f516ca163c5af41f58ae6078c1ca856f03ea074c2c78aec85771d0c6338c610b1e12a462d428184ce0a0419882bb175e1564435857305fe2dbc0f18fef05ad0aee1ca856f03aa40bc00f88670f8e21ac2b982ff03c62d3c12d8b6c85030a040fa886b0b8215cc15d82cf23b60b642a4833105ae0b346918fef19290b5e6038c130f7e2f32167c4f50a360cc41678d2317fe32542ac8fee859f15c41668c070c9a4a9a166c57106620dbc1ca85bf10ca219c43688550f8e1f6c88883b104b632a215dc86b06620e542b781d5205e007c432886710aa1f1c15d85490ab644d4651825b18190aee2b786d923b613d428d92492a021acc68e846f1a190a063a1886b0b8212a437382bb0cba1b642b790db003e1acc69742678482099c00e8281001e0b3428d82cf072a064c43585c107f61b9c15e82bf857e308215ec3950db240bc433886d0eae1f6c15e81ed25562ed41b99322859f007400782cd0a36318436c8c5318c2064c43583fb0dce07b461f42cd803a003c1ca819310d617041fd86e7056a0b066108c61057f046c5dd42b58cea0e5436c902f10ce45043ab82b5057a198c85483ed1832046c5da42bd986e30741968614856b314c62d8c3f09723092144c06102450a0600e800f10d6170414082b505760a2415d847905390aee1b78ca7182234a402f82cc856b0cc41ca86d90ade0754817801f10ce1f1c3ab82b51816096c65042b58c2a0a2c5f442a78ae60b6214ec395192a046c5ff4289872a31fc08d8bea84df1b9c2da833f20cd099e1338b61072a1b642b7902f10ce45041408b5f0946)))) (q (q (q (ReplayFast.packedGroup 6 0x163c58b4271892e106c2138f4c827704ec19f8143077904ee09d832684b7096c7a984031e99096e20684191e9508a600e89c082b3414c201904681bf1acc88888590eae037c20283c30451037e06f911110a6438c0ac827107b9056623081f481bf444442990e303d240bc11440b7a7da13040a89389050202dc10f895d00960e649ea84a5057619ec3b4847c816f4fb426081510ade0e849c4828106f20e1415f839b28ca012c06f86e10962219443387510f8e0ed4373832527aa096c05b84a502b240ca292c0370a23044408a8e6e89834e2400793ed0e821704a32867b094a156402582bf0bf20a0225fc6d913ad10ee1cf866c86ff10ec1b6437586ea0dfc16744a5897e0a7415d84a508a512fe15d84b9801e0a421e3c3a9002d098e1e3826306f50fc61d29313038605cc2eb4355897e12e42608e8a869b05fc72b42fb82ae132c17d42b98b2a5242106c2b9246101de292820d073e01dc9ee81db245209e2199c3550e560d3218ec28106660b3218dc00f0575083617f820c84ef408433f902284e7157c007420d841a149403bc0e904e601dc0eb872084e70e8c07486e9062209e2106c20d23a20d6c14b420d813209cc10683a323a20d6418d831d04ee0fc42884525803a0a72288c2ff0a2114665938ad10c622d1a288d1d1070e0e1428c851100ba1b64160420d87460832139c2732549146634986588a230aec15e8631054d142e09d8af2804f009c33f868321851426284840d08064212284d07508324282280d09f083241ca0f4c395073607a227bc1190d6607321e5c6db079513ce03e82cc864f04f419342fd83920bf2276c1c9060d13ae33d849e89b7072c16644d982ae0d1c7a3425590321b1412a84d587120d12269caad0cca29a2260c4bf081a3a6225fc4b90846102c74644b9884e109427644b38a6a3f1a197c335065d12b61a3838987121d9a251c2ed05560d12250c4cf24fd1276908911287170e2c20c88a2892f393c20c8e54892b3b5c21f9044891f34243708c8888cb072c0ef43bb841634a21c9c5d10b4d0e2e1c5841b08063a321c5ce81081e41ba013d0cf004e431a1b2c4f923550c5e5818b0508e62c32182d0a507c643cc29542f78a6e1272145c0170bc504762ae811d219a14f485a42578a6e095a143c1c90891082e59c8b1b072a2cc42b683ed09f6128c2ef41c78702156435980c483570ccc0d5401d838e016c33d801d03b6082c0bb920b0cd20072105c1db01d20e840078741042223fc1dd401d8cf6003c3a0867b0cea00740e393ed206a082c15f41c780b6013423c81c6844f0dbc10ec1cb05f9071e01a80878396075202dc67b00b6071c0078741010d082e14382bc810f504c04c841d013a021a0e3c05b0056016c33d800f0e8e0a1404e86e7010f00dc30990ca80b719ec043801f0516016c33282ff0cea184c811408790d6004400f82ff0cf60e2c33a805b0c261b9c12290c4810311e42428cb8809b021c57c8081038e013400f4087810e071e04080111601060e2c291ed0afd021e040886b010d020604080d90306035c2e082f7044e072c1b24183801e07341c88465038d046e0e383052205020600781cd0cf602040e385bf10ca215488186ed01ad02061b2828b001e19ec3a3866504b24fda02dc86b0022007c3038b0115f201361c9811a804f1a2c81a4011a17203840fc83a128ea007c17f857300ea004487b85a1004e016c332804c80b7181c58e839b27aa08fc573404d85fe51d485c867b074201d4008857321ee03842d0802702e619d430980e5075203c484e804d1d42016c0c1844903b20f5c3c68eed0ec6103c0404183831a416c18a8182809b087402180411dda408c84092f71fad009e33d86750c260c5c107909d14a2009c7509169047e3d7c09d8aee804f06147af804d2102102458b401185fe19ec33a86132172038407294750742007c373802702ee004404a86650416083c7af8ea1030a2942107c607162d082e33d86130db2060c7568f650c0e061452441838db24312013c57303c651d485c80e101ba009c0b484430cf6039417f820f074201d433a81f9003e199419b86e70cf6184c06980f10306123c24b41838cf6184c1c2806103060ed40cf820b0929125e24b8ff12152431475685eb0c0e46ba24bc6d90c49125658884731625123e23985bf10ca21a442a87af0b2e2e3c3e78b96891701240914183a866182200fc48905fe07e4a3a801f0b1213d40c1848f0db211e488f8bf110ca2154881846b22222d2c310848b1769060e6028bff17ce181c0c1910308d644445a68621176e122e0618fb3047e0a3c09141838db2122a00fc48903f2060c17f8449092a125c00f8bff17ce1b647bb85090c0e122e429885921c61d5c258870317921acc245449788f211cc5f24495980a2fc42378bfa8913060c24482ff039629a423c8a6489130bfc5ea847917b1060e17f867b0cea12240c9886b07f6060c5e48be717fe12c4370886510ce21543ab87cf0c2a301419681f917b1060e3738663091e128c23c8bc50dc2154c0c190a8891f11e45f5448985fe12242478bfd08f21222247c19310d60bfc28d83fb0dce123c5e48bcd297207b2247c6070cf619d42478bff0db6141430990b2891f181c33d86db0cc6184c862448985fe15cc0f18be8835715bc36c85090355120e358855126c5) (ReplayFast.packedGroup 6 0x7343aa800f017e3c94305859b010a1c34072857301c2070c091843706be01842659062825f184c0e64105801e3c9430940bf817202140078f2504e60e3438681f90ae6038407281230b06018405f85a1020a04cc1af81bd025e1cb4124827502620bb41118341002e016c0cb8af302863342111c1a9089216ac2d4412f84e60e34386871f049e174c09785470d4a04c436682db035211240b885a8825f150421b813705c604ba099c00f0b4a04cc162410586c2088c88640b9843202e426681048473003c39e8098820b048c139838d01860412115c01b04e9086613991db001d02e6139838d0e5a1ca4889800f0af6048c05c8105098609d2058c0b10031080e00c861301610806242801882eb1a3c0ba41f7848a082c2da41ed877633420f5c3351619077620c8f4083b70b247d541d1894e13720cbc01904e21e6418941758d063ff20b2d2bd07260f920acc00f02c9044e139855f02c9043e2e6919481bf0fb400c40d781be0fca01ac0350031015608a9036806b0e9c02a80350aba4c7c06b834482132b640848ebd04623b92084c22f04663f0a076c5010806103484140d78ae64d648ed40358bee00d433d84a50e2601ac14880d7006e077206bc0350cf61294035829100aa0e9c06b911b09e6042437385230a263a7206bc7130522035c01b841d014e065c1f69019021e3a5206bc6e701d900d62fb86e70cf61294389805500d60e9c06b8291006a029a06bc0d72236025a06bc0d701d9042614886db09d903b638980a7006e076c0cb40d78e26069c01b80a703da065a02ac0550cf601ac2fb80ed01ae0a44252846d0e264ecc05b80a70dce00dc0cb83ed2032043c0848e95047a3b9a06bc3a700d6035c07685f70ae6157498f91db0baa146c06381c30b06067439c81590226197479986d91476092a0acc55d0ae603b42c1873923b60e9c0e1819d00d64c7c063851b03a217dc0c48e4100924e9c22881cc82271444086c1cf048903b606b8171078a4ecc18e40d78bee01ac0ba829101ae015407681590126010c01e810d0225056606b805501da01ac7df8fa5007a115434b8158821b043476a840d1da505d62ae857301ae01ac1d391db02ea070a089cff908063fda06bc05501da19ec0f581f702261e6406b41f7894a1c4c0fb92a901f907ae2b9855d03d6160a0fbc06b05224e4472041eb80aa03b433d806b01ae1e6408981eb0522129472087130e8a4aa49c841eb80aa035c07687990e7201ac05386e70db2093206bc3a700ea035a0c4c9d513ba163c4e640d781ae145201ac0370dce1d1485683ed039e00d202ac3a723de015207ec0370455015603580fd0cf60a442528713006e1b9c02a40fd8bee062433d806b074e42e4148815d2236129405380370dce065c1f68f1f01fa40620cbc26f038e074a0c4c06b031242e4148815d014e17dc01b86e7032e076e29181ec831301ac1d3818923de0a420c4c3a723de0efa0b8c32f1489044e95a8e71081e40f2074c355003101de22c83e680d703a4090811305fe01ac03b828f03b5044e17f806b00ee0e9c1da835b087501ae07484bd01d2076c089817700d5044e17f801d053a044c0fb800f01d20e9c0e2856703ae11240c481eb0396020c1b682cf0e5605c4429821906a2438c4268296831303a40eb844903960bfc00e829d01d2075c224811303ee0804007808306f60db41678203085e0622101c2ff001e020c00e829d01d2075c1b6811303ee0b3c31883750ab20dfc09c91290375062617586ad06d20624928411385fe077c11c80e90226075c04441138472076c0af82ff0406044a11cc2ff0055080e17f817903b6057c1018113867e0dc418381130611080e0e58263063101ae03581208403076c17f800f0e8a08041808345006e1b9c11d8eb12176006403c84132159080607481db05fe007414e83a70a3a075c188834704f207dc390406b83b601ac11d8094839b0e2c00c4197839207520b2c713094a13ac148411b87a6006208cc4f10a5a13ba06bc427081e412a04ec517003300640b28b00809b1ac406240198506035c02680190e7e2c6a00cc573013a160c00c858481b30e0c1d0857326fa42e4a3a873f08fe220c1fa40d781ae07244e740d79492027604e941301b22be4150832b01ae0a0c0fc947506c60f0a06cc0d7050602741d081f928ea12a493983c302be30e43f08c4081af0a0c95c809d074215cc9ac8584813b046c389873d094a003c148809d091a065a04ec37915f2046c39e800f072212c443387c710ca200c2b786e70742035c38984a505220a4c1cc837d07961cec1c381cd02320d4c19582a1059619f41e083030432036411c820304f60bbc04e9026839b046c39e83a1067a0c9a08dc37902361cfc33d84a50ab20e0457c8391018a4e2427b411b86f22be41e1811b039a15cca3a815f0962219c8a0828d03c633da08dc3c306f22be41c08559023615cca3a815f073203143f083bd07ba08040f18f3a87bb078c5c24201867a0e0c356947502d20e842ea90b90ae600a49a8861301ba175c10080a906d615f428d82ac8787029c0268cfa877b40bc3f0886510aa440c0f18cf482370de457c829d0236035e05b80d686f321ac141432782ba08420b2c1cf139e05942b9804d064e481458d416582ca003c1934165839e0592193c2830396292414c8b1d162a)) (q (ReplayFast.packedGroup 6 0x6c60d881de810f073c1488087039e0a440e583c703a9021e142808683f70dc41bd82cb0771046606f82550231055e35981fa8277197409d81571eb505262248149078a0b320a4c2cd28ea0b340698149002218620a4c2970436034c4de83a10ae64df41498a5f04da214c87182cf25520c340148148859f4db4534426d83f22abc1c28559074215cc9be90b9226a11ac53b862105da00a413693a307e10a4e0fc8aaf01a6440c05780d3052607e4557885310b6438c3d5884b06a240ba152c07b05a90a5e00880d284db4cb41d080110ae64cc210dc27701a5071624f829081a7034c4ed82791559034e14e857301a60a74224915109ea086c579823f150e1b6c0e28ab710ce450414e947502be0b3c556421b853a034c3d38abd2222214c87181c5853a0bfc55b936d14dd034e22480d314c6030c17740d3952601ac537829d0ae60dcc14b839504362ab42df8667054a2194434886d01a61d443d787db038a09b48c683a505e62a1a177c06b14de0a7422481e1052e047c0698aad054a0bba14bc29d089207840358a6f052e1aa2177c29714c50bb69548d79061a0522153c2a708ea099a172c1c905c7073c5234035814200d407742db960e1ac458742c7896a50ea0a7c14f02ea08f478d414f9e32092479040cfa2360e0c1af944b05ca053c067422d9d9208b213fd12b07cd09ae743822b1d2907d61158e9283a74ab40e6409587fe025206bc0d704fd01660d180590ef5025690a831e800f02540038f9d043e397a04ac0071f3a098c1248f971f3248441ff83291f41001e16d8f9905c6397c04a822b1f2e48bc0fb80431e62146c0039471022e06cc75c409585c6397c16d8f9904563e5c0e981590129074e1718e5f05b63e641158f9724223e849178f311f2a0bac163832301be074a04ac2e31cbe49347c6804305b63e648e980950bda01a47cf827d1dfe3c2c13581f485c70b6c1258f9885b720f472f826f247e3e5a16bc00907cd0b46950812902410b3e06f81188427084c0e789e68427022416b8213164e090414c8b97171e163c5c84213859e072c22482d710da1f6c109832d10d62da2109c3a906e64c8c10942cfa7862e32165c13d01c50a9633382a481c7038c3fe42b18852077a150c00f044e072c22d8559080a075422485bf05620a8a14bc0230e850a3e50c828d84ee276a107c20f167d071e03d89da8343068411e822b20f9068684b81db20e5066e0c8823d021105660d081a7033605640e391ab1f7e06840d3819b02b2071c2b981c3074e4e8c8d541c78ae6070c1af91ab011a13e4259813682b3056419d846d02b20cec19c802a82b3071c0ef828d011605643a2803705821b9c13383fb01be42b20e3c19b016e0cf415e8281051e0a4405781c7094a0a4c01b86e90dce0a5610c8ed0838f012c0e382c0851f003c15d8559067a0a0435980b7057a012ca2c885321c612c4160428d875211b200cc42100310a0e1ea801884f7121c00c427988f6006213bc479003109d6237801884e7143c00c427189260062137c41b0031098e20c801884b7109400c42558a0e0062127c5050031093620a80188497103c00c4249881a006211ec40b003108ee20480188473101c00c422b88060062110c3ef0031087e213801882eb108c00c413389f604ca030c17500c101362a8804c8433045c11e419983321282109c4890039080e902800e83ff020c51041f78b8e4652008c0110039007e00f801c83d706741db403380660f320eed2a128c202c2010c5c70041076e20b801883630b4415e418f82a2031c93d80a682cb1f7c27184e11f010556224851b22dd052e7bd87df09ca40620a4c21f070a0e7c1b5407d80fa0062099c3c9052a1ac42a88349100a3f72082c14b04ee1a0c344902a81db073407c869c817f061c0c08f2c81732c1c0a18ae481574adc9b440858362063c22440818cea079412290b68047020402d8022810302ac04284490046020400c40ab801e02e439e823924f2206405540b98a42086200ac00d002a0252040c1cb010101ee303801880c3416c3438ffa804702140118449043213d403d86ad001e3c9403040ab873a0d0a030c00f00d607e40f581cb19ae084c5f0402384320184042802300f619e40078f25034e00649508613047221ac05c407b801e09cc8ed8273071a1cb43948023010a0184007857b00f600fc0d18155289208aa03dc105001e0e34139802300c20214396864f07d201ec79280190156069c95080ed04b602e42948af327ae076a05cc6e703ee1422055c019089202ac11d83eb0082509c9b340ab83d6142c1a381dd09b1008e04280ab020a008a055c08500c209cc007838d03c6146c046808b0a7616140b282210156135c360871f03fe05243c7408580c2003c868849d0109008e00780611e4a09cc1c6870d089202fc099872d0c9e08642bd80192542080c01191b90172003c139838d0e5a1cf4030823b07d6010412a423b84921354175402380461a4426e4203801e15ec38684c7099609d407b81bd8152047a099c00f04e61b1428591db0263484426880192542096a05fc00f00c23c94139838d0e52161440c921109a2006495080b98a16096a030c0b900c2003c792820280c3048405c8085001e3c94139870d025207343aa860b0b3602fc038857301c206f40918437221a018205fc2730172) (ReplayFast.packedGroup 6 0xbdc00742858966003a12bc257001d060e0c1800e85030b1400741e383c6003a139c589001d099e3d3800e84530b4c0074227878a003a10ec5ad001d08462c0800e841b16840074201a2a2003a0fdc299001d07a61b3800e83c3078400741e585b2003a0efc5d5001d075ea3a800e838b42e400741bf8952003a0ddd259001d06c68f7800e832747f4007419190d6003a0b9d1ab001d05be962800e82d74ae40074165a3e2003a0b0d1db001d057e3e0800e82bb15ec00741578a36003a0a6c55b001d051e39c800e828315cc007413f8e7e003a09dc73d001d04e62c2800e825b160c00741198afe003a07fc57d001d03ce2ae800e81db003c076915102b2078c0ed800f03aa400c0ba83af20de4b14079827504e632ea079c273198503b6007915102b208f40f181d501a7076c81e401f803e034a064c771004619da030c50d068e018200fc0cb003e032406bc2d10399032622480cb003e048c22781050cf601ac33a401f801e035c07080c90052032c33d81490ae601ac00f875301da465485291e9020903b622484c3099e111c03d8eca81af09dc0a4867b254201ac00f87530cea134c18140cb8cf6184a064c00f0b121122051c0a304de098c75140a3a10a087c743408181c20732027c00f0146335c127808101a61b642b7806b17c20e6c66481e5009e1cdc63a8867074a4504162815f02310206007806b0ae643dc28d86e70101028e00785730146034c87b8c75032601ac66b83fb0dc21b9c14b40a399ae332403581e50cea05e466884fd0146116c06f83fb0a424252027c6e102c233240f2804f023101664ed805913b902de7c2908509d241ba059c31101922742039c39d21c21872017c073005d012e34f81210246113407640379d56092c853400f816e00dc0658291001e01ac02582bf04ce0a0416080b3057902de01b80f3016e035a01bc0f301960a44007831b00d64e2402582cd057e099c01b83970cce1cc4432886710aa450487d80ff0df60b040b080df027d03fe0658291001e03cc03582bf00960e5c86f832527120b3426482c081fb10f42208ee081e7032c148800f06360ac403582bf03be012c07985590bf20a0407e81590242099c07283f708c206c4432828910aa4d5c98c82b481fb003c15880cb097203f2079c465059903aea1d80e18086122a06bc00f07420d0c88e40cb81ae003c06540d788a6072416680b7022a003c08580ff006e1b9c14a8f1281971b9c29240c984020c444ed40b583220f3c10940af85da45cc076408f8c22119c0df408784b608f40ed8e7c80cb010c182401d8e72007202bc06500b2276c148873f13a212fc373808705a6033402b8ef6810f275c2b7829105ce0b4c4e34065852201644ed873f13a20b4c02989c7019a02d41ae89d680b32744239838124aa214c871829128ea057c4eb84b1141a08fc0b789fd03561122029cd5d28e900ee74b82ed043e428c245943a805709444e3401d8abe1e0a00dc3af20a5003e1d2800f0522006c0e48149067608440078291003607240a4833b0c3a0d642aa800f0522006c0e4814902de0cec30e8153249e08fc1d29321041a0e3c1ac90f70a6614ec965802b02d6032c07580c900b205340d4401b88da003e035803b03d2003c3a2801b02ca007414e805303960dea029c42f001e072c81784c906de219430188550f71006e01d816500360dc201dc06b074a116c029803b0291014e035800f047e035c029832505020aec0ab82c080a705e4035800f047e035c22d802b074a44741da83590636014c0eb80e1011e05cc07983d7066e0f7c01f844a80a71564032886510aa014a032c39b264e16fc39986d90755014e89a8332803708a414e89c10482089c2ac838100d600ac0e580870542112420285bf00360034253817310ca05044b0877f10aa14f409c81bb028e11aa015c02b053a00740e2402b80ca00ac029871302750196029802b047e0e0426d81fa805700ac142938908d900ae029855902de1c4c33d83a5005602dc87b861d0676493c2b383590132485432e843121f6214c0578291014e045415390171efe10e427380650fa2117c34b845d025a4092057c06b0aa900ae015846c80a70874078846d015e014c16e80b705f9014e078846d00a6057414340af815e03c4236823f074a4c841bb83b10fce0c3a10ec291048201ac1d883f30736154c10e823f06ee107c187421d84820dbc10e8165850a00aa09dc4310a3e140c09d414b82ca052a189c31304c608ac84d4313a0fe0924838431184e209ec5934235846a084a03fd0b923e2169c3a1402d805a01fc24c43098d661bd2183c231173d084e1098b748607402c1159014859f0b3c115824b1d050b3e838826f1d1d07fe16781fe8603128c1a342ff9c7e110472b42f385e609bc1318e7685e739c410f904085df3a6c125909283b32c1c58487e715c9038e58480b901c62c1a002c0050f120762176c2ed0456092c74442ed9d2e09bc83b42d584de3a7a132c71f04c90b3e3188ac480333a5400c907485974ec41758ec90c2107d60fa907304963a120fac26f03e90a8e1058b3e814731d40f28cd10146335a14bc67503ca332406f90a8852715cc8a883a508b621ac0e1852102e60a8a080c56d020109b66808cff01c6341a12ac255030a05ec72e4255869a3cba10dc5f1080107560c580450245))) (q (q (ReplayFast.packedGroup 6 0x62e0c084cd1d4e215ca6e418982ae06061fc83fb0b220b5a0bdc17b0492098c7a5417b9ea608ac7a6415b849241d20a8c2491eb1014604e80508033006411c824d1d0d0276124821f1d29014604e90b321420144751823b210a05fc0c28f8903323d8208ec15d0025014685080511f1208ac842809d216604747b08181251e417a08ec05102f63e22028c09d216608ac2579084804f009c309805080db09ac137824b20e9009e168801301c2075485283e7004e0472028c0b500a20b440e6806d017f067408b817280db004c1448051011a01b408e83e280db07b405a81a302be2c9c08d89ff041e082c0274051817e007a013c1e1004e045c593912b02a21644036805082a309f412f82751805009e3098013026a44ac00981cd03aa030c013803a826b162c2e481cc825f39ac74782311cc1009e0138249025e430c81483071fb504be1248463218d02d605a8273053205340b040f7816a03dc13987d48257129c22340f7816a048c076c161029a03cc0c540b584ca184c132825702721a5c06d80ed0892027405a821b054103b6029821b010d02d612b80db027204fc0bc80ed016a0b7c08f40ed82f200f4030c01524160a42028c217036100ce66b87e715e5004e09c8157028204e4096814d0a41002e006861e800300a40c980ff02ba004c0198001257a002c06482b507fa073407b819d0a8e04d4076400b802601e40008013032604ac01992bd025d000601980130326000409d86590cee0e1430983fd001645c40e691630b9a1134134400b806600040088b2704ea2cc2000c0330026064c000819d016600cc0058012800300cc00980610002002e06482b507fa0202000c0610066004c000825d00f204ba000c0610892002401980130326057407f802902a2000400582f3030e065a005c029032603fc0ae800b2866130c1164001801a056c0288009001a458c0e683fd0ef21dc418683a50001014602894330b9a1334261854702ee186c256865682b711340668243039a1de438e834682a300cc30940618066184c0198013032600a42908177016600fc020844902ba032403591f901ee131405f806105560e2478282e0817f072c02740338066051c09f80bf015103b627c80aa817f1124310806b0396020c235885321c6514c5ec827517ad02a634b80a9017e07340198096817f064c019852102ba03fc01481bd257902a603c801280ab072c4e640338d2e004c0c98157033a50cc0e69153014604a409084708027064c0ae80ff01da04fc34b814703a202fc224815700660544054801300a9040e086908d04c6432202ac1a3034e055c081921507fe440418f82eb031203540f78054820707f40e0942b05d607ba009c5cb0d8e1a9400992b2815303b40c980bf089200cc0a881d1028e1a5c09f81cd02ae0624720809184120fea019c2d1032602fc224815701da074434981470d2e04fc0e681a70346023411181fd0066178c175931503e20ba437382af012100ce04581a3034e051c0ae80ff02061b9c15c815b0dc607ac2d192ed08861a9c054803282b717f414d81f1078d040e0d181a702ae1a4c0a3869702ba03fc15683c70123023404582eb02b64c54048934d03e218041af810306964caa156c08b25da0acc22186a7078e02a415694368447055c0a3815d01fe172c36380f70d4907f60fe82630456427a0fed0730492420a0f3d0070492400a05fc1e705a200a40c9815d01da05e4290813f0d2e07440f381c301ee0e9426586e7068a05c405f80d52089079e076869703a2064c0ae817902e6070c1d382bf075a07320e8c0ed027e064c0ae874f22c650cc24d8157099a070c0e883a52862088a0e8d1eb038503b607680b2837b130c005822c81db064c07b82b501da0af40e6815d005207440d181e681ef03dc0de92b283a30ad40768193057a0734064815d01fe0b0432c813b0e3e1c8c8ae817303860d7c1d281d100b602340d381fd078e013a0e8c6e7022e14840e884f900820b84030830102e22c9c12984948583008c0eb874281db03b442b81510bb64a84a3086d901450afe094817283270b043098193057d0b060c98697057f07740d0426585a206820c9d1630b9a113424d82c1057e064c09d83b304d219620c9c49b057e50cc0a68193050a099215fc697057d0b0612e849b01090afe15380e8817f08ac13180bf20950af607092bc85773b8c1248ee8856b1a5c30942b18d2e44ba14cd16f07c201141f18591096e03a213cc27904ea27420edc697027106860ed81a083c7078c14c4087810e0a861508e7f04563a2a153c5db03b9043608684be8543092c137906c816b094405a41db82ea08f40ed906e8027002c009809284ef09dc13c89da853b03cc88a422da566151a069c0d30539014e0a0805281a708f406941e3847a076c801405380a60a8408c811303c6056420085fb04590a8641e805283ff07fc58140ed81921002029c053040205640f1811903aa044c0d0829d02de03b214ed049045640fa076c1d501da0a66807822b200903b60d083af01d906860d0906d049241e20d0c22b04c64242076c45105b60682029c23d01d9003e029800e803b007400742938526003a03fc07f001d0a5e519800e82ab055400740d981b2003a055c0ab001d036e06d800e852b0bec00741f983f2003a148c365001d047608e800e8513) (ReplayFast.packedGroup 6 0x5c0c8801b0346067401682d101e2079c189868d0dce094c78b9085006241d2016c173022e00b400080c901320c840f3802f062d00b60af8541086a110c09b835f0501006e06b81570322006c09180ad0b16038487990a501a2018c1518af30fe22c3200dc12102f203c4373801b0b1603848528699006e03e404f80d5013a3f647339027005a3a8a00dc6e7003500ce8208249207900be4d283af04924102013c5e31e9e3ef482182c315c9008e0898147086500760ab80e1214a43cc2c581a300de0bac1e380cb15e633240f68cd70286037c31e4017803a055c00b81d5034e008a00ec1a702ae005c0ea80270436007419c86e701aa01b2013c121039a012c07c80010d3100760ab801703aa069c10d810505d9005e0d38123015a055c0608017067a007422780cb010a04fc03b401d802e069c20e833b0242007409f80ae803b184c00dc0d50145005e0d381230182030c0ab801b0b16497400b401b834e048c00d844d003a008e30980d6803b006c0d38123089a007410d869705d900760d380d68037069c09180c1018602b40ab80172876034400d83c7003a012c0a386a301c6020a00ec3c702ae00cc0f6401b834e048c0ab85e5034a067ca188280802f069c09180c10242067c0ab80db0caa0a2416881cd003a0412002c15707a2005c00284550caa030400d81a7033e048401d801da84613e200dc3d1002e001406d82890856115406080bb0caa13fc00d815705a209bc115801d006e073407b803b1ce64b0c34682b7075e3a4430b8027004606ec0b580ce804f0f447d781cc8047398409781f30c662dec5bb838102010076056815703460674221813728460d641af83c7076a0762002c01b002e0b44131822b07a2001418981cd2022069c346904b164e0ebc0b58b02800b006c0ab801705a209bc11583d1000a048c00e81a51ca2009c011833d0075009e1e8804728421044994806d03ea0ce425d848e804700740d2822b002e055c168801b000a09bc1e8812f0426008c01d84511049007600d822b002e055c168802707a2001407b868d164e09bc0788e7302d60ebc65d8283003a398409792e30931007600d822b002e055c168802707a2001407b868d164e05ac1378e73075e048c09080a1008e03740d48e5b003a19cc17a802f1cc90076115801702ae0b4400d80050242048c050804701ba04d40474005834e06740b780051ef6081c7c14005834e05bc0d18157007216542c885c5276201c405f81a702de184c046819d0116055c500817901e20c7c0a992dd003a09641d183c7051600140b180e71e3902fe60d867319120cc435a904e80e30bc426f933500e100e60d3816f0c2606740ab861108ce023c2f685f30d36051c01c807180e20be417a8fea80e334147f140398ce63224645858f1921009e01b9013034e41340b782068037005c168822b087a10fc01b80bf1dc9005e16880170246006c21c826f04560f440bc802703ea046c7288039061612ec3f2877700e2067c72d8127028a0adc16484451cc101c67288121024610e40bc81a91ce601c4112812507ad046e00b83d1004e07d4137822b034a39cc1e881cd0b86046c15886f300d9046e1e882ec804f005c1e881cd0036048c061815724360bb200bc157034e068c0ce82d1002e075c309817504c608ac808904b075e0f440bd802721424914379909e804f098c115901107a24aec84e8687042a009c25d923703f9005e00d81a307a20b44046819d034e10e4131822b09ea191c321864b02d6497400b901102f6412c7e083af0f36020c5628b09160a15c4240401782ae023c22884670596005c14582452155006e0ab801b04ea046c595401b8002098c13783d100363a9410d82ec8037000400d82d102eb098c11590a2803700040d3822b0436026480d801b160500ee06b822b020a086c01d4107820e08ac1378e72820f39c4125903c820b04848b980eb0c26051c32e81ef03e903de07b822b04de39aa07bce690496400a068c0370d121a340828e6d04964ab480840cb81a2032c082812101f2073406581050cf6038413f40d181ee03440658313253e041207dd01304564022068c0d101ef07dc082804307ce19ec89540d1819604143468689200e08ac94f9010810b2bcc031cb390fce2cfa01bc0fb00c60b3c01b916f01e650ec02490cd010a03440964085810a018c12d82ee81a303ec03182cf006e45bc079943b0092115c2a2858b010a03441258ee5020e042201bc085049603dc0a6808501f6018c167825b05de48bc0ab8f55031e04440c28149136e26f413b856d0db245e401b886510ce051c42a9141138a149c99e410984a204244e340f780c60b3c07d80f702fa382c0ba417d849602120bac0d10025021607d8063059e3a3c6a5823d05de0214068801301d503460ae80eb0246038426184470ee5021603182cf01f63a3c11e82ef245e352c0688eab02ba021402482c681a3018c16780fb1d1e08f4177922f02aa1dcc8b7814d031e05e412a80d102ee0c5433040fb80c603ec74782491d3d03ee10f824b2135021672481b31cad0086010808480c75184031826305a9018e0ba818b032651840cb885700ba48547f680791f0e018c3d18765030204a42678f231eba03ec0be419784b642ba0c9c17528c241fa0c5c1751d0648fc74f4175843e3a0c0c581751d35)) (q (ReplayFast.packedGroup 6 0x7c07981db0d02046200fc019007a02d410480928033005c043804901d207eca1d4017802e02d4a2783fa802f005c95694611ee1005e05a8090801b007c002800d002e0062006c01f000a055c0128023018e009c00681cc804f031c36c80088047009400f813f0046074c34e4025804a05ac0cf81d6804b001406386d928c205e40aa801f03be01b2011c01f000a055c0d680190f09007e950802302ae010c0878005004e007c0ae80ff033a06443fc8173281601a4016880d0049008e0028027003e077c0d3816b033a008c34b8455007a2a5c18f8173005b01a401a4023818e1b64016401f83be009c00280a9003e069c0b58022805b00b4124822b016d00b683a82632141008e0ab81a7033a00c40ab8045033a05cc016809b022a042c0114031808a0c8404a883d1d92040c016810b02e6026c777402d93a212fc02e8173013603f2013d2a1000a069c0b580c7033a055c33d81df028205cc09680f3008a09e404d86d91dee42b4847810b044206e200fc00502ae044c0a3812d046e09e400a4019814e1b64004801903be1442004c18900110066053801902ae03cc0a08191025a1b9c036800b0b1650ec34b8049006e094408489c701be11a451786b1146d00660ab80170cba3b241fc923100320cf419c8451001607342f2812302190066002801702d6055c764923107f2031c36c84510015005e0ab80f3028e08dc0964015802a005c00c827b197100660a083a1013204e49ac8286802f28640fc8010802b02240e78141032206fc5068139025a28bc36d832d09ea044c2418a368023015c51b400d87c20ae436c800b813a3a8c12590a0800f1484000c00102ae00340034009a8c2215c051400780020724000815705c500060008157136a00044eb8009031a05fc00381f913ba015c0d582271392071c2648399047e272a004c0010022002c0ab8097002e006400a800900f2073200ac1570002025c00f8a0122fa005200fc0010016055c04b8ea324ee01b200cc14103ae006200bc1410022002c0ab8001012e180c00b81c303820e9409486e700a100660e183a5068a05c423b40178c06005c8a981cc802f01e400c4009800200440ab80970c26280411480d9044e271c10280cd0011005675192851ced004600084bf0002055c36c863e801b07240a4400b82ae000404b84c300260574014800d027e002c1ef829d002208341a28171021a11da008c00705c626d2005c013001a04fc00081570892001c000801302ba00a400584c3029a004c014815d0a8e000400889d1099e055c04b800d015200dc8b18449027e133417f8441002a39140c381291c8605941804015800200444e8801302ae025c00680a9006e11041248e4723a61dcc2cd83d880170124005401182ae0a1a006c00101660034088800104ee274a006c01302ba133c000802907be184c0ab8097001a395400581b31c8d0036009815d0986000401483df099a055c04b81c700160d3c03f81290492042c722400b898605342a384b502cd00267258e63045e39ba003c07d00a900060ab80010242047c00a803d01560a42000c00100520b440098157000e052409f86130012048c21680e1007e257c0eb8011026205dc11f850a800f000401482d10026055c27a8007003e184c0048123085a038401f849112be1884356871f0262072c00f818701062c340da82a48013047408b84b50399001e003800105a2004c08e815709ea080c004811700d210b4154926d01c2188434b864b12be1ab4098806b005e002c04183810e2e214c42c90e30eae00340c38a46801b1c1c56a85bf1651002e0e5941d147d0026003800101ca0cda003c2d1002600a4000811d02ae003400a842d02560734309813f140201b400b821d04890006014811d029a001c00084c301c20f942c980a50a8d00061688013000204fc3098007039a045c0e2400182ae000403082d10002001c0ab8009020e08741a24009843a05c2000c0070026000408e80f10012002c01e8037004e184c10d8203140201b400b81fe804f0b440404007802600040ab8123023e10b4034804101c2002c0168039000e00c41688026806300040dd813f00221462003c001000e3f540198441006204fc593403981c2004c00082d1062500ce76082631d7500b600980010246047c0348157085a002c07080410c26086c09f8027000e00b40188ebb04563af2018c4410466084a016cfbb04563f0a013c0e10246004c000811f00d2002c2248027005a08bc018402d804e112401682310063084c13a81cb16ed00be0f3822b04c64042016cedf04563b92013c02301f6110411a40239d8a08ac763401b806608ac131904a802f001429080d50026184c34b8293011100160ab8005002e064400d821b005a00bc0d184df24c20354075904500460ebc806402382d619ec07880230bb217b42f7908b20ea3f9c033900d04c21eca011c61122ee172401193b1004d00be00b802d02d6006c10d815701d6064407b8107075e0914373806c805b184c00dc191002e055c00d81a3011a00b42c590f300de42948ca82eb266a0f1c065802f15e62bfc59f829f167100be0b580b9048a05447b0402d85a2005c016816b032200140f3802f0dce09140ad9084805b006c0ce81a3002e00140168031022e115416881e706261a3459384411dba092476c4031800a) (q (ReplayFast.packedGroup 5 0x7240a0800504ce000c002800b001a0042002c00900060014147400d8012000c1464005801a050400483a9000a060a006c08900170504003820080130024001800d001601544da400b801a0b92004c13f000e04e2000c0010291001e00280068007000c00380b4800b004c0ef8001000a031c00586d90011002e0ce8001001a002c029805b034e184c168804f003a00bc1d7801a801705cc034814103860d5c3fc800b0002003400b800f043200540ab874300ca0f6c0af401582821fe4000800d001e091c063819125421b9c0a5400f801a005c0a0817300d2070c3fc8001001603bc05e805f0ca21d0a005c00b000a014a005c141025a03cc00b4001801e000400a8157001a075c0e283a102da05a40ce800b01fe00a405981411a2e151c8df84ab0b2a184c9d183e70399002e04c841d0676035400a800d0c260564004c009001500060078013073e0054006827703221b9c000827103ae01d4129819d0015003e00280148003000400789d6800300044eb401584e600540298017801a02ca00ac017002a1b9c0a08211001a075c0e281690032080402c80d50a21006607084f8802f004c19d81af01d2454c90a8072802b02c4009c00d0c25000609d8a370702156400089fd067a0e0c11f911b141a0d7c02680c51f1e28ba000c00113b601ec127855906120cac0c88a0c801f000400186d9001e27f444192730dce0e7c33a81b721b1003e00786d903222834373832b20d5003e19e833b13fa283414f81bf145d000e00280b48003000c000800f044e0052007c0170042000e00081e10482004c00080190006330c68e8cff00d62ff41cd8d190de24fb45cc4003802e04f400c82410026000c1c086b1026609b4662836904522e6a001c017000200346658d230db24e7c1448003193605040078883052a3d9a00cc1cb002d004e0008012802f003400081e10891000600b813f0032007c000813d0265000609f80170032007c00081cb198500860e581c9143100060a0800103c9007e0068449151603cc2c78aa70002058200cc00d155204fc0e58cc4802f051c09f800d155e072c665400d8032003400b81390042056404380e90d2e07a47209163003d00860068273054d00660b58018803f02d40cd802a8033003400f81dd0032007e00680b5018e007c011800d002e093c01287d50041009605a827901d20aec0218fbf029e03d44e94023801a09ca00fc00d04e6176a00cc00d003202d400b825702be007c7e68041050a0a5c09c8147034209e406982cb03c60454799401f816a4a2c0ca806902e5006604380b124ee06ba00bc00d002e006407681a08033006401e81fb2876) (ReplayFast.packedGroup 0 0xe00140018000800b00240a081828007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30185 : (runProg 6 (evenMask 217) (s30185,get4 s30185 0) p30185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h40 h60 h63 h64 h78 h79 h80 h84 h88 h100 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R Z7641 u88 88),(R u1 Z3 1)⟩,⟨Z934,Z4833,Z934,Z934⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5561 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2626,Z6560,Z2626,Z2626⟩⟩,⟨⟨Z163,Z4008,Z7755,Z163⟩,⟨(R Z1199 u88 88),Z4991,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2040 40),(R Z5667 u100 100),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2844,Z6842,Z2844,Z2844⟩⟩,⟨⟨(R u40 Z363 40),Z4378,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1380,(R (R (R Z5363 u20 20) u84 84) u100 100),Z1380,Z1380⟩,⟨(R u60 Z2248 60),(R (R Z5790 u103 103) u107 107),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3072 60),Z7084,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4599 u107 107),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5464 u100 100),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2484 u80 80),(R Z6188 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3454,(R Z7341 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R Z7673 u88 88),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z4857,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R Z5592 u107 107),Z1834,Z1834⟩,⟨Z2734,Z6656,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z4043,Z7785,(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R Z5023 u107 107),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2056 40),Z5689,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u49 Z2895 49),Z6870,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4464,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1411,(R (R Z5383 u20 20) u84 84),Z1411,Z1411⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R Z5824 u103 103) u107 107),(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,⟨Z3198,Z7152,Z3198,Z3198⟩⟩,⟨⟨Z605,Z4666,Z605,Z605⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5486 u103 103),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2514 113),(R Z6292 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3503,(R Z7509 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,Z7691,(R u65 Z64 65)⟩,⟨Z1128,(R (R Z4938 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u40 Z1940 40),(R Z5615 u100 100),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2771,(R Z6719 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z286,(R Z4098 u107 107),Z7835,Z286⟩,⟨Z1317,(R (R Z5314 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2159,Z5723,Z2159,Z2159⟩,⟨Z2989,Z6953,Z2989,Z2989⟩⟩,⟨⟨(R u14 Z477 14),Z4526,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1462 u124 124),(R (R (R Z5406 u20 20) u84 84) u107 107),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),Z5988,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7238,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4746,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5519,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6416,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3570,Z7533,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,Z7724,(R u1 Z101 1)⟩,⟨Z1155,Z4961,Z1155,Z1155⟩,⟨(R u40 Z1982 40),(R Z5639 u107 107),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u63 Z2792 63),Z6797,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4286 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1351,(R (R Z5336 u20 20) u84 84),Z1351,Z1351⟩,⟨Z2197,(R (R Z5753 u100 100) u103 103),Z2197,Z2197⟩,⟨(R u63 Z3018 63),Z6999,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z522,(R (R Z4558 u100 100) u103 103),Z522,Z522⟩,⟨(R u93 Z1490 93),(R Z5437 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6068,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3352,Z7281,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4801,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1759 u100 100),Z5538,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2579 49),(R Z6488 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R (R Z7577 u64 64) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7647 u88 88),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R Z4839 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1822,Z5567,Z1822,Z1822⟩,⟨(R Z2651 u20 20),Z6580,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4019 u103 103),(R Z7762 u64 64),(R Z167 u20 20)⟩,⟨Z1209,Z5003,Z1209,Z1209⟩,⟨(R u40 Z2044 40),Z5673,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u40 Z2852 40),(R Z6847 u64 64),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u16 Z367 16),Z4395,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1385,(R (R (R Z5367 u20 20) u84 84) u107 107),Z1385,Z1385⟩,⟨(R u60 Z2252 60),(R Z5796 u107 107),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7089,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4623 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1531 93),(R Z5469 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z6212,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3469,Z7386,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R (R Z7677 u64 64) u88 88),(R u1 Z36 1)⟩,⟨Z1095,(R Z4864 u100 100),Z1095,Z1095⟩,⟨Z1838,(R Z5598 u100 100),Z1838,Z1838⟩,⟨Z2748,(R Z6672 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z233 65),Z4062,Z7792,(R u65 Z233 65)⟩,⟨(R u29 Z1267 29),(R (R Z5030 u103 103) u107 107),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2128 109),(R Z5696 u107 107),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z6876,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4475 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1416,(R (R Z5388 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u45 Z2298 45),(R Z5839 u107 107),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,(R Z7172 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z612 u80 80),(R Z4686 u107 107),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z6364,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3528,Z7515,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,Z7698,(R u65 Z68 65)⟩,⟨Z1140,(R (R (R Z4942 u20 20) u84 84) u100 100),Z1140,Z1140⟩,⟨Z1960,Z5620,Z1960,Z1960⟩,⟨Z2775,Z6726,Z2775,Z2775⟩⟩,⟨⟨(R Z295 u78 78),Z4114,Z7840,(R Z295 u78 78)⟩,⟨Z1327,(R (R Z5318 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2174,(R Z5728 u103 103),Z2174,Z2174⟩,⟨(R Z2994 u124 124),(R Z6975 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z489,(R Z4532 u107 107),Z489,Z489⟩,⟨(R u29 Z1468 29),Z5420,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6008,Z2329,Z2329⟩,⟨(R (R Z3315 u124 124) u127 127),Z7243,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z4786 u20 20) u84 84),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5524 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z6436,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3589,Z7537,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,Z7730,(R u65 Z115 65)⟩,⟨Z1165,(R Z4971 u103 103),Z1165,Z1165⟩,⟨(R u40 Z1987 40),(R Z5653 u100 100),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2810,(R Z6819 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4296 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1356,(R (R Z5343 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2209,(R Z5759 u100 100),Z2209,Z2209⟩,⟨(R (R Z3049 u107 107) u124 124),Z7016,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4564 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1497 93),Z5445,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z6092,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3368,Z7307,Z3368,Z3368⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4805 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,(R Z5544 u100 100),Z1763,Z1763⟩,⟨(R u49 Z2590 49),Z6508,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3641,Z7599,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R Z7654 u88 88),(R u65 Z23 65)⟩,⟨(R Z984 u84 84),Z4845,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1826,(R Z5573 u107 107),Z1826,Z1826⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6596,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z189 u100 100),Z4024,Z7776,(R Z189 u100 100)⟩,⟨Z1216,Z5007,Z1216,Z1216⟩,⟨(R u40 Z2048 40),Z5678,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2867,Z6852,Z2867,Z2867⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4414,(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1394,(R (R (R Z5373 u20 20) u84 84) u100 100),Z1394,Z1394⟩,⟨(R u60 Z2258 60),(R Z5803 u107 107),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7106 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4628 u103 103) u107 107),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1554 29),(R Z5475 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z6232 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z7494,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R (R Z7681 u64 64) u88 88),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z4877 u103 103) u107 107),Z1108,Z1108⟩,⟨(R u45 Z1885 45),Z5603,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2754,(R Z6688 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u14 Z262 14),Z4078,Z7820,(R u14 Z262 14)⟩,⟨(R u93 Z1292 93),Z5037,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2146,(R (R Z5709 u100 100) u103 103),Z2146,Z2146⟩,⟨(R u60 Z2958 60),(R Z6883 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4492 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1426 60),(R (R (R Z5393 u20 20) u84 84) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z5853 u107 107),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7203 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4715,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1628 u64 64),Z5499,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2523 49),Z6384,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3543,Z7520,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z87,Z3868,Z7703,Z87⟩,⟨(R Z1144 u88 88),(R (R (R Z4946 u20 20) u84 84) u107 107),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1971 u104 104),(R Z5627 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2780,Z6755,Z2780,Z2780⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4262 u20 20) u84 84),Z7846,(R Z299 u78 78)⟩,⟨Z1335,(R (R Z5323 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2178,Z5734,Z2178,Z2178⟩,⟨(R Z2998 u124 124),(R Z6980 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z505,Z4539,Z505,Z505⟩,⟨(R u29 Z1474 29),(R Z5425 u107 107),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z6024,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3323,(R Z7256 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (R Z4790 u20 20) u84 84),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z6452 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3595,Z7548,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3976,Z7736,(R u65 Z125 65)⟩,⟨Z1174,Z4979,Z1174,Z1174⟩,⟨(R u40 Z2032 40),(R Z5657 u107 107),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z2835 u127 127),Z6829,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z353,Z4314,Z353,Z353⟩,⟨Z1360,(R (R Z5347 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2214,(R (R Z5766 u100 100) u103 103),Z2214,Z2214⟩,⟨(R u60 Z3055 60),Z7029,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z546,(R Z4574 u100 100),Z546,Z546⟩,⟨(R u29 Z1502 29),Z5449,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6132,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3385,Z7311,Z3385,Z3385⟩⟩,⟨⟨(R Z907 u20 20),(R Z4816 u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1782,(R Z5549 u100 100),Z1782,Z1782⟩,⟨(R u113 Z2604 113),Z6524,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3647,Z7628,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R Z7658 u88 88),(R u65 Z27 65)⟩,⟨Z1042,(R Z4851 u103 103),Z1042,Z1042⟩,⟨(R u40 Z1830 40),(R Z5588 u100 100),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2708 113),Z6640,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4030,Z7780,(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1224 u20 20),(R Z5016 u100 100),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2052 40),(R Z5683 u103 103),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6863,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4442,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1407,(R (R (R Z5377 u20 20) u84 84) u100 100),Z1407,Z1407⟩,⟨Z2264,(R (R Z5817 u103 103) u107 107),Z2264,Z2264⟩,⟨(R (R Z3181 u61 61) u64 64),Z7138,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z595,(R Z4644 u103 103),Z595,Z595⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5481 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2510 113),Z6260,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,(R Z7503 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R (R Z7686 u64 64) u88 88),(R u1 Z44 1)⟩,⟨Z1117,Z4885,Z1117,Z1117⟩,⟨Z1924,(R Z5610 u100 100),Z1924,Z1924⟩,⟨Z2763,Z6704,Z2763,Z2763⟩⟩,⟨⟨Z276,(R Z4084 u100 100),Z7830,Z276⟩,⟨Z1309,(R Z5045 u107 107),Z1309,Z1309⟩,⟨Z2155,(R Z5717 u103 103),Z2155,Z2155⟩,⟨Z2966,(R Z6947 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨Z1442,(R (R Z5399 u20 20) u84 84),Z1442,Z1442⟩,⟨(R u109 Z2316 109),Z5960,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3304,Z7208,Z3304,Z3304⟩⟩,⟨⟨(R u14 Z689 14),(R Z4741 u100 100),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R Z1655 u80 80),Z5514,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),(R Z6400 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3548,Z7525,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,Z7716,(R u1 Z91 1)⟩,⟨Z1148,Z4953,Z1148,Z1148⟩,⟨Z1975,Z5633,Z1975,Z1975⟩,⟨Z2784,Z6768,Z2784,Z2784⟩⟩,⟨⟨(R Z321 u15 15),(R (R (R Z4274 u20 20) u84 84) u100 100),(R Z7851 u64 64),(R Z321 u15 15)⟩,⟨Z1347,(R (R Z5331 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2185,(R Z5741 u107 107),Z2185,Z2185⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6992,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z509,(R Z4554 u100 100),Z509,Z509⟩,⟨(R u93 Z1485 93),(R Z5433 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6052,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3335,Z7263,Z3335,Z3335⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R (R Z4794 u20 20) u84 84),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨Z1735,(R Z5534 u103 103),Z1735,Z1735⟩,⟨Z2575,(R Z6472 u88 88),Z2575,Z2575⟩,⟨Z3615,Z7555,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,Z7748,(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),Z4984,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2036 40),(R Z5663 u100 100),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6834,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z359,(R Z4340 u103 103),Z359,Z359⟩,⟨Z1370,(R (R (R Z5353 u20 20) u84 84) u100 100),Z1370,Z1370⟩,⟨Z2244,(R (R Z5774 u100 100) u107 107),Z2244,Z2244⟩,⟨(R u60 Z3062 60),Z7039,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z565,(R Z4584 u100 100),Z565,Z565⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5457,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6156,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3422,Z7318,Z3422,Z3422⟩⟩,⟨⟨(R Z930 u84 84),Z4827,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),Z5555,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R u113 Z2614 113),Z6544,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3689,(R Z7634 u88 88),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R Z7643 u88 88),(R u1 Z8 1)⟩,⟨Z936,Z4834,Z936,Z936⟩,⟨(R u40 Z1819 40),(R Z5562 u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2628,Z6564,Z2628,Z2628⟩⟩,⟨⟨(R Z164 u20 20),(R Z4012 u100 100),Z7756,(R Z164 u20 20)⟩,⟨Z1203,(R Z4996 u107 107),Z1203,Z1203⟩,⟨(R u40 Z2041 40),(R Z5668 u100 100),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 Z2846 40),Z6843,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u16 Z364 16),Z4380,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1382,(R (R Z5364 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2249,(R Z5791 u103 103),Z2249,Z2249⟩,⟨(R (R u60 Z3073 60) u64 64),Z7085,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z573,Z4607,Z573,Z573⟩,⟨(R u93 Z1527 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6192,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3455,Z7344,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R Z7674 u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R Z4860 u100 100) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1835 40),Z5593,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2738,Z6660,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z226 65),Z4044,(R Z7786 u64 64),(R u65 Z226 65)⟩,⟨(R u29 Z1260 29),Z5025,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),Z5691,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6872,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4470,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1412,(R (R (R Z5384 u20 20) u84 84) u107 107),Z1412,Z1412⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R Z5826 u103 103) u107 107),(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,⟨Z3199,Z7158,Z3199,Z3199⟩⟩,⟨⟨Z606,Z4667,Z606,Z606⟩,⟨(R u93 Z1590 93),(R Z5488 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6352,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R Z7510 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7694,(R u65 Z65 65)⟩,⟨Z1131,(R (R Z4939 u20 20) u84 84),Z1131,Z1131⟩,⟨Z1943,(R Z5617 u103 103),Z1943,Z1943⟩,⟨Z2772,Z6720,Z2772,Z2772⟩⟩,⟨⟨Z289,(R Z4099 u107 107),(R Z7836 u64 64),Z289⟩,⟨Z1321,(R (R Z5315 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2164,(R Z5725 u103 103),Z2164,Z2164⟩,⟨Z2990,Z6956,Z2990,Z2990⟩⟩,⟨⟨(R u14 Z478 14),Z4528,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5408 u20 20) u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2323 109),Z5992,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7239,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4747,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5521,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6424,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3572,Z7534,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,Z7725,(R u1 Z102 1)⟩,⟨Z1158,Z4962,Z1158,Z1158⟩,⟨(R u40 Z1983 40),(R Z5641 u107 107),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2795 63),Z6804,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z329,(R (R (R Z4290 u20 20) u84 84) u107 107),Z329,Z329⟩,⟨Z1353,(R (R Z5340 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2198,(R Z5754 u100 100),Z2198,Z2198⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7002,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z528,(R (R Z4559 u100 100) u103 103),Z528,Z528⟩,⟨(R u93 Z1492 93),Z5438,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),Z6080,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3353,Z7285,Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1760 u100 100),Z5540,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2587 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3635,Z7579,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z7648 u88 88),(R u65 Z20 65)⟩,⟨Z962,Z4840,Z962,Z962⟩,⟨(R u40 Z1823 40),Z5568,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2675 u100 100) u124 124),Z6584,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z172,(R Z4020 u103 103),Z7764,Z172⟩,⟨Z1210,(R Z5004 u103 103),Z1210,Z1210⟩,⟨(R u40 Z2045 40),(R Z5674 u107 107),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2853,Z6849,Z2853,Z2853⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R Z4399 u107 107),(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1388,(R (R Z5368 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u60 Z2254 60),Z5797,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7091,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z579,(R Z4624 u103 103),Z579,Z579⟩,⟨(R u93 Z1533 93),(R Z5471 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),Z6216,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3470,Z7390,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R Z7678 u88 88),(R u1 Z37 1)⟩,⟨Z1096,(R Z4866 u100 100),Z1096,Z1096⟩,⟨Z1871,(R Z5600 u103 103),Z1871,Z1871⟩,⟨Z2749,Z6676,Z2749,Z2749⟩⟩,⟨⟨(R Z244 u77 77),Z4066,Z7794,(R Z244 u77 77)⟩,⟨(R u93 Z1281 93),(R Z5031 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u107 107),Z5698,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2942,(R Z6877 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z415 1),(R Z4483 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u60 Z1417 60),(R (R (R Z5390 u20 20) u84 84) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),(R Z5841 u107 107),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,Z7177,Z3208,Z3208⟩⟩,⟨⟨(R Z613 u80 80),(R Z4687 u107 107),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u16 Z1612 16),(R Z5494 u107 107),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2519 113),Z6368,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,Z7516,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7699,(R u65 Z69 65)⟩,⟨Z1141,(R (R Z4943 u20 20) u84 84),Z1141,Z1141⟩,⟨Z1967,Z5623,Z1967,Z1967⟩,⟨Z2776,Z6729,Z2776,Z2776⟩⟩,⟨⟨Z296,Z4116,(R Z7842 u64 64),Z296⟩,⟨Z1328,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1328,Z1328⟩,⟨Z2175,(R Z5730 u103 103),Z2175,Z2175⟩,⟨(R Z2995 u124 124),(R Z6976 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z499,Z4533,Z499,Z499⟩,⟨(R u29 Z1469 29),(R Z5421 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),Z6012,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3317,Z7248,Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z4787 u20 20) u84 84),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5525,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,(R Z7538 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z7732 u64 64),(R u65 Z116 65)⟩,⟨Z1167,(R Z4973 u107 107),Z1167,Z1167⟩,⟨Z1996,Z5654,Z1996,Z1996⟩,⟨Z2817,(R Z6820 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4298 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1357,(R (R (R Z5344 u20 20) u84 84) u103 103),Z1357,Z1357⟩,⟨Z2210,(R (R (R Z5762 u100 100) u103 103) u107 107),Z2210,Z2210⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7017,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z541,(R (R Z4567 u100 100) u107 107),Z541,Z541⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5446 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6096,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3373,(R Z7308 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z883,Z4809,Z883,Z883⟩,⟨Z1765,(R (R Z5545 u100 100) u107 107),Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6512,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3642,Z7603,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7655 u88 88),(R u65 Z24 65)⟩,⟨(R Z985 u84 84),Z4847,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1827,(R Z5575 u107 107),Z1827,Z1827⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R Z6600 u64 64),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4026 u107 107),Z7777,(R (R Z190 u84 84) u100 100)⟩,⟨Z1217,Z5008,Z1217,Z1217⟩,⟨(R u40 Z2049 40),(R Z5680 u103 103),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2868,Z6853,Z2868,Z2868⟩⟩,⟨⟨(R u40 Z372 40),Z4415,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1395,(R (R (R (R Z5374 u20 20) u84 84) u100 100) u103 103),Z1395,Z1395⟩,⟨(R u60 Z2259 60),(R Z5805 u107 107),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3158,(R Z7116 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z585,(R Z4635 u103 103),Z585,Z585⟩,⟨(R u29 Z1555 29),Z5476,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6240,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,Z7495,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R Z7683 u88 88),(R u1 Z41 1)⟩,⟨Z1111,(R Z4878 u103 103),Z1111,Z1111⟩,⟨(R u109 Z1905 109),Z5606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2756,Z6692,Z2756,Z2756⟩⟩,⟨⟨(R u14 Z264 14),Z4079,Z7821,(R u14 Z264 14)⟩,⟨(R u93 Z1299 93),Z5040,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,(R Z5712 u100 100),Z2150,Z2150⟩,⟨(R u60 Z2959 60),Z6887,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4506,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1429 60),(R (R (R Z5395 u20 20) u84 84) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2313 109),(R Z5855 u107 107),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7204,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4716,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1645,Z5501,Z1645,Z1645⟩,⟨(R u49 Z2524 49),Z6388,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3545,(R Z7521 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R Z7704 u64 64),Z88⟩,⟨(R Z1145 u88 88),(R (R Z4947 u20 20) u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1972 u104 104),(R Z5628 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2781,Z6757,Z2781,Z2781⟩⟩,⟨⟨Z300,(R (R Z4266 u20 20) u84 84),(R Z7847 u64 64),Z300⟩,⟨Z1337,(R (R Z5328 u20 20) u84 84),Z1337,Z1337⟩,⟨Z2182,Z5736,Z2182,Z2182⟩,⟨Z2999,Z6983,Z2999,Z2999⟩⟩,⟨⟨(R Z506 u78 78),Z4546,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6028 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3325,Z7259,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R (R Z4791 u20 20) u84 84) u103 103),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1723,Z5530,Z1723,Z1723⟩,⟨(R u113 Z2557 113),(R Z6456 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3596,Z7550,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3986 u20 20) u84 84),Z7738,(R u65 Z126 65)⟩,⟨Z1187,Z4980,Z1187,Z1187⟩,⟨(R u40 Z2033 40),Z5658,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2836 u103 103),Z6830,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z356,Z4326,Z356,Z356⟩,⟨Z1362,(R (R Z5348 u20 20) u84 84),Z1362,Z1362⟩,⟨Z2215,(R Z5769 u100 100),Z2215,Z2215⟩,⟨(R u60 Z3056 60),(R Z7030 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4575 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5454 u100 100),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6136,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3390,Z7313,Z3390,Z3390⟩⟩,⟨⟨Z908,(R Z4818 u103 103),Z908,Z908⟩,⟨Z1783,(R Z5551 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2605 113),Z6528,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3649,(R Z7629 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R (R Z7659 u64 64) u88 88),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R Z4853 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1831 40),Z5589,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2713 113),Z6644,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z194,Z4034,Z7782,Z194⟩,⟨(R Z1226 u20 20),(R Z5017 u100 100),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2053 40),(R Z5685 u103 103),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6864,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4444,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1408,(R (R (R Z5378 u20 20) u84 84) u100 100),Z1408,Z1408⟩,⟨Z2281,(R Z5819 u103 103),Z2281,Z2281⟩,⟨(R (R Z3182 u61 61) u64 64),Z7139,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4651 u107 107),Z599,Z599⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5482 u103 103) u107 107),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2511 113),Z6272,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R Z7505 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R (R Z7687 u64 64) u88 88),(R u1 Z45 1)⟩,⟨Z1119,Z4887,Z1119,Z1119⟩,⟨(R u40 Z1925 40),(R (R Z5611 u100 100) u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2764,(R Z6708 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z277,Z4088,(R Z7832 u64 64),Z277⟩,⟨Z1310,Z5049,Z1310,Z1310⟩,⟨Z2156,Z5718,Z2156,Z2156⟩,⟨Z2971,Z6949,Z2971,Z2971⟩⟩,⟨⟨(R u14 Z471 14),(R Z4522 u103 103),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1445,(R (R Z5401 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z5976,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3305,Z7209,Z3305,Z3305⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4742,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5515 u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z6404 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3563,Z7526,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,Z7719,(R u1 Z92 1)⟩,⟨Z1149,Z4955,Z1149,Z1149⟩,⟨(R Z1976 u104 104),Z5634,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2785,Z6770,Z2785,Z2785⟩⟩,⟨⟨(R Z322 u15 15),(R (R (R Z4276 u20 20) u84 84) u100 100),(R Z7852 u64 64),(R Z322 u15 15)⟩,⟨Z1348,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1348,Z1348⟩,⟨Z2186,Z5743,Z2186,Z2186⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6994,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4555 u100 100),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1486 93),Z5434,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),(R Z6056 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,Z7275,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4795 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z5535,Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R Z6476 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,(R Z7556 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,Z7749,(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),(R Z4985 u107 107),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2037 40),(R (R Z5664 u100 100) u103 103),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2840,Z6837,Z2840,Z2840⟩⟩,⟨⟨(R u40 Z360 40),Z4354,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1374,(R (R (R Z5357 u20 20) u84 84) u107 107),Z1374,Z1374⟩,⟨(R u60 Z2245 60),(R (R Z5775 u100 100) u107 107),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3066 60),Z7054,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4591 u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1507 29),(R Z5458 u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2467,(R Z6168 u64 64),Z2467,Z2467⟩,⟨Z3427,(R Z7334 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R Z931 u84 84),(R Z4828 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5557,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u113 Z2615 113),Z6548,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3690,(R Z7637 u88 88),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R Z7645 u88 88),(R u1 Z12 1)⟩,⟨(R Z957 u20 20),Z4836,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1820,(R Z5564 u103 103),Z1820,Z1820⟩,⟨(R u60 Z2639 60),(R Z6568 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z165 u20 20),Z4015,Z7757,(R Z165 u20 20)⟩,⟨Z1204,Z4997,Z1204,Z1204⟩,⟨(R u40 Z2042 40),(R Z5670 u100 100),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2847,Z6845,Z2847,Z2847⟩⟩,⟨⟨Z365,(R Z4384 u100 100),Z365,Z365⟩,⟨Z1383,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1383,Z1383⟩,⟨(R u60 Z2250 60),(R Z5792 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7086,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4608,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1528 93),(R Z5466 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6196,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3456,Z7356,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R Z7675 u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R Z4862 u100 100) u107 107),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1836 40),Z5594,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2743,Z6664,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4058 u20 20) u84 84),Z7789,(R u65 Z227 65)⟩,⟨(R u29 Z1261 29),Z5027,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2115 109),(R Z5693 u107 107),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),(R Z6873 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z406,Z4471,Z406,Z406⟩,⟨Z1413,(R (R Z5385 u20 20) u84 84),Z1413,Z1413⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5830 u103 103),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3205,Z7165,Z3205,Z3205⟩⟩,⟨⟨Z607,Z4668,Z607,Z607⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5489,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2516 113),(R Z6356 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z7512,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7695,(R u65 Z66 65)⟩,⟨Z1138,(R (R Z4940 u20 20) u84 84),Z1138,Z1138⟩,⟨Z1956,Z5618,Z1956,Z1956⟩,⟨Z2773,Z6722,Z2773,Z2773⟩⟩,⟨⟨Z292,Z4101,Z7838,Z292⟩,⟨Z1322,(R (R Z5316 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2165,(R (R Z5726 u103 103) u107 107),Z2165,Z2165⟩,⟨Z2991,(R Z6972 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z483,(R Z4530 u107 107),Z483,Z483⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5410 u20 20) u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),Z5996,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7241,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4749,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5522 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z6428,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3574,Z7535,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,Z7727,(R u1 Z103 1)⟩,⟨Z1160,(R Z4969 u100 100),Z1160,Z1160⟩,⟨(R u40 Z1984 40),Z5645,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z2796 63),Z6809,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4294 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1354,(R (R Z5341 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2199,(R Z5756 u100 100),Z2199,Z2199⟩,⟨(R (R Z3047 u124 124) u127 127),Z7004,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z532,(R (R Z4560 u100 100) u103 103),Z532,Z532⟩,⟨(R u93 Z1493 93),Z5441,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6084,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3357,Z7288,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4803 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1761 u100 100),(R Z5542 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2588 49),Z6496,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3637,Z7585,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7650 u88 88),(R u65 Z21 65)⟩,⟨Z979,(R Z4841 u103 103),Z979,Z979⟩,⟨(R u40 Z1824 40),Z5570,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6588,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z178,Z4022,Z7766,Z178⟩,⟨Z1211,Z5005,Z1211,Z1211⟩,⟨(R u40 Z2046 40),Z5675,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u40 Z2856 40),Z6850,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u40 Z369 40),Z4402,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1389,(R (R Z5369 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2255,Z5800,Z2255,Z2255⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7092,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4626 u103 103) u107 107),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1535 93),(R Z5473 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2498 49),Z6224,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3471,(R Z7489 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R Z7679 u88 88),(R u1 Z38 1)⟩,⟨Z1106,Z4874,Z1106,Z1106⟩,⟨(R u45 Z1873 45),Z5601,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2750,Z6680,Z2750,Z2750⟩⟩,⟨⟨Z247,Z4070,(R Z7796 u64 64),Z247⟩,⟨(R u93 Z1286 93),(R Z5032 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5700,Z2136,Z2136⟩,⟨Z2946,Z6879,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),(R Z4490 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1420 60),(R (R (R (R Z5391 u20 20) u84 84) u103 103) u107 107),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2302 45),Z5845,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3209,Z7182,Z3209,Z3209⟩⟩,⟨⟨(R Z614 u80 80),(R Z4688 u107 107),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u16 Z1620 16),(R Z5495 u107 107),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2521 113),Z6376,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3536,Z7517,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,Z7700,(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z4944 u20 20) u84 84) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,(R Z5625 u103 103),Z1968,Z1968⟩,⟨Z2777,Z6753,Z2777,Z2777⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4254 u20 20) u84 84),Z7844,(R Z297 u78 78)⟩,⟨Z1330,(R (R (R Z5321 u20 20) u84 84) u107 107),Z1330,Z1330⟩,⟨Z2176,(R Z5732 u107 107),Z2176,Z2176⟩,⟨(R Z2996 u124 124),(R Z6977 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z500,Z4534,Z500,Z500⟩,⟨(R u29 Z1470 29),(R Z5423 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6016,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3319,Z7251,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (R Z4788 u20 20) u84 84),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5526 u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z6444,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3593,Z7546,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,Z7734,(R u65 Z117 65)⟩,⟨Z1170,Z4974,Z1170,Z1170⟩,⟨Z2003,(R Z5655 u103 103),Z2003,Z2003⟩,⟨Z2820,(R Z6823 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4300 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1358,(R (R Z5345 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2212,(R (R Z5763 u100 100) u103 103),Z2212,Z2212⟩,⟨(R (R Z3051 u107 107) u127 127),Z7023,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4568 u100 100) u107 107),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1500,Z5447,Z1500,Z1500⟩,⟨(R u45 Z2393 45),(R Z6100 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3375,Z7309,Z3375,Z3375⟩⟩,⟨⟨(R Z905 u20 20),Z4814,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1770,(R Z5546 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z6516,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3644,Z7618,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7656 u88 88),(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R Z4849 u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,Z5579,Z1828,Z1828⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6632,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4027 u107 107),Z7778,(R (R Z191 u84 84) u100 100)⟩,⟨Z1221,(R Z5012 u100 100),Z1221,Z1221⟩,⟨(R u40 Z2050 40),(R (R Z5681 u103 103) u107 107),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2871,Z6854,Z2871,Z2871⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4426,(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1396,(R (R (R Z5375 u20 20) u84 84) u100 100),Z1396,Z1396⟩,⟨(R u60 Z2261 60),Z5807,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7117 u64 64) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z593,(R Z4636 u103 103),Z593,Z593⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5477,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2508 113),Z6244,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,(R Z7501 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R (R Z7684 u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z1114,(R Z4879 u103 103),Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R Z5608 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z6696,Z2757,Z2757⟩⟩,⟨⟨(R u14 Z267 14),Z4080,Z7825,(R u14 Z267 14)⟩,⟨Z1304,(R Z5042 u107 107),Z1304,Z1304⟩,⟨Z2151,(R Z5713 u100 100),Z2151,Z2151⟩,⟨(R u60 Z2962 60),(R Z6889 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4515 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1432 60),(R (R (R Z5397 u20 20) u84 84) u107 107),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2314 109),Z5864,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7205,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R (R Z4735 u20 20) u84 84),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5511 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6392,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3546,Z7522,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,Z7712,(R u1 Z89 1)⟩,⟨Z1146,(R (R Z4948 u20 20) u84 84),Z1146,Z1146⟩,⟨(R Z1973 u104 104),(R Z5630 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2782,Z6758,Z2782,Z2782⟩⟩,⟨⟨Z310,(R (R Z4270 u20 20) u84 84),(R Z7848 u64 64),Z310⟩,⟨Z1342,(R (R Z5329 u20 20) u84 84),Z1342,Z1342⟩,⟨Z2183,(R Z5738 u107 107),Z2183,Z2183⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6986,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z507 u78 78),Z4547,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5427,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2337 45),Z6036,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,Z7260,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4792 u20 20) u84 84),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1727,(R Z5532 u100 100),Z1727,Z1727⟩,⟨(R u113 Z2558 113),(R Z6460 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3613,Z7552,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3988 u20 20) u84 84),Z7739,(R u65 Z127 65)⟩,⟨Z1192,(R Z4981 u100 100),Z1192,Z1192⟩,⟨(R u40 Z2034 40),Z5659,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6832,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4334,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1368,(R (R Z5350 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2242,(R Z5770 u100 100),Z2242,Z2242⟩,⟨(R u60 Z3060 60),(R Z7035 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4576 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1504 29),Z5455,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z6148,Z2435,Z2435⟩,⟨Z3413,Z7314,Z3413,Z3413⟩⟩,⟨⟨Z926,Z4822,Z926,Z926⟩,⟨Z1788,(R Z5553 u107 107),Z1788,Z1788⟩,⟨(R u113 Z2612 113),(R Z6532 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3651,Z7630,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7668 u88 88),(R u65 Z29 65)⟩,⟨(R u29 Z1056 29),Z4854,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1832,(R Z5590 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2714 113),Z6648,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4035,Z7783,(R u1 Z195 1)⟩,⟨(R Z1227 u20 20),(R Z5021 u103 103),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2054 40),(R Z5687 u107 107),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6867,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4450,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1409,(R (R (R Z5380 u20 20) u84 84) u100 100),Z1409,Z1409⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),(R Z5821 u103 103),(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨(R Z3183 u61 61),Z7142,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z600,(R Z4652 u107 107),Z600,Z600⟩,⟨(R u93 Z1580 93),(R Z5483 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z6276,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,(R Z7506 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,Z7688,(R u65 Z62 65)⟩,⟨Z1120,Z4899,Z1120,Z1120⟩,⟨(R u40 Z1936 40),(R Z5612 u100 100),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2769,(R Z6712 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z283,(R Z4091 u103 103),Z7833,Z283⟩,⟨Z1315,Z5052,Z1315,Z1315⟩,⟨Z2157,(R Z5719 u107 107),Z2157,Z2157⟩,⟨Z2978,Z6950,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z472 14),(R Z4523 u103 103),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1451,(R (R (R Z5403 u20 20) u84 84) u107 107),Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z5980,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3306,(R Z7214 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u79 Z767 79),(R Z4743 u103 103),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5516,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6408,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3564,Z7528,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,Z7720,(R u1 Z99 1)⟩,⟨Z1153,Z4957,Z1153,Z1153⟩,⟨(R u40 Z1978 40),Z5636,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2786,Z6774,Z2786,Z2786⟩⟩,⟨⟨Z323,(R (R Z4278 u20 20) u84 84),Z323,Z323⟩,⟨Z1349,(R (R (R Z5334 u20 20) u84 84) u107 107),Z1349,Z1349⟩,⟨Z2187,Z5745,Z2187,Z2187⟩,⟨(R u60 Z3009 60),Z6995,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4556 u100 100),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1488 93),(R Z5435 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6060,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,Z7278,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4797 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R Z5536 u107 107),Z1737,Z1737⟩,⟨(R u49 Z2577 49),(R Z6480 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,Z7559,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z159,Z4004,Z7751,Z159⟩,⟨(R Z1197 u88 88),Z4986,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2038 40),(R Z5665 u100 100),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2841,Z6839,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z361 16),Z4356,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1375,(R (R Z5358 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2246,(R Z5781 u100 100),Z2246,Z2246⟩,⟨(R u60 Z3067 60),Z7082,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z567,(R Z4592 u103 103),Z567,Z567⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5459,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2473,Z6180,Z2473,Z2473⟩,⟨Z3451,(R Z7336 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z932 u84 84),(R Z4830 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5559 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2616 113),Z6552,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3691,(R Z7639 u88 88),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R Z7646 u88 88),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),Z4838,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,(R Z5566 u107 107),Z1821,Z1821⟩,⟨(R u60 Z2645 60),Z6576,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4018 u103 103),Z7761,(R Z166 u20 20)⟩,⟨Z1205,Z4998,Z1205,Z1205⟩,⟨(R u40 Z2043 40),(R Z5672 u103 103),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u40 Z2850 40),Z6846,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4391 u103 103),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1384,(R (R Z5366 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2251,(R Z5794 u103 103),Z2251,Z2251⟩,⟨(R (R u60 Z3075 60) u64 64),Z7088,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4616,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1530 93),(R Z5468 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6200,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3458,Z7383,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3793,(R Z7676 u88 88),Z35⟩,⟨Z1091,(R Z4863 u100 100),Z1091,Z1091⟩,⟨(R u40 Z1837 40),Z5596,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2747,Z6668,Z2747,Z2747⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4060 u20 20) u84 84),(R Z7790 u64 64),(R u65 Z232 65)⟩,⟨(R u29 Z1266 29),(R Z5029 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2116 109),(R Z5694 u107 107),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),Z6875,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4472,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,(R (R Z5386 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R Z5838 u107 107),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,(R Z7169 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z611,(R Z4679 u107 107),Z611,Z611⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5490,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2517 113),Z6360,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3527,Z7513,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R Z7696 u64 64),(R u65 Z67 65)⟩,⟨Z1139,(R (R Z4941 u20 20) u84 84),Z1139,Z1139⟩,⟨Z1957,(R Z5619 u107 107),Z1957,Z1957⟩,⟨Z2774,Z6725,Z2774,Z2774⟩⟩,⟨⟨(R Z294 u78 78),Z4102,(R Z7839 u64 64),(R Z294 u78 78)⟩,⟨Z1323,(R (R (R Z5317 u20 20) u84 84) u100 100),Z1323,Z1323⟩,⟨Z2166,(R Z5727 u103 103),Z2166,Z2166⟩,⟨(R Z2993 u124 124),(R Z6973 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z488,(R Z4531 u107 107),Z488,Z488⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5413 u20 20) u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6004,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3314 u127 127),Z7242,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z4784 u20 20) u84 84),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5523,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z6432,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,Z7536,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,Z7728,(R u1 Z104 1)⟩,⟨Z1161,Z4970,Z1161,Z1161⟩,⟨(R u40 Z1986 40),Z5648,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u63 Z2807 63),Z6812,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z332,(R (R Z4295 u20 20) u84 84),Z332,Z332⟩,⟨Z1355,(R (R (R Z5342 u20 20) u84 84) u100 100),Z1355,Z1355⟩,⟨Z2204,(R Z5757 u100 100),Z2204,Z2204⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7007,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R Z533 u15 15),(R Z4563 u100 100),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1495 93),Z5443,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6088,Z2382,Z2382⟩,⟨Z3359,(R Z7292 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1762 u100 100),(R (R Z5543 u100 100) u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2589 49),Z6500,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3639,Z7595,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R Z7653 u88 88),(R u65 Z22 65)⟩,⟨(R Z983 u84 84),Z4844,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u40 Z1825 40),(R Z5572 u107 107),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6592,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R Z188 u84 84),Z4023,(R Z7768 u64 64),(R Z188 u84 84)⟩,⟨Z1215,(R Z5006 u107 107),Z1215,Z1215⟩,⟨(R u40 Z2047 40),Z5676,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u40 Z2859 40),Z6851,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u16 Z370 16),Z4406,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1391,(R (R Z5371 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u60 Z2256 60),(R Z5802 u107 107),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7093,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4627 u103 103) u107 107),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6228,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3472,Z7492,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R Z7680 u88 88),(R u1 Z39 1)⟩,⟨Z1107,(R Z4876 u103 103),Z1107,Z1107⟩,⟨(R u45 Z1880 45),(R Z5602 u107 107),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2752,Z6684,Z2752,Z2752⟩⟩,⟨⟨(R u14 Z261 14),Z4074,Z7818,(R u14 Z261 14)⟩,⟨(R u93 Z1287 93),(R Z5034 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,(R Z5708 u100 100),Z2145,Z2145⟩,⟨Z2956,Z6881,Z2956,Z2956⟩⟩,⟨⟨(R u65 Z440 65),(R Z4491 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1423 60),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2306 45),Z5848,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7183,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4714,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u16 Z1623 16),(R Z5497 u107 107),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2522,Z6380,Z2522,Z2522⟩,⟨Z3540,Z7518,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,Z7702,(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),(R (R Z4945 u20 20) u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,(R (R Z5626 u103 103) u107 107),Z1969,Z1969⟩,⟨Z2778,Z6754,Z2778,Z2778⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4258 u20 20) u84 84),(R Z7845 u64 64),(R Z298 u78 78)⟩,⟨Z1333,(R (R Z5322 u20 20) u84 84),Z1333,Z1333⟩,⟨Z2177,Z5733,Z2177,Z2177⟩,⟨Z2997,(R Z6979 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z501,Z4538,Z501,Z501⟩,⟨(R u29 Z1473 29),Z5424,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z6020,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3320,Z7254,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R (R Z4789 u20 20) u84 84) u100 100),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5527,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6448 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3594,Z7547,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,Z7735,(R u65 Z118 65)⟩,⟨Z1172,Z4975,Z1172,Z1172⟩,⟨(R u40 Z2031 40),Z5656,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6827 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4306 u20 20) u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1359,(R (R (R Z5346 u20 20) u84 84) u107 107),Z1359,Z1359⟩,⟨Z2213,(R (R Z5764 u100 100) u103 103),Z2213,Z2213⟩,⟨(R u60 Z3054 60),Z7025,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4572 u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1501 29),(R Z5448 u107 107),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6116,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3382,Z7310,Z3382,Z3382⟩⟩,⟨⟨(R Z906 u20 20),Z4815,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1774,(R Z5547 u100 100),Z1774,Z1774⟩,⟨(R u113 Z2603 113),Z6520,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3645,Z7625,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7657 u88 88),(R u65 Z26 65)⟩,⟨Z988,Z4850,Z988,Z988⟩,⟨(R u40 Z1829 40),Z5587,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2682 49),Z6636,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4028 u107 107),Z7779,(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1223 u20 20),(R (R Z5013 u100 100) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u40 Z2051 40),(R Z5682 u103 103),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2877,(R Z6855 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z380,(R Z4432 u100 100),Z380,Z380⟩,⟨Z1406,(R (R (R (R Z5376 u20 20) u84 84) u100 100) u107 107),Z1406,Z1406⟩,⟨(R u60 Z2262 60),Z5809,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7135,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z594,(R Z4642 u103 103),Z594,Z594⟩,⟨(R u29 Z1564 29),Z5479,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R Z6248 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R Z7502 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R Z7685 u88 88),(R u1 Z43 1)⟩,⟨Z1116,(R Z4881 u103 103),Z1116,Z1116⟩,⟨(R Z1920 u103 103),(R (R Z5609 u100 100) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2762,(R Z6700 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z270,(R Z4083 u100 100),Z7828,Z270⟩,⟨Z1307,(R Z5043 u107 107),Z1307,Z1307⟩,⟨Z2154,(R Z5715 u100 100),Z2154,Z2154⟩,⟨Z2965,Z6918,Z2965,Z2965⟩⟩,⟨⟨(R Z455 u77 77),(R Z4516 u100 100),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1440,(R (R Z5398 u20 20) u84 84),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z5956,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7206,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u14 Z688 14),Z4740,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1654 u88 88),(R Z5513 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2526 49),Z6396,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3547,Z7524,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,Z7715,(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),(R (R Z4950 u20 20) u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5632 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2783,Z6759,Z2783,Z2783⟩⟩,⟨⟨Z316,(R (R Z4272 u20 20) u84 84),Z7849,Z316⟩,⟨Z1344,(R (R (R Z5330 u20 20) u84 84) u100 100),Z1344,Z1344⟩,⟨Z2184,(R Z5739 u107 107),Z2184,Z2184⟩,⟨(R u60 Z3003 60),Z6990,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4548,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1484 93),Z5432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6048,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3333,Z7262,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z797 16),(R (R (R Z4793 u20 20) u84 84) u107 107),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1733,Z5533,Z1733,Z1733⟩,⟨Z2574,(R Z6468 u88 88),Z2574,Z2574⟩,⟨Z3614,Z7553,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R Z7740 u64 64),(R u65 Z128 65)⟩,⟨Z1193,(R Z4983 u103 103),Z1193,Z1193⟩,⟨(R u40 Z2035 40),Z5661,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6833,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z358 16),Z4336,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1369,(R (R Z5352 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2243,(R Z5772 u100 100),Z2243,Z2243⟩,⟨(R u60 Z3061 60),(R Z7036 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z562 u107 107),(R Z4583 u100 100),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u29 Z1505 29),(R Z5456 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u40 (R u16 Z2444 16) 40),Z6152,(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩,⟨Z3417,Z7317,Z3417,Z3417⟩⟩,⟨⟨Z927,Z4826,Z927,Z927⟩,⟨Z1789,Z5554,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3684,(R Z7633 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7671 u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),Z4855,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z5591,Z1833,Z1833⟩,⟨Z2731,(R Z6652 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z218 u13 13),Z4042,Z7784,(R Z218 u13 13)⟩,⟨Z1254,Z5022,Z1254,Z1254⟩,⟨(R u40 Z2055 40),Z5688,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6869,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4462,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1410,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1410,Z1410⟩,⟨(R (R Z2291 u107 107) u124 124),(R (R Z5823 u103 103) u107 107),(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3195,Z7143,Z3195,Z3195⟩⟩,⟨⟨Z601,Z4659,Z601,Z601⟩,⟨(R u93 Z1581 93),(R Z5484 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z6280,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,(R Z7508 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7690,(R u65 Z63 65)⟩,⟨Z1127,(R (R Z4937 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u40 Z1937 40),(R Z5613 u100 100),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2770,Z6714,Z2770,Z2770⟩⟩,⟨⟨Z285,(R Z4092 u103 103),Z7834,Z285⟩,⟨Z1316,(R (R Z5313 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2158,Z5720,Z2158,Z2158⟩,⟨Z2979,Z6952,Z2979,Z2979⟩⟩,⟨⟨Z475,(R Z4524 u103 103),Z475,Z475⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5404 u20 20) u84 84) u107 107),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),(R Z5984 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3310,(R Z7232 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4744,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5517,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6412,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3566,Z7532,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,Z7721,(R u1 Z100 1)⟩,⟨Z1154,(R Z4958 u103 103),Z1154,Z1154⟩,⟨(R u40 Z1981 40),(R Z5638 u107 107),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2787,(R Z6794 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z325 u15 15),(R (R (R Z4282 u20 20) u84 84) u103 103),(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1350,(R (R Z5335 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2188,Z5748,Z2188,Z2188⟩,⟨(R u63 Z3016 63),Z6996,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z512,(R (R Z4557 u100 100) u103 103),Z512,Z512⟩,⟨(R u93 Z1489 93),Z5436,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6064,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,Z7279,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4799,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z5537,Z1756,Z1756⟩,⟨(R u49 Z2578 49),(R Z6484 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,(R Z7565 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4006,Z7754,(R Z162 u20 20)⟩,⟨(R Z1198 u88 88),Z4989,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2039 40),(R (R Z5666 u100 100) u107 107),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2843 40),Z6841,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4364,(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1377,(R (R Z5359 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2247,(R Z5789 u103 103),Z2247,Z2247⟩,⟨(R u60 Z3068 60),(R Z7083 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4596,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1509 29),Z5460,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6184,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3452,(R Z7340 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z933 u84 84),Z4831,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5560 u103 103) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u113 Z2617 113),Z6556,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3696,(R Z7640 u88 88),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30185 ok30185)
