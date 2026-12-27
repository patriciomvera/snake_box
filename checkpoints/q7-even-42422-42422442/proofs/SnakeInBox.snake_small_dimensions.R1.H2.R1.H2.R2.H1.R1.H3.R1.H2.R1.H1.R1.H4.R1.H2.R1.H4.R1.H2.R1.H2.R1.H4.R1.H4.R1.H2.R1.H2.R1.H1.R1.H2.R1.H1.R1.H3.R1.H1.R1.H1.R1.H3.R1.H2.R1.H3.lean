import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 7969885243834116915238) (lf 57349)) (node (lf 1368227) (lf 639048) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 85222083526676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 1153051256106614792) (lf 16577847527) (lf 16577847527))) (node (node (lf 1677860873) (lf 107214061289518) (lf 8707836089169320017990) (lf 1677860873)) (node (lf 1062952877763674276) (lf 783720898397323308) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449731087) (lf 1130504672546062372) (lf 7449731087) (lf 7449731087)) (node (lf 68727329169461) (lf 9002902898769591320590) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973577) (lf 8265006115321614434320) (lf 1140973577) (lf 1140973577)) (node (lf 31339772698647) (lf 864791189785149494) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 1107993270875504708) (lf 6510288983) (lf 6510288983)) (node (lf 17248821441) (lf 9076626829067826954262) (lf 17248821441) (lf 17248821441))) (node (node (lf 819738705199775878) (lf 83568655663128) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564851) (lf 1130512367248523272) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 8707529810309797806088) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1108004263508508704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 13087473688) (lf 1153055656166457382) (lf 1335435)) (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 140754333892628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792478797) (lf 7305649320498383061004) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624254603) (lf 7084234350616960499728) (lf 9076843038133824847960) (lf 13624254603)) (node (lf 1071961176664260774) (lf 954857684640268332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513262256589701136) (lf 140754334023716) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 974903) (lf 1062930883167911956) (lf 974903) (lf 974903))) (node (node (lf 79724123619464) (lf 100065759117336) (lf 79724123619464) (lf 79724123619464)) (node (lf 100617327796375) (lf 105558351347776) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034163352) (lf 1044953871208480856) (lf 15034163352) (lf 15034163352)) (node (lf 3326217) (lf 9076843001849941131286) (lf 3326217) (lf 3326217))) (node (node (lf 31338296188937) (lf 123155906297886) (lf 31338296188937) (lf 31338296188937)) (node (lf 8389107765) (lf 1130484879725854732) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 140746615422984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244369) (lf 9002758795676143108132) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 1335368) (lf 1153030368606601272) (lf 10000343173)) (node (lf 7046897703) (lf 8264925058224903012382) (lf 7046897703) (lf 7046897703)) (node (lf 5973286981) (lf 1062934734277804054) (lf 5973286981) (lf 5973286981)) (node (lf 139104127590605) (lf 9076842996352382992396) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835717) (lf 123154966773776) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 95662746697774) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 1107976778201088038) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852466233) (lf 9076689878363098628116) (lf 7852466233) (lf 7852466233))) (node (node (lf 83418980840614172431630340) (lf 711652309779857432) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655833) (lf 5772001352) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 1071986464089030764) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 828753594659684384) (lf 3359007) (lf 3359007))) (node (node (lf 253979) (lf 11677532206) (lf 253979) (lf 253979)) (node (lf 516151) (lf 1130533258238197772) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 7231952413996934955016) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 9002893903664964468772) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764852231) (lf 16913031292) (lf 9002902928456405270596) (lf 4764852231)) (node (lf 15772000427) (lf 864777995108745246) (lf 15772000427) (lf 15772000427)) (node (lf 5167947789) (lf 118757658394656) (lf 5167947789) (lf 5167947789)) (node (lf 17181819116) (lf 7231862345302922264590) (lf 17181819116) (lf 17181819116))) (node (node (lf 87420906365067) (lf 783705504831881232) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025331) (lf 8265006135112823734324) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 1130537659237564472) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304224719085) (lf 6125057705276382412822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 47832447000599) (lf 6715425574329711493144) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 1130480481410842632) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980386013) (lf 5239505895649074839560) (lf 16980386013) (lf 16980386013)) (node (lf 3277107) (lf 1044942872669356064) (lf 3277107) (lf 3277107))) (node (node (lf 53328528793625) (lf 105565330604086) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197728441) (lf 882790748645785614) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 8707754990291166740488) (lf 16443547813) (lf 16443547813)) (node (lf 3309935) (lf 9076843009546522525732) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 1153030367398641702) (lf 155659)) (node (lf 3557138469) (lf 16912449608) (lf 3557138469) (lf 3557138469)) (node (lf 125908377247941) (lf 1130494775867523092) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 6051171644292049518604) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432583) (lf 105564055650368) (lf 1153040265150922822) (lf 84122371432583)) (node (lf 1433647) (lf 810742496698466348) (lf 1433647) (lf 1433647)) (node (lf 6510207053) (lf 1130512369127571492) (lf 6510207053) (lf 6510207053)) (node (lf 139104664461525) (lf 9076770939857856561166) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 139279) (lf 1008885487811231760) (lf 139279) (lf 139279)) (node (lf 65424633159703) (lf 100061330079798) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 1130522267014070342) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 8707745990788493377558) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768341) (lf 9298113859841822457880) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466539) (lf 1062934733338279944) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517664) (lf 8707538817509052563464) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260741) (lf 1108013059601661984) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7158066364012550996100) (lf 10603749406) (lf 8560172056890246201400) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 6420241643651337650206) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126457193447558) (lf 1130493676490096662) (lf 126457193447558) (lf 126457193447558)) (node (lf 13429720636300764741676) (lf 7231871351402665394188) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1155085) (lf 9297843639466133225488) (lf 1153056759033544792) (lf 1155085)) (node (lf 8781505959233624260750) (lf 94563771990060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 1130511269750145062) (lf 16309199059) (lf 16309199059)) (node (lf 135805928259766) (lf 7231862348601457147924) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 9731932296) (lf 10201186328) (lf 9731932296) (lf 9731932296)) (node (lf 9076653869361651925142) (lf 918839882871832640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 1130537661385048152) (lf 778323) (lf 778323)) (node (lf 3260685) (lf 1153056754604359702) (lf 3260685) (lf 3260685))) (node (node (lf 119307280507017) (lf 100067101294636) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980123837) (lf 738675560435449868) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 7305649318299359805448) (lf 1876163) (lf 1876163)) (node (lf 3424597) (lf 7305739405685070168100) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 1335374) (lf 8707908139066776682552) (lf 11074117765)) (node (lf 860197) (lf 810734799580200990) (lf 860197) (lf 860197)) (node (lf 57729259970569) (lf 1107970730551590934) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 8559955861018387841038) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401546) (lf 6715326490739862650896) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308936883) (lf 954858784151945262) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237781) (lf 882806692436803640) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693418338862694456) (lf 9076843000750429503508) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 99516071190661) (lf 6641602569237720039448) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 1135023662652096584) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 1108015258624950299) (lf 2056395) (lf 2056395)) (node (lf 3211553) (lf 1071947978161569824) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 11677646894) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 1130537656284774412) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 9076626821371245559816) (lf 7315693605) (lf 7315693605)) (node (lf 3195235) (lf 8781541981979301953572) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9597689991) (lf 89620801503262) (lf 8781623064364780814404) (lf 9597689991)) (node (lf 3020251149) (lf 9298023791147809767454) (lf 3020251149) (lf 3020251149)) (node (lf 130305886871693) (lf 129752774836256) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 8707601871202370748430) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938927759) (lf 810727102998806544) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 98961818452020) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641372183) (lf 891820488761327684) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513900345131196) (lf 7969732112650693017622) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84023517438318590189256710) (lf 7084369463003828371480) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105565532897432) (lf 698140414741495816) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826911) (lf 7305541231908302716936) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 1107993268392067104) (lf 3359031) (lf 3359031))) (node (node (lf 35736342700049) (lf 116560447045686) (lf 35736342700049) (lf 35736342700049)) (node (lf 140750441922748) (lf 972862741193359374) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 1153030365385375752) (lf 7047274567) (lf 7047274567)) (node (lf 3375481) (lf 7231952430489609371686) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 13087408144) (lf 9076770953051996094502) (lf 1204357)) (node (lf 810742502000967812) (lf 123158993305676) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1026932878448541828) (lf 891797948303196180) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 860233) (lf 7231799293808627335180) (lf 860233) (lf 860233))) (node (node (lf 79174032212100) (lf 10939383880) (lf 9076843028238220197958) (lf 79174032212100)) (node (lf 61026049810471) (lf 7527091331768779194412) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510206993) (lf 1062939682415673380) (lf 6510206993) (lf 6510206993)) (node (lf 1135041812513980628) (lf 6789077440436839301140) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2214731789) (lf 1008885487811280912) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407757334) (lf 918834385313693750) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 1130533262130511942) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 8707754997987748134934) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 98966650126366) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056363) (lf 1130537656016338952) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942040) (lf 828737101985218568) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211591) (lf 140753461166112) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 11678277678) (lf 9076680890955053170744) (lf 4630585349)) (node (lf 319525) (lf 774706003098042398) (lf 319525) (lf 319525)) (node (lf 57729259987013) (lf 1130504671606538262) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127639757) (lf 8707691942095406694412) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000834017446539126980612) (lf 98965710602256) (lf 9076870070726705397868) (lf 81000834017446539126980612)) (node (lf 532527) (lf 819750794927980590) (lf 532527) (lf 532527)) (node (lf 1744981) (lf 1130522264866586662) (lf 1744981) (lf 1744981)) (node (lf 7986913385) (lf 8560117993903508357140) (lf 7986913385) (lf 7986913385))) (node (node (lf 12013723795) (lf 138548666662936) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1008911876090347584) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1130533264412213352) (lf 1827037) (lf 1827037)) (node (lf 3260687) (lf 891802890870751264) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007061) (lf 11543363628) (lf 119309428007061) (lf 119309428007061)) (node (lf 1135012671898681516) (lf 828747552983023628) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892547) (lf 1153011673687425032) (lf 1892547) (lf 1892547)) (node (lf 3277145) (lf 8781478931584518651940) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 9076861034940148318264) (lf 13221798021)) (node (lf 466953) (lf 819741998432305182) (lf 466953) (lf 466953)) (node (lf 1663051) (lf 91269867290656) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 891790796242812942) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603766799) (lf 8264852992934283558928) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 1008901980485763118) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1130522266074546232) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 828744798566613014) (lf 2056435) (lf 2056435))) (node (node (lf 810731505810817156) (lf 9297933715856727310360) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 954875276960628812) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 1099009161364930670) (lf 6510321749) (lf 6510321749)) (node (lf 3326245) (lf 891813885987192864) (lf 3326245) (lf 3326245))) (node (node (lf 86441664369572064459407374) (lf 105565196386356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 1130485979371716622) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 8560172030501967134728) (lf 15906709733) (lf 15906709733)) (node (lf 3195245) (lf 8560262117887677497380) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10134610055) (lf 918828892922937388) (lf 9003056050843736145988) (lf 10134610055)) (node (lf 4094009357) (lf 1008893184392626206) (lf 4094009357) (lf 4094009357)) (node (lf 990904631520952460) (lf 138005084799008) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880243) (lf 7969741115451901263886) (lf 16577880243) (lf 16577880243))) (node (node (lf 711647915559436422) (lf 819734301850910736) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 918833285802065972) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511405016791359471638) (lf 1044942876092203076) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014640652382) (lf 9076536757075279380502) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 87421443301511) (lf 9297978751853001097240) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 1130493675550572552) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 7305550239107557474312) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 1062958370958917664) (lf 3359035) (lf 3359035))) (node (node (lf 10625612834976808763408) (lf 12885491776) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 581699) (lf 1062934733740933134) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1153040260990173192) (lf 7449927719) (lf 7449927719)) (node (lf 3539321) (lf 8781478932684030279718) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204359) (lf 918841536031588368) (lf 9076843010646034153510) (lf 1204359)) (node (lf 8412526040113556504708) (lf 15033172046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47833655336967) (lf 1130533258775068692) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906726091) (lf 1107962482066194444) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 116561319460942) (lf 9076897071433748742214) (lf 1138699)) (node (lf 131403384971431) (lf 864785692227010604) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510157841) (lf 1130537657895387172) (lf 6510157841) (lf 6510157841)) (node (lf 1135041811574325428) (lf 882786895388737556) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 139273) (lf 86871619387416) (lf 139273) (lf 139273)) (node (lf 135802505339063) (lf 100061330128950) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622493337) (lf 1130537660177088582) (lf 123709622493337) (lf 123709622493337)) (node (lf 3547567) (lf 8560262110191096102934) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 112160789856286) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575925) (lf 140754333794312) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1044909887320227848) (lf 843877) (lf 843877)) (node (lf 3342663) (lf 7231871364596804927524) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 8707755016679445807160) (lf 2483200005)) (node (lf 466983) (lf 7527055295275178770462) (lf 466983) (lf 466983)) (node (lf 4899528713) (lf 1130512368188047382) (lf 4899528713) (lf 4899528713)) (node (lf 15906676909) (lf 8707754992490189996044) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835723) (lf 112159850332176) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362444817) (lf 7822284274044454305838) (lf 4362444817) (lf 4362444817)) (node (lf 64327135043605) (lf 1130533259983028262) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 8707745989688981749780) (lf 7986815033) (lf 7986815033))) (node (node (lf 46732801122323) (lf 7084261376612771282968) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825655861) (lf 9298167925027583557696) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 1130537662458789992) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 1071946878649925664) (lf 3277077) (lf 3277077))) (node (node (lf 972878684850667668) (lf 138550008840236) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592287) (lf 891797947766325260) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 7969741112153366380552) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 1153056756886061112) (lf 2617319431)) (node (lf 1400875) (lf 8264961087021922041886) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 107762541953056) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17248936173) (lf 1098956382188863502) (lf 17248936173) (lf 17248936173))) (node (node (lf 81604190059559036492267526) (lf 774698305577123856) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 7822239241346715402292) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 1130533261190987832) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436585663037500) (lf 1062931982679539734) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1237015) (lf 783709903281045528) (lf 1237015) (lf 1237015)) (node (lf 466969) (lf 138546787303502) (lf 466969) (lf 466969)) (node (lf 8389369941) (lf 140754334629998) (lf 8389369941) (lf 8389369941)) (node (lf 3326247) (lf 1107986671322202144) (lf 3326247) (lf 3326247))) (node (node (lf 999903581552459918) (lf 116560312827956) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575905) (lf 747682759824424974) (lf 4362575905) (lf 4362575905)) (node (lf 16443613413) (lf 9076680864566774104072) (lf 16443613413) (lf 16443613413)) (node (lf 3162479) (lf 9076770951952484466724) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13355901063) (lf 864786796906020910) (lf 9076897070334237114436) (lf 13355901063)) (node (lf 103915460010125) (lf 954849988193189918) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097415308) (lf 17181925408) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389566565) (lf 8707745986390446866446) (lf 8389566565) (lf 8389566565))) (node (node (lf 783713206178758790) (lf 7527136352371890192400) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 9298167918430513791028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 1071964473856475204) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720439936224313406) (lf 9076545764274534137878) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 100615985488007) (lf 864774697110732824) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 1130504670667014152) (lf 1548467) (lf 1548467)) (node (lf 778319) (lf 6789068426640514777096) (lf 778319) (lf 778319)) (node (lf 3375425) (lf 140750776483872) (lf 3375425) (lf 3375425))) (node (node (lf 319523) (lf 12885606464) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1107970730014720014) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1153049057083326472) (lf 16040927463) (lf 16040927463)) (node (lf 3391869) (lf 7969876236634862157862) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 8560181054193896308774) (lf 90117)) (node (lf 1400995) (lf 14227767368) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 738675560972320788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 1153055654153191432) (lf 16040911047) (lf 16040911047))) (node (node (lf 4899086345) (lf 864790095440904244) (lf 8781623065464292442182) (lf 4899086345)) (node (lf 1062944631225090188) (lf 783720898934194220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 882795697320525860) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576213) (lf 9076689875064563744782) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140973577) (lf 918813493921644560) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508519) (lf 8265006136212335362102) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 1130538759554515012) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304157438144) (lf 7305793441184017317910) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 819742003801809030) (lf 918817892102406168) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1564843) (lf 1130522262853320712) (lf 1564843) (lf 1564843)) (node (lf 6510321753) (lf 6051207670890045292552) (lf 6510321753) (lf 6510321753)) (node (lf 3178821) (lf 140751984590880) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 774708756306296856) (lf 1153056755678101542) (lf 1597579)) (node (lf 127005875364007) (lf 15033172054) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 85222217744406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478765) (lf 7969732107153134878732) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476787339) (lf 7526956208386795044880) (lf 9076861052532334362712) (lf 11476787339)) (node (lf 1071952929991475342) (lf 94563771940908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513262256455483408) (lf 828753601303609382) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 7986667575) (lf 1098959680723746836) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724123619464) (lf 105563317338136) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 1008911876090298432) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671256) (lf 1130531064315183192) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178765) (lf 1153049058022850582) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 138549069316126) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107757) (lf 698140415009931276) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581)) (node (lf 3342673) (lf 9076545771971115532324) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 589891) (lf 8560262128882793775160) (lf 11074084997)) (node (lf 7046750217) (lf 9297942726354516951070) (lf 7046750217) (lf 7046750217)) (node (lf 7047028805) (lf 1071941933532561430) (lf 7047028805) (lf 7047028805)) (node (lf 130307497500845) (lf 9076861010750892507148) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 774698310208405636) (lf 138548129792016) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 954858784151896110) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771155) (lf 1130538757541249062) (lf 134704738771155) (lf 134704738771155)) (node (lf 7047159865) (lf 1153030366190682132) (lf 7047159865) (lf 7047159865))) (node (node (lf 99516071190675) (lf 8264852997332330070040) (lf 99516071190675) (lf 99516071190675)) (node (lf 466999) (lf 123151745400904) (lf 466999) (lf 466999)) (node (lf 1728715) (lf 1130534364192292972) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 882796790993436704) (lf 3440927) (lf 3440927))) (node (node (lf 1302683) (lf 112161863598126) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 1071941932861472780) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 7305739390291907379208) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 7969885242734605287460) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 774708756708950046) (lf 9076689904751377694788) (lf 2617434119)) (node (lf 11745452171) (lf 7822284265248361283614) (lf 11745452171) (lf 11745452171)) (node (lf 7315496973) (lf 138003205521440) (lf 7315496973) (lf 7315496973)) (node (lf 17181819112) (lf 7305649321597894688782) (lf 17181819112) (lf 17181819112))) (node (node (lf 96216999387275) (lf 783705505234534416) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 9298023803242437673012) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1107986671322202139) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719037) (lf 6789140491931134230550) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 47830836371463) (lf 7084360455804573614104) (lf 47830836371463) (lf 47830836371463)) (node (lf 105565532897460) (lf 698136016694919176) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832804045) (lf 5460866824533992112136) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 1062957271447273504) (lf 3375413) (lf 3375413))) (node (node (lf 35736342749201) (lf 12214403126) (lf 35736342749201) (lf 35736342749201)) (node (lf 106115624304824) (lf 1130511268139532302) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 8781541966586139164680) (lf 15369543845) (lf 15369543845)) (node (lf 3342703) (lf 1153049058962374692) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 8560262118987189125158) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 13690847308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 828747553519894548) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 7231790286609372577804) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 1135012670153392192) (lf 8707908146763358076998) (lf 84122371432581)) (node (lf 3154436111) (lf 8264952087519248678956) (lf 3154436111) (lf 3154436111)) (node (lf 5302231057) (lf 1130522264732368932) (lf 5302231057) (lf 5302231057)) (node (lf 139104664461493) (lf 9076861011850404134926) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140957193) (lf 7822338300747308433424) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 1008906378532159542) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 1044943975603830854) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 9076680872263355498518) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 1008889885857857560) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 1130533257969762312) (lf 1466523) (lf 1466523)) (node (lf 141302345490649) (lf 9076473698983914684424) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293509) (lf 140753058463776) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1089541) (lf 13087522846) (lf 8707746009480191049784) (lf 1089541)) (node (lf 1035923583015338118) (lf 7084324430306089467934) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 126457193447558) (lf 747682760361295894) (lf 126457193447558) (lf 126457193447558)) (node (lf 16980484331) (lf 7231952416195958210572) (lf 16980484331) (lf 16980484331))) (node (node (lf 42334217707533) (lf 86871082516496) (lf 9076861061328427384936) (lf 42334217707533)) (node (lf 385069) (lf 1008900880974135340) (lf 385069) (lf 385069)) (node (lf 14295916691) (lf 891803996086911014) (lf 14295916691) (lf 14295916691)) (node (lf 16577872054) (lf 7305649324896429572116) (lf 16577872054) (lf 16577872054))) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 8265060184905422045248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 1130538760896692312) (lf 778267) (lf 778267)) (node (lf 3162383) (lf 747687700647411744) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007063) (lf 105564659515436) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685058221) (lf 1130493675819008012) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 8560027915313891016712) (lf 1876131) (lf 1876131)) (node (lf 3359063) (lf 7969822192339821985828) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 639043) (lf 9003056044246666379320) (lf 13221601413)) (node (lf 3825508361) (lf 7822230222052832739358) (lf 3825508361) (lf 3825508361)) (node (lf 7047159881) (lf 140754333909014) (lf 7047159881) (lf 7047159881)) (node (lf 7449960527) (lf 6051207674188580175886) (lf 7449960527) (lf 7449960527))) (node (node (lf 918828891447050372) (lf 7084261372214724771856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 95663283617838) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 1130511270958104632) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693418338057388088) (lf 9076861015148939018260) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 117108257235077) (lf 7084324427007554584600) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543157) (lf 123151745466440) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 1108015261108060268) (lf 1663131) (lf 1663131)) (node (lf 3277089) (lf 1107976775717404704) (lf 3277089) (lf 3277089))) (node (node (lf 18144022421519) (lf 123156980039726) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575599) (lf 1130538755796418572) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 1153022668803866632) (lf 7852564549) (lf 7852564549)) (node (lf 3228003) (lf 9002902910864219226148) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10134560903) (lf 783720904101576748) (lf 9002983993249698086980) (lf 10134560903)) (node (lf 59926403964965) (lf 86866653675550) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 138004547862560) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 8781388847497343172622) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911371) (lf 7822230214356251344912) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460773) (lf 1135006070465953844) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 1130512371275055172) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345000124) (lf 8560027923010472411158) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84023517546404981246148614) (lf 819738699897421848) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532881048) (lf 85221278220296) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510338135) (lf 8559919828922833928200) (lf 6510338135) (lf 6510338135)) (node (lf 3424567) (lf 140750642249760) (lf 3424567) (lf 3424567))) (node (node (lf 53328528744465) (lf 12214517814) (lf 53328528744465) (lf 53328528744465)) (node (lf 140750441922744) (lf 1130522263255973902) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 8560262102494514708488) (lf 7047274535) (lf 7047274535)) (node (lf 3408249) (lf 7305739406784581795878) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 774708755769425936) (lf 1153040263003439142) (lf 1335429)) (node (lf 1026919682631049378) (lf 138552156323916) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276495052932) (lf 1044920335634071572) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638249700) (lf 7305586270103599759372) (lf 15638249700) (lf 15638249700))) (node (node (lf 83572078723204) (lf 13086867528) (lf 1153049061244076102) (lf 83572078723204)) (node (lf 61026049777679) (lf 819749695416352812) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510190665) (lf 1130533259848810532) (lf 6510190665) (lf 6510190665)) (node (lf 1135041812513980596) (lf 8707538824106122330132) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 139277) (lf 1134986279256702992) (lf 139277) (lf 139277)) (node (lf 101717107957927) (lf 8265060179407863906358) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288921) (lf 1071965573368102982) (lf 6510288921) (lf 6510288921)) (node (lf 3416479) (lf 9002902903167637831702) (lf 3416479) (lf 3416479))) (node (node (lf 31338296188951) (lf 100066161770526) (lf 31338296188951) (lf 31338296188951)) (node (lf 2056347) (lf 1107970729612066824) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 882780298318970888) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227975) (lf 1108019656671526944) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 11677491246) (lf 1153029269094957112) (lf 1409392645)) (node (lf 3825524773) (lf 6715398556030482104350) (lf 3825524773) (lf 3825524773)) (node (lf 40136939708425) (lf 882790749182656534) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900154029) (lf 9076626823570268815372) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797121270329483268) (lf 100065222246416) (lf 9076897092324469669996) (lf 9887797121270329483268)) (node (lf 385041) (lf 819750795464851502) (lf 385041) (lf 385041)) (node (lf 64327403610181) (lf 1044926383417786406) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913369) (lf 8707691946493453205524) (lf 7986913369) (lf 7986913369))) (node (node (lf 14161207443) (lf 6346391613663047041048) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 8265096213702441074752) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 1071984265065775208) (lf 1810643) (lf 1810643)) (node (lf 3293455) (lf 972867685371379744) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007049) (lf 116559775957036) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564735) (lf 1130504670935449612) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 6789149491433807593480) (lf 1892515) (lf 1892515)) (node (lf 3359067) (lf 9002839860469435924516) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7231862348606289805445) (lf 1335382) (lf 9003083065844430651448) (lf 7231862348606289805445)) (node (lf 860217) (lf 819741998834958366) (lf 860217) (lf 860217)) (node (lf 5302231115) (lf 137999849668640) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 972855590743441422) (lf 16040911023) (lf 16040911023))) (node (node (lf 43432789811215) (lf 9297870661063897497616) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 7084369478396991160372) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 1044936279022436408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056427) (lf 882787994900365334) (lf 2056427) (lf 2056427))) (node (node (lf 954846693886673028) (lf 7084333434206809341976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543129) (lf 9298113888429124780108) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 1130537662861443182) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 972878680487821344) (lf 3162407) (lf 3162407))) (node (node (lf 855771350710796430) (lf 12080185396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 85221680873486) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 8707745983091911983112) (lf 16443580645) (lf 16443580645)) (node (lf 3244397) (lf 8707836070477622345764) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208351879) (lf 918841537910636588) (lf 9076843027138708570180) (lf 11208351879)) (node (lf 7315234829) (lf 86867190595614) (lf 7315234829) (lf 7315234829)) (node (lf 1062962225558880396) (lf 135250333057056) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16309182643) (lf 1153012773601722382) (lf 16309182643) (lf 16309182643))) (node (node (lf 783705509597364358) (lf 819734302253563920) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 8265060178308352278580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 1130531062973005892) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 210014640652350) (lf 6789149499130388987926) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 100615985504407) (lf 7527136356769936703512) (lf 100615985504407) (lf 100615985504407)) (node (lf 417835) (lf 747682759421771784) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 7969633025762309292040) (lf 6376054863) (lf 6376054863)) (node (lf 3391803) (lf 1071965570347876384) (lf 3391803) (lf 3391803))) (node (node (lf 10625756950164884619280) (lf 112163071557696) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 680003) (lf 1071941932995690510) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 8707908112678497615880) (lf 7986798663) (lf 7986798663)) (node (lf 3187075) (lf 9002839861568947552294) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 107212048023568) (lf 1153049059096592422) (lf 1335431)) (node (lf 1368103) (lf 16912449614) (lf 1368103) (lf 1368103)) (node (lf 47834057990151) (lf 1071941933398343700) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 140746883858444) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 123156241842254) (lf 1153056757825585222) (lf 1006739467)) (node (lf 131404458746023) (lf 8265006130714777223212) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396644405983100600336) (lf 1107975678689460260) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2023543) (lf 891794094777696276) (lf 2023543) (lf 2023543))) (node (node (lf 270353) (lf 94568200896536) (lf 270353) (lf 270353)) (node (lf 101717107859607) (lf 1008906378532208694) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034163412) (lf 1107994370387132486) (lf 15034163412) (lf 15034163412)) (node (lf 3178761) (lf 9076770944255903072278) (lf 3178761) (lf 3178761))) (node (node (lf 31338296188949) (lf 10603839518) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362575917) (lf 698136016963354636) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 1062924286098145288) (lf 876645) (lf 876645)) (node (lf 3457359) (lf 7305658340891777351716) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 12886237248) (lf 8781541992974418231352) (lf 4630683653)) (node (lf 319497) (lf 783713201815928862) (lf 319497) (lf 319497)) (node (lf 57730333745223) (lf 972862741730230294) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980484301) (lf 9076689873965052117004) (lf 16980484301) (lf 16980484301))) (node (node (lf 95117487743109) (lf 9664315408) (lf 95117487743109) (lf 95117487743109)) (node (lf 532497) (lf 864786791738638382) (lf 532497) (lf 532497)) (node (lf 102762974726248130400632900) (lf 1071947981182058534) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986683961) (lf 9076680871163843870740) (lf 7986683961) (lf 7986683961))) (node (node (lf 46732801155093) (lf 711652308840333336) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543159) (lf 112155421147208) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 1108013062084804712) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 1098968476816801824) (lf 3162391) (lf 3162391))) (node (node (lf 7969822186296669536392) (lf 98967723868206) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532543) (lf 1044920335097200652) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 8560036922513145774088) (lf 1990851) (lf 1990851)) (node (lf 3375457) (lf 7969876235535350530084) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 7969885260326791331908) (lf 4764803079)) (node (lf 3154485291) (lf 9297978755151535980574) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 138001863180320) (lf 1679437) (lf 1679437)) (node (lf 17248936169) (lf 1107963581577822222) (lf 17248936169) (lf 17248936169))) (node (node (lf 81605370651179753903570950) (lf 7527046280379342618640) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 64324987297813) (lf 8264961099116549947444) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 1071957876786708536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585662906428) (lf 1098960780235374614) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 17044108140563) (lf 783709903817916440) (lf 17044108140563) (lf 17044108140563)) (node (lf 106115288719541) (lf 1008922871206690900) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 1130538762775740532) (lf 8389369933) (lf 8389369933)) (node (lf 3457327) (lf 140749836845088) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140077751713934) (lf 12080300084) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362543137) (lf 1130494775464869902) (lf 4362543137) (lf 4362543137)) (node (lf 15906676933) (lf 1153029265873731592) (lf 15906676933) (lf 15906676933)) (node (lf 3211631) (lf 8707908128071660404772) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13356032135) (lf 95668450951214) (lf 1153055658179723332) (lf 13356032135)) (node (lf 130304812884133) (lf 9298113863140357341214) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302214727) (lf 747687708499165220) (lf 5302214727) (lf 5302214727)) (node (lf 8389566549) (lf 7969885230639977381902) (lf 8389566549) (lf 8389566549))) (node (node (lf 1187857) (lf 864770298527350800) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 864791188845625398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401685) (lf 1130534361507938372) (lf 5973401685) (lf 5973401685)) (node (lf 17249050849) (lf 7231952421693516349462) (lf 17249050849) (lf 17249050849))) (node (node (lf 6715326495144419672198) (lf 8265006119719660945432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 882790748243132424) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 7231790284410349322248) (lf 6375989279) (lf 6375989279)) (node (lf 3408193) (lf 1044953867785797664) (lf 3408193) (lf 3408193))) (node (node (lf 352291) (lf 123158187999296) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 1130538755930636302) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 8781713103371979554824) (lf 16577798375) (lf 16577798375)) (node (lf 3416479) (lf 8560172046994641551398) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 8707755006783841157158) (lf 155653)) (node (lf 1466531) (lf 704584) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 1130493676355878932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1153056753664835592) (lf 16040911015) (lf 16040911015))) (node (node (lf 4899151881) (lf 98966985883700) (lf 9002983994349209714758) (lf 4899151881)) (node (lf 1062952877763674252) (lf 7084360466799689891884) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644899552838074382) (lf 1130511269615927332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664576181) (lf 8560262105793049591822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2214731791) (lf 79170072281104) (lf 2214731791) (lf 2214731791)) (node (lf 65424767508503) (lf 918834384642572342) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 140754334285892) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 7969876227838769135638) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 83568655712280) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564827) (lf 1044920334828765192) (lf 1564827) (lf 1564827)) (node (lf 6510321697) (lf 6789077433839769534472) (lf 6510321697) (lf 6510321697)) (node (lf 3195205) (lf 1062977062656868384) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 783715955561054232) (lf 7305793459875714990136) (lf 1335443)) (node (lf 127005338427527) (lf 16912449622) (lf 127005338427527) (lf 127005338427527)) (node (lf 15436669122) (lf 137998775877654) (lf 15436669122) (lf 15436669122)) (node (lf 68726792429613) (lf 8560027917512914272268) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624270987) (lf 684626313432203280) (lf 9076870059731589120088) (lf 13624270987)) (node (lf 1071961176664260750) (lf 918828887218683948) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 1130504672680280102) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1107966880112705556) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731948684) (lf 10201137176) (lf 9731948684) (lf 9731948684)) (node (lf 7010591510958326464662) (lf 918839882334961728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 1062968269717995608) (lf 778333) (lf 778333)) (node (lf 3195149) (lf 9076861016248450646038) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507029) (lf 95669054717996) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559221) (lf 85221546655756) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 6789140484234552836104) (lf 1925349) (lf 1925349)) (node (lf 3375445) (lf 1153012775078117412) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 1597512) (lf 9002983986652628320312) (lf 13221568645)) (node (lf 466981) (lf 810734799177547806) (lf 466981) (lf 466981)) (node (lf 4899512329) (lf 1130534358420930582) (lf 4899512329) (lf 4899512329)) (node (lf 139104127393965) (lf 1153056753933271052) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918813498284261508) (lf 6346391609265000529936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282405043) (lf 95663283568686) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 140748629696550) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693418338862825560) (lf 8560262109091584475156) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 117108257235091) (lf 9297870665461944008728) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655833) (lf 138546787237960) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 1099008061853302892) (lf 2056403) (lf 2056403)) (node (lf 3490079) (lf 972868784883023904) (lf 3490079) (lf 3490079))) (node (node (lf 1269907) (lf 11677581358) (lf 1269907) (lf 1269907)) (node (lf 516143) (lf 1130534357749841932) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 8560117987306438590472) (lf 7852630117) (lf 7852630117)) (node (lf 3539297) (lf 8560181053094384680996) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4764917767) (lf 783715955963707422) (lf 1153030369411907652) (lf 4764917767)) (node (lf 15772016811) (lf 864777995645616158) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 127553751547936) (lf 59928551661581) (lf 59928551661581)) (node (lf 17181802728) (lf 7969732108252646506510) (lf 17181802728) (lf 17181802728))) (node (node (lf 87420906365063) (lf 8264925050528321617936) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702859493557) (lf 98961281581108) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254295) (lf 1130538758749208632) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664527037) (lf 7231862349700968775702) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 47832447049751) (lf 810731501045317656) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992472) (lf 1130481580922486792) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353237) (lf 630578716770140168) (lf 16980353237) (lf 16980353237)) (node (lf 3391797) (lf 1071964470836232224) (lf 3391797) (lf 3391797))) (node (node (lf 53328528793617) (lf 112162400469046) (lf 53328528793617) (lf 53328528793617)) (node (lf 1153027620231151800) (lf 891797947900542990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 9002902895471056437256) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 9076861023945032040484) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 10939924496) (lf 8781623047872106397734) (lf 1106053)) (node (lf 99517413499013) (lf 116561923440716) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839618) (lf 1130504671472320532) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870068535266164902) (lf 7305577262904345001996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 684626317392527492) (lf 112161125400648) (lf 8781695123058330501190) (lf 684626317392527492)) (node (lf 7449468967) (lf 9297969755648862617644) (lf 7449468967) (lf 7449468967)) (node (lf 6510207049) (lf 1044925283906158628) (lf 6510207049) (lf 6510207049)) (node (lf 139104664330421) (lf 1153052356020912142) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1140957193) (lf 954842291477528592) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 1135007169977581622) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 1130531063107223622) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 7969885235038023893014) (lf 3227907) (lf 3227907))) (node (node (lf 31337759301653) (lf 94568603549726) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056371) (lf 1071941932593037320) (lf 2056371) (lf 2056371)) (node (lf 141302345474265) (lf 738665108095631368) (lf 141302345474265) (lf 141302345474265)) (node (lf 3342661) (lf 1108015258624950304) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 11544059948) (lf 8781532985775163473976) (lf 872488965)) (node (lf 1035927981061849222) (lf 7527046288075924013086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528773) (lf 1130494776001740822) (lf 4899528773) (lf 4899528773)) (node (lf 15906726093) (lf 7305739392490930634764) (lf 15906726093) (lf 15906726093))) (node (node (lf 9887652990688889487364) (lf 94567664025616) (lf 9076897090125446414440) (lf 9887652990688889487364)) (node (lf 4362461229) (lf 8264952088618760306734) (lf 4362461229) (lf 4362461229)) (node (lf 16309182611) (lf 1130512369261789222) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259766) (lf 7969732111551181389844) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10134659219) (lf 10201251864) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 954868679756595264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 140754334449752) (lf 680011) (lf 680011)) (node (lf 3211535) (lf 828752495148040224) (lf 3211535) (lf 3211535))) (node (node (lf 101715094446217) (lf 11543314476) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091061) (lf 747682759690207244) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 9002749773083725561864) (lf 1925351) (lf 1925351)) (node (lf 3424599) (lf 8560118002699601379364) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 1597518) (lf 9076843020541638803512) (lf 11074183301)) (node (lf 7046897701) (lf 8264952079822667284510) (lf 7046897701) (lf 7046897701)) (node (lf 5973286921) (lf 90170355646496) (lf 5973286921) (lf 5973286921)) (node (lf 7449731119) (lf 738668406630514702) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891648401540) (lf 711647910793822224) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308953267) (lf 1008901980485697582) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 891813891691561016) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693417238545760312) (lf 1153055654958497812) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 117110136316053) (lf 7527046284777389129752) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 138546787303496) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956932425629850) (lf 1130538762238869612) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195173) (lf 140748628738080) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550798358) (lf 138550143057966) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575583) (lf 140754333827084) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517)) (node (lf 3260771) (lf 9076689887159191650340) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208302727) (lf 810742501865848876) (lf 9076770969544670511172) (lf 11208302727)) (node (lf 3020201997) (lf 954849988058873886) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 130852286480416) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 9002749776382260445198) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 8264952072126085890064) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460757) (lf 918833285265195060) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151174) (lf 972885282054144068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513899808129212) (lf 8781388851895389683734) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 87421443301523) (lf 819738700300075032) (lf 87421443301523) (lf 87421443301523)) (node (lf 516157) (lf 137997836353544) (lf 516157) (lf 516157)) (node (lf 6510338127) (lf 8707493781512778776584) (lf 6510338127) (lf 6510338127)) (node (lf 3506487) (lf 972886377069330464) (lf 3506487) (lf 3506487))) (node (node (lf 53330676293657) (lf 123157516910646) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441906360) (lf 1044920335231418382) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986864231) (lf 8707836055084459556872) (lf 7986864231) (lf 7986864231)) (node (lf 3424633) (lf 7969822193439333613606) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 774698305241579536) (lf 8707908129171172032550) (lf 1597573)) (node (lf 1026915284114751620) (lf 14227767374) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1130531059751780372) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 738667307118886924) (lf 7449976939) (lf 7449976939))) (node (node (lf 83572548509830) (lf 112163272900684) (lf 9076861042636729712710) (lf 83572548509830)) (node (lf 91277957943849737030778894) (lf 864785691690139692) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5167980561) (lf 1071946881670430756) (lf 5167980561) (lf 5167980561)) (node (lf 1135041812513849524) (lf 738671705165398036) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 2214731785) (lf 9298113855443775946768) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 9298077847537477845046) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973286937) (lf 1130534361642156102) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 9076689879462610255894) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 105563719991326) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224227824150015983770) (lf 1130538755527983112) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668568) (lf 891787497707929608) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260743) (lf 140753863868448) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 12080930868) (lf 7969885253729721565240) (lf 2483134469)) (node (lf 2617548809) (lf 7084333437505344225310) (lf 2617548809) (lf 2617548809)) (node (lf 5973286983) (lf 1130511268676403222) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 8707745985290935238668) (lf 16980484325) (lf 16980484325))) (node (node (lf 95117487743115) (lf 105562780467216) (lf 1153056760509939822) (lf 95117487743115)) (node (lf 532525) (lf 8264961095818015064110) (lf 532525) (lf 532525)) (node (lf 48933972254741) (lf 1130531060959739942) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913337) (lf 7305793440084505690132) (lf 7986913337) (lf 7986913337))) (node (node (lf 7748434236364146507923) (lf 6420178589958019465240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 9298113881832055013440) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 1130534363923857512) (lf 1810635) (lf 1810635)) (node (lf 3326223) (lf 1044925280483049504) (lf 3326223) (lf 3326223))) (node (node (lf 828746454143238280) (lf 11543429164) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592311) (lf 882790748511567884) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 7231871349203642138632) (lf 1990891) (lf 1990891)) (node (lf 3391835) (lf 9076626836764408348708) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 704579) (lf 9076897063737167347768) (lf 1105927)) (node (lf 860169) (lf 7822239229252087496734) (lf 860169) (lf 860169)) (node (lf 15772262603) (lf 101165472088096) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 1044913185855111182) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 43433863553039) (lf 6420241635954756255760) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638464533) (lf 7527091336166825705524) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 1130531062167699512) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072701) (lf 891795194289324054) (lf 2072701) (lf 2072701))) (node (node (lf 954862087250813074) (lf 783709902878392344) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 532537) (lf 116554004594766) (lf 532537) (lf 532537)) (node (lf 8389402717) (lf 1108016360619688046) (lf 8389402717) (lf 8389402717)) (node (lf 3227943) (lf 1044936275599491104) (lf 3227943) (lf 3227943))) (node (node (lf 999886538786652302) (lf 112162266251316) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864796144030826654) (lf 137998239006734) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241477) (lf 8781532959386884407304) (lf 15638241477) (lf 15638241477)) (node (lf 3309933) (lf 8781623046772594769956) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355835527) (lf 107213927137324) (lf 1153049061109858372) (lf 13355835527)) (node (lf 95119232770189) (lf 1008893184392675358) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464460) (lf 138005219033120) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224480056519836713138) (lf 8560117990604973473806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206245908618) (lf 8264961079325340647440) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759956) (lf 1008905279020580916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 1062957274601717828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 210014640521278) (lf 7305658333195195957270) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 100615582834823) (lf 864774696573861912) (lf 100615582834823) (lf 100615582834823)) (node (lf 11584834534455200006170) (lf 1130494775062216712) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778327) (lf 8707502788712033533960) (lf 778327) (lf 778327)) (node (lf 3522875) (lf 1098987168514752544) (lf 3522875) (lf 3522875))) (node (node (lf 87046201075363972919787536) (lf 12885540928) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1614019) (lf 1130534357884059662) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 9003056017858387312648) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 9076626837863919976486) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 79170608848912) (lf 9076861025044543668262) (lf 1597575)) (node (lf 3691372583) (lf 14227783764) (lf 3691372583) (lf 3691372583)) (node (lf 98531217821735768226848834) (lf 1130534358286712852) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224444023324234301610) (lf 6789140486433576091660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 138551552344142) (lf 8781695132953935151192) (lf 9597722763)) (node (lf 131403384938639) (lf 918828887084433452) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513252360850833424) (lf 1130538757407031332) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 974963) (lf 972858889278324756) (lf 974963) (lf 974963))) (node (node (lf 79724190736521) (lf 95667712540696) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 1008906378532274230) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671256) (lf 1130538759688732742) (lf 123159866671256) (lf 123159866671256)) (node (lf 3211529) (lf 1153040261929697302) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233365) (lf 116558836432926) (lf 48930482233365) (lf 48930482233365)) (node (lf 8389140541) (lf 1130481581190922252) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 1098953083653980168) (lf 876647) (lf 876647)) (node (lf 3178833) (lf 7969741127546529169444) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 12885450816) (lf 9002902921859335503928) (lf 4630814725)) (node (lf 860199) (lf 7822203200455068467230) (lf 860199) (lf 860199)) (node (lf 48933166964745) (lf 1044920335768289302) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980484269) (lf 8707836057283482812428) (lf 16980484269) (lf 16980484269))) (node (node (lf 112709673787525) (lf 116557896908816) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369129474180087824) (lf 8265006131814288850990) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 102762089264516544363790356) (lf 1130534359494672422) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597337) (lf 8560181044298291658772) (lf 7852597337) (lf 7852597337))) (node (node (lf 46732801122309) (lf 711652309242986520) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737953558553) (lf 954875276826345544) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 1130538761970434152) (lf 1827019) (lf 1827019)) (node (lf 3211543) (lf 1107975676205760544) (lf 3211543) (lf 3211543))) (node (node (lf 972878684850667656) (lf 100067235512366) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309039) (lf 1130531059214909452) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 9002758780282980319240) (lf 1990819) (lf 1990819)) (node (lf 3408225) (lf 8560172045895129923620) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1543626759) (lf 15033983072) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 11745468587) (lf 864777994706092062) (lf 11745468587) (lf 11745468587)) (node (lf 5167996997) (lf 108862053597216) (lf 5167996997) (lf 5167996997)) (node (lf 17248919785) (lf 6125057700878335901710) (lf 17248919785) (lf 17248919785))) (node (node (lf 81605370723237347941498886) (lf 6641611572038928285712) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 7527136372163099492404) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834291348) (lf 1130534360702631992) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1711436585126035516) (lf 1107967979624333334) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 30238650343447) (lf 8264925054926368129048) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107974297) (lf 9298167936022699835476) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305045) (lf 140754334679156) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 891820483057057824) (lf 3178801) (lf 3178801))) (node (node (lf 18144022437905) (lf 123157382692916) (lf 18144022437905) (lf 18144022437905)) (node (lf 11806208975238779568160) (lf 828747553117241358) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676901) (lf 7969885227341442498568) (lf 15906676901) (lf 15906676901)) (node (lf 3244399) (lf 8781695104366632828964) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7305658333200028598407) (lf 918841538044854318) (lf 1153056757691367492) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 7084333445201925619756) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1130494776941264932) (lf 7449731143) (lf 7449731143)) (node (lf 8389566517) (lf 8560181040999756775438) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 7822284257551779889168) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 7527136373262611120182) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 1130537660042870852) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249050817) (lf 7305739397988488773654) (lf 17249050817) (lf 17249050817))) (node (node (lf 711652314142883974) (lf 9298023787849274884120) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548443) (lf 1130511267736879112) (lf 1548443) (lf 1548443)) (node (lf 778271) (lf 7305577260705321746440) (lf 778271) (lf 778271)) (node (lf 3506497) (lf 1071975465952673824) (lf 3506497) (lf 3506497))) (node (node (lf 417827) (lf 138551351017536) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 140754333843470) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 9003074032256896827400) (lf 15638257863) (lf 15638257863)) (node (lf 3441021) (lf 8707745999584586399782) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 9076689888258703278118) (lf 90119)) (node (lf 1351717) (lf 15033172040) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 747682760227078164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 639588115048153100) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760533807327459983364) (lf 864791194952532022) (lf 9076770970644182138950) (lf 79791760533807327459983364)) (node (lf 1062952877763625100) (lf 7822230229749414133804) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302231113) (lf 891802896575283236) (lf 5302231113) (lf 5302231113)) (node (lf 134706483601589) (lf 8781623034677966864398) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2214731791) (lf 79170609152016) (lf 2214731791) (lf 2214731791)) (node (lf 30239992635415) (lf 100060793208886) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106505241) (lf 972886381565771846) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 8560172038198548529174) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 1134990677303214104) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 1130531058946473992) (lf 2056383) (lf 2056383)) (node (lf 6510288929) (lf 7305586267904576503816) (lf 6510288929) (lf 6510288929)) (node (lf 3227973) (lf 1099005860212703264) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 10940039198) (lf 7969876246530466807864) (lf 1597587)) (node (lf 819750800901554310) (lf 138553498501216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13356253318) (lf 738675561106538518) (lf 13356253318) (lf 13356253318)) (node (lf 68726792233005) (lf 9002749775282748817420) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7453250302387237781643) (lf 8264825971336519286800) (lf 9076897081329353392216) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 918828887755554860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 882796796832153638) (lf 5839167571) (lf 5839167571)) (node (lf 16577872102) (lf 6125057704176870785044) (lf 16577872102) (lf 16577872102))) (node (node (lf 9731948680) (lf 112160387203096) (lf 9731948680) (lf 9731948680)) (node (lf 9076653869361651925158) (lf 7822338327135587500096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1130533263338471512) (lf 761939) (lf 761939)) (node (lf 3244301) (lf 9076897045045469675542) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 98967589650476) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 137998104789004) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 7231862342004387381256) (lf 1990885) (lf 1990885)) (node (lf 3391829) (lf 7231952429390097743908) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 13691805772) (lf 9076770962947600744504) (lf 10000375941)) (node (lf 303113) (lf 7527082316872943042590) (lf 303113) (lf 303113)) (node (lf 57730333745221) (lf 1098963531296833558) (lf 57730333745221) (lf 57730333745221)) (node (lf 9298226494919463764140) (lf 6051198666989325418510) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046280383705464964) (lf 6420178585559972954128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 918829986730311726) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 140754334040102) (lf 134705007239381) (lf 134705007239381)) (node (lf 1693418338862825528) (lf 8707908119275567382548) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 117110136283283) (lf 6420241640352802766872) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 116554004594760) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 1130537662727225452) (lf 1728667) (lf 1728667)) (node (lf 3178785) (lf 1044926379994693664) (lf 3178785) (lf 3178785))) (node (node (lf 1269899) (lf 116559910174766) (lf 1269899) (lf 1269899)) (node (lf 516127) (lf 1098963530625744908) (lf 516127) (lf 516127)) (node (lf 7315693637) (lf 8707691939896383438856) (lf 7315693637) (lf 7315693637)) (node (lf 3162467) (lf 8707755005684329529380) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4765048839) (lf 864780749256523806) (lf 8560262135479863541828) (lf 4765048839)) (node (lf 1417261) (lf 8265006123018195828766) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 138004279394336) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 8560027918612425900046) (lf 7986913395) (lf 7986913395))) (node (node (lf 96216999387271) (lf 9297942718657935556624) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973625493) (lf 954862082686779444) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 140754334187576) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345131228) (lf 7305649325995941199894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84022336846697872777953286) (lf 8264952076524132401176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717040857240) (lf 698139315229851656) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980353229) (lf 6789032397843495747592) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 1098986069003108384) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293663) (lf 12214452278) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231151800) (lf 1130512367651176462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 9076689871766028861448) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 1153055656032239652) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 9664225296) (lf 9002983976757023670310) (lf 1138821)) (node (lf 125906229502117) (lf 13690912844) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284410613892) (lf 882790749048438804) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 6051207673089068548108) (lf 1908841) (lf 1908841))) (node (node (lf 684626317392527492) (lf 5235081251) (lf 9003056051943247773766) (lf 684626317392527492)) (node (lf 7449468943) (lf 7084369473998944649260) (lf 7449468943) (lf 7449468943)) (node (lf 5302198289) (lf 1130531060825522212) (lf 5302198289) (lf 5302198289)) (node (lf 134705544077493) (lf 6051207677487115059220) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2214731789) (lf 79170609201168) (lf 2214731789) (lf 2214731789)) (node (lf 93696104703966975552176150) (lf 7822338321638029361206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385241) (lf 1062958374113345606) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 8560181045397803286550) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346069) (lf 95668115193886) (lf 48929945346069) (lf 48929945346069)) (node (lf 1400987) (lf 1130534357481406472) (lf 1400987) (lf 1400987)) (node (lf 123709958095064) (lf 747672307484590088) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162439) (lf 1108016358136594464) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 13087637548) (lf 9002893914660080746552) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 7822194193255813709854) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 828747553654112278) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726061) (lf 8560117989505461846028) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887797105876965343236) (lf 95667175669776) (lf 1153056760107286632) (lf 9887797105876965343236)) (node (lf 3154485265) (lf 7084369475098456277038) (lf 3154485265) (lf 3154485265)) (node (lf 1089987672217763986) (lf 972868789379727398) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16577773750) (lf 8560027921910960783380) (lf 16577773750) (lf 16577773750))) (node (node (lf 12013707411) (lf 123155503644696) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 105558888267840) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955020955674) (lf 1062977065811017832) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244303) (lf 882795691481792544) (lf 3244303) (lf 3244303))) (node (node (lf 119307280490633) (lf 112161729380396) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091053) (lf 1130494775330652172) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 9076536749378697986056) (lf 1990887) (lf 1990887)) (node (lf 3490135) (lf 8707691955289546227748) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 14228414548) (lf 1153049060304551992) (lf 13221666949)) (node (lf 7046733833) (lf 9297969747952281223198) (lf 7046733833) (lf 7046733833)) (node (lf 7047028745) (lf 137999715434528) (lf 7047028745) (lf 7047028745)) (node (lf 13503516619794991923246) (lf 747675606019473422) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1171471) (lf 711647911196475408) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 1135002771931119662) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771093) (lf 1130512370469748792) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072827) (lf 738672804677025814) (lf 2072827) (lf 2072827))) (node (node (lf 117110136283269) (lf 774702704563159064) (lf 117110136283269) (lf 117110136283269)) (node (lf 466997) (lf 1135030259721961544) (lf 466997) (lf 466997)) (node (lf 1810525) (lf 140754334613612) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 882806686598234144) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614550798350) (lf 100067638165556) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 698140415144149006) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 7969876220142187741192) (lf 6778560549) (lf 6778560549)) (node (lf 3342691) (lf 1153030367264423972) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355786375) (lf 819749701120606252) (lf 8707908145663846449220) (lf 13355786375)) (node (lf 7315234853) (lf 86867190546462) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472097464516) (lf 138004682096672) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880275) (lf 9076536752677232869390) (lf 16577880275) (lf 16577880275))) (node (node (lf 6420178585566483398790) (lf 9297969740255699828752) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 7822338320538517733428) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 1130522266879852612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9335178535360133824700) (lf 9002749780780306956310) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100615582834835) (lf 7822239225953552613400) (lf 100615582834835) (lf 100615582834835)) (node (lf 499763) (lf 738675560167014408) (lf 499763) (lf 499763)) (node (lf 794719) (lf 639585916024897544) (lf 794719) (lf 794719)) (node (lf 3522871) (lf 1044943972181000224) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293649) (lf 138550679928886) (lf 53330676293649) (lf 53330676293649)) (node (lf 565315) (lf 1130531059349127182) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 8781623031379431981064) (lf 7449927751) (lf 7449927751)) (node (lf 3449251) (lf 8560118003799113007142) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 864780748316999696) (lf 9003056034351061729318) (lf 1138823)) (node (lf 1026919682161262724) (lf 704590) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 47834058006599) (lf 1062934734143586324) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 1062926485121400844) (lf 16040960235) (lf 16040960235))) (node (node (lf 83572548509828) (lf 112163272966220) (lf 1153051260267364422) (lf 83572548509828)) (node (lf 96218744414351) (lf 7822284272944942678060) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510190609) (lf 1130534359360454692) (lf 6510190609) (lf 6510190609)) (node (lf 1103514964915290292) (lf 828743699054985236) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2214731785) (lf 9298167898639304491024) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 954863182198456374) (lf 105015777091751) (lf 105015777091751)) (node (lf 103971162662587912732344344) (lf 1098987171132375110) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3482023) (lf 1153030366324899862) (lf 3482023) (lf 3482023))) (node (node (lf 31337759301641) (lf 10603790366) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 140747891343368) (lf 1548349) (lf 1548349)) (node (lf 140752589652184) (lf 972852292208558088) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293511) (lf 6789149506826970382372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 13087703092) (lf 8560181064089500958776) (lf 4630618117)) (node (lf 7046750245) (lf 783713201413275678) (lf 7046750245) (lf 7046750245)) (node (lf 7047028807) (lf 891797948437413910) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 9076680866765797359628) (lf 15906676941) (lf 15906676941))) (node (node (lf 112709673787531) (lf 9664266256) (lf 1153056760912593012) (lf 112709673787531)) (node (lf 368657) (lf 7527136368864564609070) (lf 368657) (lf 368657)) (node (lf 64327403610133) (lf 1062940781927301158) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986815065) (lf 8560172037099036901396) (lf 7986815065) (lf 7986815065))) (node (node (lf 1220629) (lf 6715326495137909162008) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 1008911876090413120) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 1099005862830047336) (lf 2056413) (lf 2056413)) (node (lf 3195157) (lf 1062939679260966944) (lf 3195157) (lf 3195157))) (node (node (lf 972861642219094152) (lf 123156845821996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592303) (lf 1130511268005314572) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 7305658325498614562824) (lf 1925315) (lf 1925315)) (node (lf 3490139) (lf 1153022670682914852) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1543577607) (lf 1597526) (lf 1153055657374416952) (lf 1543577607)) (node (lf 7046897673) (lf 819741999371829278) (lf 7046897673) (lf 7046897673)) (node (lf 13758980235) (lf 138001057775648) (lf 13758980235) (lf 13758980235)) (node (lf 16040960233) (lf 1071934784021987342) (lf 16040960233) (lf 16040960233))) (node (node (lf 43433863667727) (lf 7084324422609508073488) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864357) (lf 819754093462863924) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 1062950677531951160) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585663037532) (lf 972859988789952534) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 954862087250813060) (lf 7527055291976643887128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543129) (lf 1135023662652096590) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 1130538762373087342) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 1062950674377408544) (lf 3309863) (lf 3309863))) (node (node (lf 999903581552459926) (lf 12080234548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 738675560569667598) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 9002893888271801679880) (lf 15638241445) (lf 15638241445)) (node (lf 3342701) (lf 9002983975657512042532) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11208417415) (lf 1135001675037114412) (lf 9076861041537218084932) (lf 11208417415)) (node (lf 130303739125925) (lf 1134993975838097438) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 17181138976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 9076626824669780443150) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908614) (lf 864770298124697616) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002839869819446395028) (lf 8265096207105371308084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 1130533261996294212) (lf 1777753) (lf 1777753)) (node (lf 210014103650366) (lf 7969741119849947774998) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 100615985488019) (lf 7822284261949826400280) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 828747552714588168) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 9002650693891923230728) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 1107994367903711264) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 116561118134336) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1130537656418992142) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 9076842994153359736840) (lf 6912794663) (lf 6912794663)) (node (lf 3375485) (lf 7305793449980110340134) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1153052357631524902) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 123159530176596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 1130537656821645332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 7231862344203410636812) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 83572547584016) (lf 9003056061838852423768) (lf 11476770955)) (node (lf 855780147877691534) (lf 94563235069996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513262256589733904) (lf 140748495478820) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 974935) (lf 1044916484389994516) (lf 974935) (lf 974935))) (node (node (lf 79724123619464) (lf 98966247473176) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669463) (lf 9298167919530025418806) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564360344) (lf 140754334302278) (lf 14564360344) (lf 14564360344)) (node (lf 3227913) (lf 8707908120375079010326) (lf 3227913) (lf 3227913))) (node (node (lf 31337759285257) (lf 10603905054) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 698139315498287116) (lf 4094074925) (lf 4094074925)) (node (lf 843811) (lf 1107960283042938888) (lf 843811) (lf 843811)) (node (lf 3211601) (lf 8560036937906308562980) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 13087801408) (lf 9076689898154307928120) (lf 9463472261)) (node (lf 3825524745) (lf 783713202352799774) (lf 3825524745) (lf 3825524745)) (node (lf 57729259986953) (lf 1130531059885998102) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 9076770938758344933388) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 9664380944) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 918829986596061230) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1130537658029604902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 8707754996888236507156) (lf 7852597305) (lf 7852597305))) (node (node (lf 10182981044251920580612) (lf 7822131139562495524888) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362543159) (lf 116553870327880) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 140754334580840) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 140748494503968) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850651272) (lf 105564793733166) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309023) (lf 1062934733606715404) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1153012773199069192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440993) (lf 8707745998485074772004) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617368583) (lf 16912769148) (lf 8707755023276515573828) (lf 2617368583)) (node (lf 11611234443) (lf 7527136360068471586846) (lf 11611234443) (lf 11611234443)) (node (lf 7315497029) (lf 138001997414432) (lf 7315497029) (lf 7315497029)) (node (lf 15973843176) (lf 6789140487533087719438) (lf 15973843176) (lf 15973843176))) (node (node (lf 81605370723245044590043142) (lf 7084333429808762830864) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 101716973740197) (lf 7822284277342989189172) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587159) (lf 1098979474550980664) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020088509751603462204) (lf 140747554947094) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 47830836387863) (lf 9297942723055982067736) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719513) (lf 698134917183275016) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305037) (lf 140754334695542) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 972885277557686304) (lf 3211569) (lf 3211569))) (node (node (lf 35736342749209) (lf 138550545711156) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744825) (lf 1130504671069667342) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 8560181037701221892104) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 9003056033251550101540) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 95668451000366) (lf 8560262136579375169606) (lf 1122313)) (node (lf 846771849111306380) (lf 7527055302971760164908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302181903) (lf 828752501791981604) (lf 5302181903) (lf 5302181903)) (node (lf 7852433461) (lf 8707754993589701623822) (lf 7852433461) (lf 7852433461))) (node (node (lf 1140973581) (lf 864770299064221712) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796951) (lf 7822284278442500816950) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348809) (lf 1107993268392067099) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224555201) (lf 8560117995003019984918) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 819742003801809042) (lf 83568118792216) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 2056381) (lf 891797947497889800) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 8559955857719852957704) (lf 15101321375) (lf 15101321375)) (node (lf 3522881) (lf 1098997064119549984) (lf 3522881) (lf 3522881))) (node (node (lf 1351843) (lf 13690830920) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 698140415546802196) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 9076861008551869251592) (lf 15638257831) (lf 15638257831)) (node (lf 3359103) (lf 9076680881059448520742) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p31561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471626691c4a3e709cc059477190021dc41ba51ef927647bc4aa51f1896a00ec0a051ef87a6074a8f6c2d9097205028f5c5ef0906107a26ec1af09b91eae10087aaa3d3068c049513d840244f226ec0410119136626c853309b9479e01b812b096a04fa209c3f50825479620f91e381ba1cbc3c951e18b7e099432882a4a3bf184c2d386a6a3bb0f24192837907c5476e2ff91d082d700ec25a812b080a05ac3c1873b8fe61cea235c3f508d5476630a8628a37716c42d98028862b0c541ca446da3761e5a235c04b08da1042233c46b08ce15328ebc05b23814756100822ca3a717f48e8c5d50c25473e3cb864f0f721f828e6c28d0c9d472e18e822ca3930fbc0188404a38b0fd48e246698cd21b8434846e38dc61a4a8e3c6690d4d47160278412a38717fc89f51c187e217cc2708420a3370f448cd51bf801a00742ef84cb082546f63c28790a3771ee43ab51b98a7a11ba8dbc5b50ca946d603d9118a36712d420251b18bbe132c8b3475387ea1d4a8d7c2fb0f2946b62f984eb084146ae0d491a980d6024a214c607065b01bc214432b86560e0419640c7807e04740634a8d8ba6184a397c7e70e5d1cfe006817c884b0fdc21242fb8fbe1cfa17bc2fb06f20bda3d5c07b0f55060e0c18ae307462a120c1c39d07320e6c546417f830600640bf51a7868e1a628d2d1a5234e3cd41258f54a34f093c12b8f2ca34b36646c8824d1b19468e0ff804904211a661ac835512c51a5634c85a70d2946862b086fb0b252cd633e867f1669467e2f18218a33b027406141d986fa0ddc2bf81d8a3370be41b2422f87a20f4c1175199879e0c928cbc5bd00514656096817ca327142c49540c7813a031a357c6cf0e051aae35585af0d5d46361e5911c8b2f451c8c645958b2e14c42ca477590160dd43c08774a3230c348c7c8050ed71fbc3b5518d925e07744d0497ba31a25ec0f781e5127125ee8c6894303c625ea8c6c1dd03d607a453346ed8dda07bc0f58922a31715fc2c75189a31207a40f18918a313248c0ee8994a30f027406244a9895219d28c2c09d01e1460e101825f005146061e583e2a2ff006c2df50a78bee107e1f8841ea0ab415435f86bd208d415682a86c3214d45f61f88067084145ee1628394a2f31ad43599042a2ef080430285bea2eb049404a51738c0a01b411551718126245604a8069024923be48a88ef0cf623aa48ac67d0cfe24528b7c4c122cd1ffe8b0879c8f1f1e3c3f9871a8f4b1ffc40087a4a2db113c21b8b80a2d7097414f4ce188fe241260fcce105aa307a8b4c7fd0f531fbc3d4516787ea011420947f98b7e1b44337854c8e9f07dc3a7820a8e271fe438987bd0b111fb63fe86c90e2b1c543f65165873a1b628b1c5550dad100e1f78402883b0fc420e51618fe61e3a8afd15f1e8e08c479a515f849208f4795515d8a72152c238515b93e2265c0ef8924a2b301ac0474e91833206440d08e9096cf45645b4818916cd45660cc819117fd455e1d086d88cd71b443354c6198e6318435b8c64a2ab0fbc2e18443080519ae335854ca2a7044c0848e06a2a31a3437540cd825a054a064c0c9001e03323bfc3d10efd453e0e083bf02ba0732344c1c10786035c0e746838d121a0c2df514d8d3e1bc23e0c3a30c4e1b723bec7c10f861df20ebc1c303ad452e27791498f5a1d0a8a3c1eb03ca2462376c92f03d227ea0abc5670dd905560aa801102ad0016004800507db118405743eb83fe010c2f082e9042d025e1f6837707d5025604b800d01291c2e027840e8e13002c3858708885701e421551458dee450e86087ba88570fdc303842aa2831754206513f84020c6c116513d8bfe08b289dc2cd072944e62b18474a26f0b141935135803e05f2899c3f503fe0144014513184ba09fa39bc7f50e6d1f663f987d897e72fd45f9854ca25f178c02884108f171ee43c5474d8fea1d32896c6690d5944ae2fe911a8ea304bc1ca47118e221d42894c029014f071c05347b18fbe1ec2213c3f7084d4486301860b05411d068908740a24f192415251258c1208b2891c201045d448640087baa23f05140a58028a23b0974152511b87ee10aa88cc3f70c1610aa88bc2010c1608ba393c7e70e4d44561d483e8a2271e2439cc7df0e711f4e3f387d2a22319a4348510f8abe11c2886c6cf0dd91e163fa87848f57182c116479b90021eaa38bc7170f35442e86487bca2131eac40087f68f5f1f0c3d747ad8e2a1eb2883c7af0f861db23a7c78b0f721d3a882c3a721d1440e0e181c701e1440633e83a10db543fe12e82a0a1fb168c35450fb8d763e2287cc6b71eb143de30086a8a1eb43043fb50f3874e0f8a878c361217d43be1978389055143b61018205072943ae87383dca1d3097414250e7a17a1bda872c4570a99438e36783af0c8a1bba870c0690122003c07850dfa1a60f723b2c7fb0ec943761fc83fb0a99436e25384eea1b30b1486a50d7873a282286ac25d07560e52869d0c90ef543461d582848fcb0b0418647c7829a06fa3bfc1c302e6075a3a9c5df082503de3f9875281eb03d400b80f68e331c643bf47078e0e1f1c2d0475b8fca1d6a867c57d0ded43360968028a197070c0ec50c98ff61fe2863c779218b20043a050c390121d163e18744a18320043ff50bf874a0f8a85ec7ff10021de285dc45508dd42e630e838f0a99) (ReplayFast.packedGroup 6 0x63c0d99259035e061c93883f1086e01847758e251f3e3abc180812b0396026c01981f902ce0bec00550ef879e43ba93dceeb03963cd293ccfdf24ef0b644745271831e3f1492c91b124d71afc7e552699dc2072c7954b239dc6072c796430386020c0c7784005964600fc0029174a437118420151518806166420f4005a43601ac002912b164600fc8a8521b80d600148958b23008a00443f981a902fa06041e8921b2195499e7cd82391f5100ae731842d1cc100165918045002201ac933926924d605f40c0809507a249c40028323063600ac733927584a6397a015c47f1f8a3f3435c8fa8800b03ec01f8045005600147048e6108c2432c298853d24e711c44ff400588fe3f147108fb91f36026c1f7924d03f2017c3c187870e0a1c9c0025271964601149338a00a4df1c143c15249a4923ea2936cfc5047a3e6a935d2691646011401f926722a3022c8a6890522a2393423f8f30a29b453472680ff1c29499e0359266a4d301ac2135267884e492e9258fc508863ee2932c44b08823ef2591c06b1646109c9328091012646ac07d81a71f56397c7d48f2d0b0e10d423f8b430b2a196c7d884a123d5499603584271646024404991ab01f6069c0c78fab1cbe3eb47d48f2d0b0e0184929c5e908fe494a931c107120949860ef8928a4bf14042898980a4bb1284853525b8bd2107a92ccfad086e3ea292bce67086e398a92ace6708863982929c41f09431ffc25052519cca112c7334b23a3562c8c03584271e6639348bc8f3108fe2d042708f3d0646493e11c8f2aa49b11848aa524b886e10b47de42ed85da134a921c45b08c2118c7dc8fc72483176c20847ef8bd21fba91fcf35086e3cc28bccf33086a3cc2591c33100d6109c8d5923f22f22c8c2ca92392486196c9204b23884e2804591847f1cca161c5a5823909c239741918e6e96470cc47318fc307b612042c38b231f92196c04b5179a2f22d0440083232492094c7e884e11fc149261298fc4a48f094c7e8524586620bdc75587f51f95490e1aa8b20a48339ac73184811f9148fe0c787f323b647f68fe923d886a48ee11c8f9ca3fb08e47cd51ada3fa3e6c7318eab1c423f2402f809b00660a4c24091aca3fb48b421a8e6b1cca3e747568e231faa026c01991fca35b037405787250e5945e68d69178a4731c0404b523785b2259291ac3d1246715fc86551e78826177c73651ad88fe469e73286c31ccd45e67e186c31f89454645b914d820e04447044e6b88fe11f4735418f831e3f0c21b8fd0a17314ec26b480184a608e47cf47fb8c0a08aa3fac2d913a51fce3f98fc3085a3eea3f9c441086a3ee23f7c41f0f261e843f3c4a10fbf160429047dd9d5e10dc75547cf8e72002a0c7c44b086a3f120b5c18f02d51f36034911a8f97017c3ee422f838608ba0cec19d23cd1f0e36990b88f730fc48d647b787ae469a3dac6b122f11e0636791508eef15d48a641cf8382073a105c1f7041510061f78400880f0fbc20341d1838207420e6c1c10399087e0fc821e88430fc4210442387e2108a2e1c4470b851dbe3c0876e8ec31f0c3b047358eee1cd2390c7770e411e5e3dc87968e671ee439947678fde1d9a387c7fb0e1d0dd63fd83748a5f2004297476990021da2161c7df05851d2e3ef874a8f431f9c3d047258fea1c92382c7f30e0916863e785a08f671f342d047738f961682297c7b30a5d1d863db852e8e1f1ed429743758ee60dd2161c7610585002e387800a8e1b1c3400547058e0a002a918c5f700ce11fc20f522f8c0610928f5c06123d5475e0d98094887b10f48eb519f83fe467a8b9c20122e512a636884a8a14f019c85341578d9e055a344c57b0d111c2e1fa870aa1e70f2c879514187ea450209ac1c5026919d63688674845708041154229840208a222cc3f908b108660ff8218842f07fc10b421383fe084a10ac1ff0429089e1008226881f0fd4207461d8da61872375c6cf0dd51ba636786e88dcf1b3c37342d1840a0b42257c3fb095d08460ff821083ab070c0ea41db8386076a0e9c1c303a51bbe36786ee88230fd4208440d87ea1032191c0770645470e03b91c2a22f01ec88b512f87ea44ba871c56721c548b603080671cb948ae1c48383064d48a61b383a506d1489e0b68028a44b1cac3c1522381c200a2143c59b0c9d0a0e141837b050d488609b81b88b8700ec2e1521f80de4876301911a88530fdc214519b87020ddc8cd446b8bb611aa90dc57f0a4143661e790d88537072c06d422d80da08048b9860505320a6c116521980da46ca3acc7770eb1485e22b8474845b08b490ac313072943de30091b721ed484e30086a6a42301148d5520f8f261cbc06f5125811a003c079432384020c8c892422f840208bc0e951cb84020c743048228a36708048e547a78ff61e9a2e1c3ef0b8646ca906c609063a44b2202c3ef080919a62ec8668a41713340d8851ea41302842a6520780ea446a8e5c6092395481630486a6a407013c06651f7835a47da3edc07922551316262854c8f9316843ed87f50f9148062b184d68fc717f4196c3f706591f7614585f703f20fc424192010fba1f8c3f387770f261d5439a8423043e059406f5201890647fe30a864e8fa31fd43e851fd815e0a4c39180dd0e571fcc39551fb8fce1f728fcc1af23ef010404951c58baa47128fac00902cd)) (q (ReplayFast.packedGroup 6 0x3b3c773810719c142e61e881d294a72334537810714a53cbe92491ad100249147714a53a5223cc2475c0a101891cde7e8823d1f390bee0578187000a0bec3f981af03660c0c925802b120a017456b81cb1f4e23ac03685ff045e475454682fd05ee294c23f8fb91d563f2c095803b05b212e40b381410e6e1cf2529c34f149123ae3f981b3035e0c0c7d3890500562b5c0e5924b007e23ac0448f2f2172492c529914d8bf6477a529cfa7120a00ac56b81cb0656294c0ea92970a7614c426d851a9e5f2a342d885b30bf217ec7e4832b14a6075494b853b1e5d3e9e7d4842d1f4d3cbe52981d307020ddc1e6813505e200a405b8f2f09262bd419a8b1a9e5f0d545924a538686294a475c90500561fcc56b81cb020e492c0d981af1e5e0bdc45d848d08fe3ee47558fa91f960b6425c88eb0a3223b2797cf2f217311fc9334f2f921e233c0e9838106ee0f3447982f11dca1a7c7da4ad79e5e10b479842fb800a0bec72590b924ae398c21a8e65035e06cc8d891db1c8e397c73682f71cba0b64180923d1cd62b5a85cc06f22564a0a757cacb02ca2ac2756c06d012123ce2fd91c685f702bc1fa803f06060bec0d781ad031e4a242ea8413082205340a288f3011202dc8fe8201005123ce002928722f2072c083818f251a074c94b83d1079a1aac85c422f80da17fc11742fb860602bc01f800505f606cc8d882f71d5a1754209916f0a32476c75788f31e623a547968f2b1e7611fc18082d915af2b5c1958eef8bf64742479c5d51d5e00fc20884130ac611ac1fa81cb11e6022405b86130b6617e40148fc9026a0e040e9899a91e7072c08382f711e6074c1bb83d1079a1bbc355870321723eda757cee31dde1ad430985fb1de13ab617d81b323620bdc181923f24b2041c756808924e210dc23f92791d5d3ab617d91b1000a0c0c0d982f724b249f491f81cb1d5a074c1e983d1044e200285ccee5091a11fc47a83051f993b96474834b11f53ab6940843724d53aa6100860523aa00a4704c2cb02690bee18180af07ea00fc0029179031e4a1c08381cb0baa104c20882fb247a3f2217dc563031e06e470482fb011222ea17dc563007e024405b82fb005138262d98869151a42e40ea42fb895604d426b837907020b2c16782c706c61a4c37e83e8833b20047d6823d1f2d02be0c3800505f606740d7914d015e049445b4b3d89722cf2394c599080502be8a680af24aa1f8c01540af8606241402e8729085a11fc70f8ea91e5e026c01981cb01b61cb439887250e9602bc24981f28e5301747dc8e211e6200dc230809b039602bc39187290e561d2c06d848d03e52416773842d1dc9067617d80050fe606747048e611c9639944828e6300ca138c7568e670fe64a52756c0370bd249348de8420920b01bc89589051ccd223e2a18470833b06743f182fb0fe600144478fc31dd23ccc23f81cb168229ac27581d31fb20f44355488fa29a06743f182fb0fe6001444792451e624a140e58e0f1f924a2c9494e0f96864a5c535488f9c1e3b3c7738ee50b0e11fc2308b431676126e2af8471053714f42c7419d86060bec3f98005229a126c02e819d0082223c23f92450535223e7dc8fc51c424a149218037249a1e1c3d084a2833b001417d87f30606453424d805d033a3f0c7dd8fd11c463ab41f8847f006e493404d812b111e49ba0ced2451f723f147108f311d5600dc92691130339491623f84e31681489627184e51f99126e7078ecf1dd23bac7738ee50b0e11fc2308037249a126c538c7a10f0d0a6e7dd8fd11c463ccc14d8037244a4932448c1cb0b0e29c23f9c7f300de44ac9328fbb08863f4217dc2fb112249140d781b32362391c72f87f59cda0bdc3fa5245800a224417d8e65248a399c94ace65000a392c3f18e6309c645340928906a48b392c0228187120a398c03284e30bd210843ca87b12252479e2c38e4ca253145c35e84b123cd241621486b71cdd224617d804507ea00141819295035e06cc8d8914d05ee491423f890511222b94044929d225229ac59181cb253544a60ea853b22514a767478ee305b23bba94dce9505b23cea922d2451f514a66208840f0bbe135a923d2471f554a5618182fb000a4a5494b929908fe3b9c79881cb132d4a668a6812512094a5e2bf81d4a52b453417d9293824a242214dce231dd2026c14d52919e66138c767528f9f8a3f0c3618fa89213242467092859f86161c79851ad9f563f441208f9c9f93120423f8fc889a313443a9430380de109a17dc2fb06061f8c73184351cca06bc0d991b11c8e0bdc8a68e5f1cda0b6409288b08607011417d85d5082610442b18005250a0224037806d235a06bc0d991b10a3245348e885f90bf60c0c47981d50a7a11d432e8fcf24ef11fc45d51ada50a01b4037804505f61754208845b235a48f62fc91d0a35b49dc07f91ad035a48f293bce21086a388a894c1d303aa0e041c1853d026a44a2479c8cf091a2342181c32b05ee2c8c9349277060611fc479523da51248f493352779c423aac7e48fcb01fe120493b528d919e1234240847f11a23f24945c65b0b294a267d484351f554a1e77484351dcd0bee002928500de01b492b82fb247d4a16022812501214a0e7339251036646c472f86bf1cd94a067e28fdf1d5e11fc16c8a48a4ff321c644854ca4fb3bac21b8ee685f7) (ReplayFast.packedGroup 6 0x25ae096922323291fee14e87fa8ce345bc27191a6899312b43388134898b1324262496586be0f8a49dc4e31dc524261e483e4920b00dc23088f1893a1e7c3ce878522c24542466c06123d60a3c8f148018c1208aa3ffc2650b7d1fd609a80288fe7072c2758a728fdf46f48f547e7a44a3b9a06fc05d01bd1f76538802a80bf0a2c084805f0136118406e872b0f3a127206fc1cb01bd1f2e258803b08091e8e79a86c31e590fb601d810701360fb228bc3cb07cd12863379212845f157426a40af8abe11ba002c00500da02bc3d1419589722d1a0c6c147026900ae01b924c800b00ac0578005045e1f8c0c68e63094239ac04a80fb1cba17dc72580631c9a145c4c08421031206543c98e471cca1e848e287df1cc2195c251845f1cd1145e2fc84eb23be39ba250c18d045e1f8c7318e5d000a392c01580af214e1e4c3d0809501f639344bf81950fce39920c6c02b015e00140c6847f0942145c77044a1831a02bc002802b094211fc28bc51712fd1cc62e58404894348c43c987a108fe025407d87e70941063611787e30e6208bc3f18f9b000a02bc0158ee7190e3cc40e5851703191ec63d88a6f02ba2c223d8c16102be294228bcb4102c2057c58390b914d508be1178e5d047a399a117c00500560c0c529805d015e025407d926d22be11fc4bf81cb032a08bc7cf87ef1f3908be23f805d0f61063649d91ef03a608741e8896a805702bc0c685171cba01b488c822f0055145e002818d1c96145c05780630f961f8c731802b0bee17543aa845b012a03ec39a852123a239bc2c085f909d639ac21187ff093d1f2e92b8e6724aa10a48d88e6f0d6239b20c6c0af031a01b43d1c093007e45d2117c045012507ce1bb832e831b02bc04a80fb03e60c0c28b80050a42160494b818d08fe08bc3d1926913351e8e04a812501f61e8c56b91d108d617e479b87cb1e711e8e23f81cb13351d56022874b8baa1042117c06108fe241477080450baa47442fb84110e6a17e422d8ef11dda127c149879d01ee458410f86a508450636057851703e606342908005252e025407d83031dce3e6c798828b045e1cc67e4865b1f9d08be0e5805d0a421604117893d03123aac9058fb908be3f1c32e8fce831b02bc04a80fb03e60c0c002818d1dc63e5c7d38fa9024a11ac7d787cb1f62196c7db418d83e60c0c28b80af000a1d2c933842d08fe06347cc8f2b236247140c98730831b11fc3a583010e961d5456b91b1238a3cec17b8e95031a48da3aac193039624f485c896c8e973b9c4828ecf08fe46c48e28e8f253a0bdc0cd89648e633e8417b92371d4d07ce1818005015e145c400925924fa48fc0f9847f0c223f122f5c53d0b2507ce0e5809501f61fcc2f5805d249646c40f987a308d649b4145823d01be3f6c39787cb0f261d547ee8423043e13ac17e87f51fc107ce0e5805d2496026c06d87310e96148490585810fba06240f947f58c0248a41b3920b0d5a19c417c45eb8bd617dc7e247f39f3610dc7cf47a39c4a10dc7104517815e1e8c28b92511cca1f8c21a8e628f471fcc022879580da024a39ac5fb0c25145e05780050606063c04a80fb0fe601142ea841108b64a1c8bc812508d6145c21a8f9d1fa61f2c17d8fd48a2f072c02e8f9b250a0a2c1178fc905f717e4309422f81be127c39a87a2815f0bec28b81af036602bc7238e5f045e49d473385ff151a1fd2117ce5f04723972057c517036606bc18182fb015e00fc0028795119a03ec478847f121217fc1178a8d05ee291453581cb1d2a3cec57282d91645291617b929d15c92426030847f12123e5c59187b09213242411c9268921329ac0e983d1079a2c1c19d8b2091e33b9c7558f311f52072c93385ff045e2a3417b8fcb05b22912466c1b31d5a233423f9263249e3cb2466cee71e623ea47cd810703960c0446690b911e11e560d9924908fe1e54036889112122c8c5354909912229ac129927a9123074c1e883d3044d1e560d9819c8b870f340e945178606170c73180051c963994271851705f639342c38b4b0b2a2d0432d8e6a8b87145c18182fb000a170c1178891035a48643ca847f121249147998fd9039613ac5374909a2de2d02448c89108fe24249228f33039629aa484cecf1dd23b8c2c383db168648e459048919dce3cc47d4889103960f6c91c8a5c8b87001417d8303121203ec28b85c3035a1e5423f8061094249147998f9d03961ec6918828b241d128623f8ecf1dd23b842c384a124611e567738eab1e623cbc0e585fb151a474430984d91f963ee42d384b90d5a29b418c81d28b87170c91d8faa8b87499c9228ee304723b8228bc30305f602bc01f8187000a170c6708e4b1cce399473185e909c6019421087950f62479c89485171cc212cc35b86c31cda39bc9068e5e99c3170c18182fb000a338490c8f2f08fe2d048b79245234f13ac7ec516f9dd213847784f2f9dce3f0c7989285244a072c5a5929714dd22467e188911e613386670928f248a491a670cee304a63baa2e1c30305f602bc01f8187000a3cbc0d68ce11c96391c7268e671cba399473185eb00ce138c2c384210f221e543c287b10b8644a47304ce186060bec002926d14a6491439b4a539dc208f4775490999c2242479992451e61242608381cb12124a5c5294f2f9e5e469c72f4f2f86060bec0028f2e99c3))) (q (q (ReplayFast.packedGroup 6 0x44044e951e3874e0f8c1e489e314120e9c1f183810afa0f1c7cc86a110062014864876b0e2a47bc8f18a070aaa280c0a682f50cee1b6c1b7834323eb087418551ef8cf6281c28583430d9142de2be83c70eda0e9c3808ecb13c648e41f4833106c20f2c793c9d313822d3616086a1043a0c2c3b588051f312c3628c81ab0d561a545868ae7216e2c2634f86a116112c365868aeb169a2d2435081650cfe3c9a8f5c6a109ee1b228f3c08901f1478e87989c0a37b0a6c23a51ad829a0bd28d3c07300512b9e33d867d15cd465603480f88edb1db449251798c7a44328bac6a11fca3e623b6c18703c2448c8ad876d140d44a61a286a11f3219ec2878fe48edb1c041f48fd5079248e42be83c71382278c0ae91710eda1d148945171843a0cc43508310a2df01a479651598c7e02fc1425151941244fe2ac9100a253074406b8a00a2470e9c8ad50cd8afe1dfa85fc3a91fa93ce61e98f38a1730f1c37a90b3a186073a858c607084942ae32686f6a147200c84ad0c9220141de17c8389050141462ac867b0db5407687a86da9fcb1b247eec71510093f6e3b088089fab0f2c1f44fcb8a0a421a7e4c3cb0549130e261854c9f6f105c2794f9d9f3a1d8a7d8c6a50de93e9e350816106193e768608f989f3715e47ccc3c11f1b1a8437a4f3b8a76134a79cc0e924653cd607482a49e6317fc1144f2f8e2a1ff2796c04301251ebe3d788089e5717841094f259d0a3dec0e58f189ddb0f241ad90be9dd30f1c0e886f51dc7056434d83289dc3175c1094ecf80f2109a765c3c906be0f9a755c1a323293a9e2eb8e9580860852747c071219904be09782d0948b01cc5224e8b80ea4872398c4b90e611fee03987fa9cdf012410a4e5d8bc63972736c30d220e13ba721c04d1c8503660e580d89cd3085411590d923a9399e03b913e9ccb00640a84e63809a178417782169cc3012c2074e5f879243c272ec0510825393600784589c97116c897470b899a1c2a723c05104e1134602784d09c87175c6ffc2e7042d35262e7921a88ab115430e490f858a0ca2391c5fd240d00ce3918033215523662eb86128eaf17f430940338eae3f942eb80331bfe08ec80e878f8bfe184a3abc033048e37fa399c07b22551c8e01982551bfd09e6305822a81bf17bc02d802d08fa043420f878f010d017e17182788067017c01f80331a9241440d98093012a46ac02a806f00da01a407d8f25212a40747458f8d0bee0a2c118823d08fe3f9485580df0bae1ccc3978613042a1d5c3c985f904ea087c21182a302c22562382c1b30125017e0198d4920a206cc02f804522e1017e721811311b23c9483b83ef006e11844878e8b01360174382806f00da425480e842d08fe017a382c8d91e4a390c0198d4920a206cc8fb80931d96010c0958fe503ee09b438287230161243e0198d4920a206cc46c8f2500d247dc0498f8d1d96010c0c4890f1fc9236601991ab008623647f24d4d835245626a5c11d012135266a482451fc935266a48d4d1a962c8411c901c9c1f010c0484d4984a642aa670c069023a06a40474b4b808646aa536c5e1042d297616283cf065100ce019806f14ba3f940218a6d042e2c8e2d1911a94db00cc0378a6d215629747f280431646024a5a1c3ab21d12c8e129823d20a240741ae87aa94db1f8c0194587817e11ca019ca6d212a428c21a8d4b1a9a29747f28b21203a010c0198e8b00d2024c2c3823920a1161e84a90a3034e3c942718a048067352c6a68a5d1fca2c8480e9095006603ec851847f1f1a161c92e4b21808601b41384ae58bae0852536d0ab14ba3f9485186bd21661b0c1f5905094bb00cc52e811d040e0a0c721826d16422b945364b2180d24874895865e94bb2974536c8d91e49297674590a31f1a29b48558b21164610d452e4b238b0e072c0ac8e0e964311fc52e4a6d806603ec745805d21463e342c381cb02b2112c929909500de383c2408a6c95cb428c84a84e3086a2a8a06cc05d0e561cec8fa80d895af157426a894d8a76163a487d077040e390c141847304da11844a644ff834e46a2019c4ff0065101625a840491ff01ac04844ff80d635346a588d91fca010c538905104a608e427f48d9849208c412290ab203a470c82840338066390c01f88d914a6425213cc279042123de24488a491b323648518f251d16243c7c648d98066390c01f881580d20242019d0a300662054745481d80860a0a40ac06901520244022804320ee3f94141826d088223640878f8c89ff42ac138901c85ff072c45542718bfe175c134d1d50456085c86c8214815b178c10b4033812a03f406780a91e4a428c0198ecb008206b47c6905107b6072c27f88cb015a0e9c1f1813f87060a12056c0fd1e4a3e340e583db119604fc7f280cf1a9202b4138826905fe43c410842ff87660f2c1e488c711920a3c17f87750de513fe0e99297079a23dc48084ff11fd04fe07e80cf0152081c1368283015b235c2e188c48067061c07e809b1e4a0174054812b0066488409f8fe5050607dc1368815015a1c9c386413f9e4a04ac851804307d60244859806f096e425409f83f109c620743e74a738bc60852538c06b034e0232537c043042129b690e90b094bb1f8c84a4a5380de0242487c10708fe138c4874479808a0242239c4730a6a11e2528c63f0cbd291614e86052245) (ReplayFast.packedGroup 6 0x15941d68780a2d307bc8b4421385d2084a316c62d0c6e16fa942c20304020a7a940c1ed113d49ee13182a48c6b0fd41fc846e8c5718d431585bea4571a1434585bea43715bc3b691430b111a5e2d785a30d2d482e1e8817303a547be1e8817903a545e60e787418e8216228b4c1e5132941d621684451b853e7622284431bf11b7e6ed844f20e90a9e2ac86810dbe45a41534f8d8c321162153c4a709fa12fa151c2a707060a8a3e0c5530f8139b631d846e969f15dc8bc4b0da4560a823d8c6f51fba0d2c90547638d3e49721a3c76313e20d1c15a89ac8ec7265c1a387b10ec62d3c1d483a50e0239b41af8b0d0b292d2633e867f169139b64cb83471cda1ec25a7c7b1169e0d841a389971cdb48e43b14b4f868e265c3d887630e02259491c85950662274c73689e28ec749ec3b183a51412281c2b891ef0fee43041e3921a8ec749ec4d6876307960aac4e04b0b8c1208a23b1c96507c643c419889d3073e1d8c5a78b0b0cfa15f416082091f3a0b723b1c9e325020e7c1df82c10ec6082416e47639f1a1d8a941c55522014a0633e8a08a4f726b41d4896503821bf404b8fd507d20d841d989d31382278c1cf857d24f549f65228126a4f7096c3ba52798082024293ac3a90dfe3b2a938c3a90dfe0fa2935c57d078e1a9493543e7874a0d841f3526f80e6089a936d2590ff9433e1e390ce9f1b43047c65267874628228b8c5dd04293b361e590f08eeb1a8416087750de9260609d8ecc8f63265c933923906621c042ca84f70afa0f1c3d883a9074a274c5028a090cfa1a7c4bfc6c91fba1bd23d8c9970afa0f1c7ea83e90792278c4bf87b114022704350864d22e2463c37c497f8afa0f1c4bf898112aa1a8406b864d24d7059437c90c303a1449e0679126a4d317741095267924a0784503526586c2025a7c6c56f1f19498e2ad87c0a4bb129c27d84eea4b31ea425f52578442466292ac6390c5f18bc2df524f811604a2926c3bb241f15d490752498d3e491e1dd86f4868f0d1c4cb496587922592911c7af09dd4886860876d8ade3e621a3c76d068e27c23d2c4a709f61a7c25f87a50de948362bb90c122f30f1c907515b8abe163a3b3c0bb248d0d1e3b3876d22b648341a3922122f2274c33e9237141145e69068677075645e491192491411488e1aa83ab029a0bd415f82c52445488633b83b9038214645028a030aee129c33d8a0921c627fc2ab869f0dea200c387845314010f663fd832a868f1db4906915b068e274c1d5922109ee14645028a0307b20f6c8bc8a090ab21b6c92687fca48f02d4014522187721db48ad920d03c622dc1a389d3249e28041d5917921ae0eac8bc8a09248e280c2ac86db0fee430491086f71f3214dc29c864d13c643644e0524f8af62802228c2c505e90d1e0f1876d241a456c1a388b70772114482bc3af22f1408629e847488a328245018399248d0d1e16981e3116e1db49068767038212c41a384f7140a15dc253834b249e0ebc50486952042156489f905713fe1fdc3fe858d017e14bc3d4845109760ff4238524f940a129c2bb81c122f240844ff82b1017e18fc87489c09cdb0b04736524d8e2a1a7c36450218aae13dc504913f0fee1ff429787a908bb117425d43478ece1db4906834709620b4c91b869520424112912c5db0825488e92689e28ecf1db4906876d22b6488c0f18767249e0dbc912854f0aba280c92a85611411495633d86db24a71fdc86092298afa3e62912c2c113a622dc1b78331244a0b044e983ab06de45e4504922909ee14645028a030d4619ec928c5590d923cbc36d5229877e48842c788050a761a843b58715140a0594188823d0d961b1c27d867709ae280a912c3ab077e05340d881ad140645e491092291412200c4ff855b0cf64892927c767066249361df857d0d423e64402876b061a059450252498cf6280a736c3bf09ee14645028a030aee059435184a71cd948a605f8128a4471db44f851798ac245e2891c5df0821380e03982a48ecf1db44f8876703c622da3b3c76d241a1d9c89189f1075e0eac1cb83b91412274c33e9229248e280c34a9223227e1fdc860824904aa49242c681b31c05492630783af14120eac4e9867d0afa1bdc37a86490d6e197c13d8fd6a48f157428c92210b1e200c29e90c90db61b642ad861f13fe02fc23a52299412274c33e83312452280c28c855d2442281440287150d3e1b1a914ca0913a619f4198913f0ffa1c54366902189f628123b3c76d241a0cc48ad92290a6e14e42a7855d0ac227c486b89e3140628241ae89d30d2a1a0436d87fd0ece0ac44e0825d079e0e5415f831305ba0a841248231202e196c81052298eda48348ad922913e1490e2558134a47f0884073829ea4530ee44f1835d22f248a412e923b856227028bcc6fb22f148de37d8594a453274c1cc8a090cfa488c28c915913fe48842ad901ca44b432436d52239412274c33e8331140644fc3fb87fd21821c5491084f70d921a7c50252218b1e15a490dca05241f1a7c37a520d93e2079c50351fd8fee44028f1c57b01ae074285bc27f0bba085a793c3a71fa91db62be83c70eda0e9c85b8ecb07d2025c1e5833106c23c9c4f150b78dfa42dc3b691e306be0d844f191fd1411478e8f18a08a41719fc36451e3a3c60e9c1f183c913c647f62be8f991006432450391ef8aaa)) (q (ReplayFast.packedGroup 6 0x470c32b8599120a11f460d92bf1885166667c8c0f1866062c06f42139c86016c0e381c522661e343908087047616648e191b3042630cc3dc8d008b33061c0e281c3180e062c0be8c2a8427016c3c68721010e470c478847d0cae4aec60d415380b6071c0e29133005a332411d8ca304261c743cf808702a61e1c39388db17ba1fec66d840188fa12720a9c187038e07148998cc9038610042588153181605f40c58c2e84271e14392840311b616645ee841f0ff611f466d4059805a046430e929f256e49cc2e8826704da016438e871b0e3e1e148b087a104a20f9432b81c7038a44cc439804d1aa2127423e8ccd19d2304410987311a2d354667c8c1b19b61cc41098d5087cb152c2a085390a8e49fc63f805b251a470c8d98c270f72326a02cd29f256e49cc1f2805b00b2015c6558c372386094466643e584da00b408c929f256e49cc043823b04a20f946558c87199a470c7218c37031630421f2c2b5055609441368119253e4adc939861d038a071c951849d0f3a458420f85ef07ca44cc32b8c94a5470ad41558251047609b40e281c708fa11fc1f2913318f63254951829d17ad0f96136929f256e49cc30e854b0a7211c432b83e51837325466d8e4318350f961c7837d070a062c4e189f30cba195c1f282a12386310a939cbbb170a342c96184390a96071429c81c7048e32348999272a58707140e3846119e244cc960c24719194ade88c92b6a57f015c0c580870e3a02ce39280b2a57b0d1c5d24b978cba2e5a95dc18b18854ae61368a9ca56f44ac94f8b85047632ca669c25119a54ad6016803117694ace1be838507c54ac6123825118fd00be017802d17514abe5bf843116f54a7e94f81c5038e4abc899844f08862dea957d29f089e4a6a952c5b50c8d4a7e12a92a5171a4a7c5bd8b5f0056118408987870f4212742408b630252440a466c09b01fa120c46652a58c3a19645cb529f838a071c899929b84922dba210c05b0841054e0e2804d02a54a5630b9176a5170c743545287841a09fa8cbc1c5038e16ec8cb51e188c2211a8ddd1d119af07140e391ba978f16b4323482f8c3a1f0e2e886128c3b20bc1be838f050a152c29c87c3177e2f1c23b8cf50c3a2e24021928719ae343c230842d1539335e3e1882f178e33d453f912b088634ba53fc1c3068e31a230ec7c306fa0e3c142882f0026005430e82551a5d18761238c910bae152c1c783850476094465b8cd70bfe08ac53f85bf0c3a1fec8f04bc780a201146488a87848e2e2246dc09b01fa02c23e1c37d071e0a1441787c325162a1c139854b0a722f1c23a84630226236a5e3ca8704e601140208bc7253e303c62c810f115a022c48d8231048a09240c48ca7199233c48e18c32978f14e42a5804508ee4a6a543cb5f008a010c0209287175209245dd85f9151a2e7c5d48bb506fa14e41c58547178e0be426d8a86a5174a543e192ad04aa2eec2fc8bbb105e004c00a837d071e0a141c2823b048e09445d68ba9254a08ac2eb928aa55b071c0e180f9053a08ec5d6529588c6152c29c8475021609cc03f837d071e0a1446dc12911b54a2e2da91e094ff0e2c2a391b3255d1f0e4178013002a0df41c782850a9615041c285390a8e1f0c53f82a1252a091c12a825125164a961c5854717522eec5d885d70bfe46cc958528b8a72152c41785410a8e1f0c1c7838514fe0a8494a824704aa0944956847706fa0a1494592a4a56316fc957c2130ce94ab600980150716151c0288c8d255e31fa94ac38f070a29fc15085390a82152c2a387c3105e004c00a838b255a4a541fe929f049209145c28b77255f17fc2ea91b30b7e2a3433a5295a55a2d7c139837d071e0a142a5853908ee4a545bd52ad86fa0e3c142882f0a9614e4022804308ee4a1c94589ae950f12e416d8a86a53f4a7c028804516dd4a7e5bd804319054a760e281c3030e067c0c58c7f184e0c6c0bd4a7fa53a29fc94f92a2a55715c48bc52a9809e300a951cb6f251a095411585ff19194a7e53f929d251a091c124822b0bfe2e1253fd29d14fe2ea4124823117764a845d64a7f8a72152c417804508ee0df41c78285253a4a8c943804514fe4a7c6414a7f808a09241188a7f08ca33c49508ca6a5473254124823125454a9e07c8bf2a53b0df41c782850a96071429c81c7226611dc94e8cf925362f0a952c273135d4a8e65d8d33254317fc115529d8a72152c0e381c5226611dc417804306fa0e3c142929d16be08ec5d6822b0bfe09545dd529d84e64a7494fc46514ff29fc3268aa4a53b2dec11d8ca7045617fc12a8cf0a53709cc94ac465135d4a1e94a9287177d4a56136827319214a4e949828f051632ea949c54b0a8214e42a38bd9051a2fca948c1c7038603e2439c1c5038e4a42417c87306fa0e3c14281c5038e20bc137827317524a4610a81ff0b5200a2417c37d071e0a14417528f87720f72417c1c5038e20b44178028a51b4a34118824716e54a3663d823b16dd4a269448249047a31ea944cc8d046232ca439c1c5038e2efc439802903fe3244136837d071e0a14416487386fa0e3c1428873196e4a241188c90a51316a410a4873838a071c10080290b5221cc5df9289042a3242944c26d105d21ce94485390a960fd423b826f10e64a2e231845f17694a262d4928904e620ba944c21517514a1e1378ba88f03) (q (ReplayFast.packedGroup 6 0x32da466c2e709ad226e66b911a9113070c43fc9f524c2266a43ec57d039d1876034861c90f701cc07c487584763312439c23b197521ae86383dc90d304a407a48199032120423f8d12905f21a444481e71135206e41d881f03da216213cc07b04f120662a585410a72151c5f9847d17c91f7612a8c648f9f319411e8c508f3308ec12a8cb28e5315f491490c3229d084e017800d04262d8c039872906fa0e3c3cc828515ca4a323cccb970e5300bc1098b6300e61c6e5b9823d17090bfe3e78140842700bc109807716d2033c07e81c3023e0bfc5b543eda55e2e12109c0cf071e0e145b9829f051603f408f88ae8217120c56540fd81fa00bc08a810f020a2d7c0348b9a81fb00bc5d280fd02162f4c0348b6a840f0d1c059c207016610c42238d06840f33a4678843b19d902ce0598d0a82a716a42d58028816710bc690402f805e02cc10085b90e360fb40a98437088633a20a9c3ed0e3602cc0a9860504560a2410381130c9200bc10085b904361ca467482130bd2018404d847f23c91ca60e381c501660804394802902a61fec10381130a9614e401785b908e2118409288188e530fb438d861d016600bc10085b902a6195c3fd82070226010c394846100561e1c3d0849d04922f5c23f8c8687db1c6c30e80b3005e08042dc81530cae1fec10381c5038e0fdc014804300821ca401587870e4e09245eb8c0307da3132394c043105d1c6e30e80b30a9614e401782010b7211c40a986570ff6081c1c781c506fa071c67884610e360fdc014804304fe323413689ae8e372fb42dc8cf11a1610b423f8b3a840f054c30e82070cae2eea103c0b302a61fec5cd8109005e08040e281c7040e010c01483f7177211fc092881a840f09245d44153805e02cc10085b9038a071c103804300520fdc38d872908c2054c426472987ee1ca4426471b8a9614e42388846840f00bc059871b040e08042dc838f06fa09fc88c854b0a7211c43ee8aa5105e11843cc482f99e2092464147dd82a61ca42308a9d085a110c685472999d211f467c420784ce081c143c04310e5081e10085b9050e081c2218bbb04da3232103c2010e52446410347298b720a1c3948799975209245dd4729822609b42308c8d192a1f742004287850e2ed238fc47d000f1184003471b816617fc41742a782760a9a1f2cc4d048a3152103c54b0a8214e42a38bb904da49fa059c20701664a242a585410a72151c89583e48b7307140e383f5008a00a21f2ccab046249fa103c0b30e360e141c783e5053e152c103837d016609fc017861d0a721c7c2dc84710e52118495c811318f648b45eb85f708fe026c14591e48b730e141c7829f0e3e07140e3804519ae00a42dc887b0caa4a4a38fc1c5038e10b4394804500521c7c32b929310d621fc1368e6a8e53320c5f08ca704da11fc1458a808e3f0df41c58437086a48946468d21099613341368d3718260be416d886c8e372eb41188ba88b33176c0228410840f081c1f2c38f016618741c2929107ca0a82143c26d1905081e1c780b30c3a152c29c83f508e20e1414f8207050e4a4c1f2c65725110a1e43e888108c211fc5f04207975a2e6c23f828b110102ce0e381c52266152c29c847103fe00bc0218029016618740e18207176a10b495e4207838e07140ff80430052335c89985dd23c2329c11e861319e102ce1fb8bb923c233a202cc1ff008600a2017c207005e016494f92b724e6187414383e50b3211845dc80b302a51666674847d0cae33e21f2c207005e0a1c94f92b724e618742a581c50a8214e42a381c72266195c1f2847d0e35054e0a98bb8805f07140e3802f22664ad2143c207256e0a1c5dc84390232187494f92730b3217bc32b8bc28b33016c20f823b048e09443cc8bad17522ec43908e432386021c5cf818b17450a1e1038059253e4adc939861d08c20a1c67484390cae08ec1238251194e320c6648e4323861662143c207253e4adc939861d071e07141be81c7226609fc143471b848e3252143c1c7038a44cc2a585410a72151c1f2865d038e07148998439153e09b464f4207a53e4adc9398b970c39016630e929f256e49cc0e281c700b22d7c1038b6f22662dec32b8286800f10b401b849d120a1e7c003872501610a1e5bf842d006e044c0e381c3171a11f42f788cd08022d8c3cf879d01f21e143ec8289050e100a103c05916be4adc5bf929f24e618741c7837d040e09b413f8245251a2ddc8e191b316d22e4c2758657155211f45c64059a56e152c0e285410a72151c0e3805908721114674913307cb091c93f40598232187494f92b724e607140e380591772016c1238ba922664ad45da865711e2054e23e8bc2816711fc9568b9a80b30164059837d071e081c13f89ac816701640168119253e4adc939854b071e07141be85410a72151c0e380b304fe49fc02d8251251a4ac41f28201238646cc3cc8c2719361c84275808710ea2a9c94e802925524572059c05902324a7c95b9273016600b411d8251195633348e18e43186e4afc60840b380b200b408c815301661e42109ccf904262f820a9c05902324a7c95b92730c3a09440a942138ff6329a0a9c05b038e0714899802d02a6084c38d871f214e107c3948ca68e3f11f423f86570a960e3c2a083850a72151c0e381c305424a9a38dce4300b6071c0e29133005a) (ReplayFast.packedGroup 6 0x452c0e64ac987062aa61bb8280954b15dc0af81cc94ff1bf488a4a498afe1c042c949158b12450c37a48cf89f2436a442c17307a20c9243ad0cb068d21ce15082a5013a469a434c39d20a10dc61c18377062318fc142427d809209f410c430f86220dc4187472d8bba09ec10a472580d604b40d1818080f707140e3807a88930784460443f887e1124674462f801a446a2cfc07101f103f60348a48813700748bf407d83ce246203dc1ff009200a202cc61d005b01f402c879901361fcc017807b00fa016404d87f3005e03f43cc807300ee0e3c1c282551a1630f45f6859f005a233c1528d331a760a3c552459f88fe342a04dc2552581016603e805904262e143f9929a805b185c03e838b0a8e1e6430280fd1cce09541238d0b17da30f464683f100b604042ee87f3005e2eec00e800d005a026c8bb8217042a0b9c1748267182619d409591cb05120374396872f0e4a1c243c988db0b3e221422d912f19e103f612a8cd280fb01f42e8873480fb01f402c89150fe6084c017807700f201c432b88730c5e03f411d8caa8c5f08ec5ec40fd805e01c41c28077071e0a7c07e84832526047c471407d922a1fcc0178059071e0e140e1862f0bfa17fc2fc807d054221a2317c9150fe600bc0068ae50ba2085c00e805904260e141c5862f065229fc32e887494ff0e3c1c280730452195c152462f83fe17441c5854705d219d431747f380921fca48ac059172e091c32e8c9e919f0e3c1c291cb1c0646ca464c47f16810f9608384810396233a143c3e5050e2e12417c04702412066308834687cb0f94659823519190f96121824f18f50a1e5b9823716dd081e685843319e1042e0d1808c80b30f9402c838f070a070c103828700d201b414f88190112042c6178bdd194604140e5828b118d042e1438819011201641c58385040e01b4192806907ca0df41f1810b105e070c0e5810711960cec464482f84722f6240cc385050e01a4036806f001a0f9402c837d07c6222404a81250fe64a2432b88188fe7177413e8214850f00bc01f828707ca0e1402c837d07c607142a08539038e070c3f9802904024a240488a490cba195c2c9912b103220ba3f9c3e503860fdc1a387f310ae105c42647f380b21fcc666420787ca07140e3806b005e00fc1438915251208042dc802907ee46a40e181a9040d2456035802f007e054c66b861287cb2454628806d00b200bc14383e4922b016411c8c548fe7152c2a085390a8e00bc122828724fd042e11c8c2a80b3070c48a81b30fe6016410091b30b72042c88c80b3068e3182085c5d10f1d016608587e30fe6042c1fb80592511042e3f9810b2206292608e802e82171fcc48a8a490ba2069c0d9838f070a0e2c0e18735065e2aa404591bb0cae0a7c0858ac918a232ac6578a7f194d2aa65b18090949324543e781b30fe607140e381c316ee0d1c0599133000a292421a8aca8fe724540d381b3038601a4036806f0fe61f3c1a38aa9187610d461b4aa9922a06cc0d3806900da01bc3f98089001a06b429c854701662aa491283eb09ad2dde0e18c51196632ac657843b068d1fce1c783850716070c2e886570e6a0aa4197810b159231446608bd9195632ec24187f295932b245f28d1b1a26341c149830909ca2aca564c5410a9614e42a381c3159235546368bf3061213ac0e58a569593070c5438be917f2138c1848ab30c9a2c62543c29309063abc51d410b871e0e141548c3b179e30ac61b8c4318921384149810a922b0e3c1c285390a8e24545bb806900da01bc035829f18562f3c61b823d04620a2c61e8c270cae3a9c72183eb18862a1c5ff8c4709b6120c61984b915912dde017803f01250a1e13e8286922b24545b4c00d16c700fc0174b5fa312227a0a9c1c5038e054a554cb6303862aa45b48b5f149232aa5b4cbed046e2f625b1c5410a9614e42a381c324fe2f5c6268b5f88fe072c08388ce9597348411b8cae9553314411b8c64922b24540ac837d070a0e2c049806d2512174439a832f0cba0fa41b44aa788fe1fca552c4eb159524562ee891504292a1e31f8754922b09f448a802e94ff10bc1a34a499a1608dc643489b871e0df40e380c50192012414048858866107a424c03f012118760e18c69068e2a945f8861d1a1e11fc53f8a87109232441be838b038610dc21a8d2f1a4a46c48e28d4505f2305c16d8a49110a072c2dc806b18811876543861d177e012c53f806f113529fe55288490c3a2efc1c7837d0502049c53f4a879092324430e8bbf0a9614e42378a87071e0df40e3803f0502032a552c849192218745df838f06fa0a0453f811d150d29fe2a58539038e0324061804b08dd212653f8849171210e42278d0f1a5e175c3ab4849909218745df804906fa0e2c0378d0f086e10b421a8d2f19ea34942eb8ae50eaa47148df8217017e475c17a48498c3a2efc02481ff038a071c899802907ee33d42168d0e8c3b02a44248bf1154a187411d8b88954b32dc039802e8c3b21245f880a90c3901660e281c700b121265528b891092120423f8d41243e343a424caa51712152c29c80a908ea21240378d0f154e33d40378d0f038631a41a38755086e34ba553c461085a2cea424caa51712152c29c80a908ea212467a84611415212642485b8954b03fc06780a900fe2a94017812300f649dc6874aa58476))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4a94ec63d21fa1ba2771c3c71dc543ae1dd90ea895b12b433a529b895a04d2949d0c5218230f2948c39923c10a461608290a503169432a5277807e0312939c161198949861658328a4bf0f3492bc3a707d10a463508290a3c30eec8f052518c761b9a916c779244f4304907521f8bfa16fa8ffc379065147961e68a7ea3c30d2c1ee51dd89ee13628e5c37b07c546fe0b991dc998b0f04352919116e522169058173198a22128ddc221053d469e1658394a33f19243bb518d850245fe0248b9aa2bb010c10b514ba18a4304621838918791d9687a920e85bb1d9416e5143876a0f7261ec3c718792ee61df8bb8a24f168c3495125a14648a2056c051015944562e98692a207004400c808ca1fb0a1414090db809229b286ac0210026031270dc049008e0bc2064c0c91c3542e61e58a7ea1673e6c855c6a11fc941560668e32a08b1aac82c40238046005406150218afa0f1c0e64fb1875a1a342b286ee90fb0f1c43e40d1856e03427a0ce3300860bc2771c3dd218e326a757c3a523013aae29384ee9cef175c2e982f68fe301b489e476f8ede1fc2733c20304020a82720d0cf078e15f48594e3385e2349410a4e0380d246120bcc17902ee00a26c6cd4500ee0a7a6aacd551c661afc7204d558d6a1ac47174bc38da22f0a6a8c04700920bda6a4c6a113d93516152829f1a8318148ea4d3b801a03ca068c0d1136d34de2878b5a9a671ebc2764d2f9a4a39bc1784c438afa0f1c86290c11885349617885e105e9250e2bb84fd1285300e17985dd180534861d190509a27202437c41cf878e073a683c5670c761bba680c8090e8a2a923b4c07102f50a461de90c10ed20a443b84cf580964672678c56308dd33b635184a709f605942774ce98c121aa2669c3cd21e133166628328999336cc6d1824d1b75329e2a2853709a92b2e2bb8aca984f29c466d806d065d2db6034806d053d2ad60ba925694830aec66442df87560b7c67846518756083465740d18576194406883cb07a6299c1e78b030d42309c5d2495d84a2095411d8fee81a333d432883c9079a03441b082b3156a2904394895c81a319441e48b6d079a03425b6c651079227b432883cd0212334c6534943894e2b2a328c2bb0ca227ea3eecdf9049236c2328cd211a020d6c1b08ce919da097407d86510c0a08942ff918d1a0e033c3ee808116d62db23eecd13128519461d58ced1a020fa41ad8ce9040209748ea8bf1003a01b4328865b0fba2daa690cced19d234040e1835b06c2097407d8d17044a17fc6838b6d010224ba5b6cb6d1b32435412482df1b19341e1d58cdb1a0d345e7338be103a5344e1e3887d0e8a202491489ec99d30eac1f48ce919da097414f90ff075603ec32c865b16860a048c281ff003a1f3c3284ca3878e328a687cdbf047a37e2683d287011933a6680836119da097414f80ed038643fc1d583e904ba03ec32c8b4301aa336c6744d01a1e633b267cc2c5064933d615d89fa99e309dc1ca4ced8566272a674c11916d9336e01f808c96172de41298b8681a32c2c93782b3156a0d0c35080d11ced334e3508ba4999b0e2413f4cc985662af2662c60900e608aa660c5fb0d5103be00780ee994f329c52044af895e1532623c577078e2dcc0b28c4699770f149074ca7843a329a65bc069224932ce0358180995f00fc13f4ca384ba0a7c87f80cf0c92328c43e4cab854a0a7c3028bf380da4752328c20f0ca2194c5f98bac994f0d0c7a04bf38da22fca651d0c3219d083e31c820e993f05741864c9b8afa453a64ac3b5067a0f72648c1610d4a0c3a646c39d0db5321e3578c788de709741d6863d0dde0ba4140429185221bca641c3cf054931ee0a682f698ef18fc14141578c76055a636c579215531a630886ca98c301a403881b698ab06ac0eb4c498772073a5ddcbbb1015311e86181cc98872ddc77181cc988308145fc4c3da19e449c43e4c3b8a6240825b7cb6f177530ce0b8922691ff05b49214373837e23fc0dc429186e60a441854c2f838a0b1c86a4c1181da3042615c67b0a1e4942613c0d31661306e1069186982f432c04e8bdc98271a4417a47ff87120dec1c787fe982303ac0144c0f8b5616a41c4837b04c60bd4179804d180f050c0144c0385e60bd4026821497ff156c5084bf9858e00a25f9c3ab21aa43b416485be97e30a845f082a48fff43b43ff839497db0ee41da8a5897d301245724be580e646ca5f0c07323a92f0e1648394959b169c87e40d587562f0a068c0d1159a034c52040d181a2035453a486b90d6453a5eec1d7219601c40794bd9803e06025ebc66f0b7d2f4e0368226839f034c2bd81ce979f31dc86c4bc385022efe16f839497771c641ee4bb982ca15dc0e64bb58a8611ba107c3ab041e2ec612e8280975b194432985be920b10b448248cf8ad6233a224c1dd08910a9e1d082a6975307bc940443f887e4aba5d2c57d2171037e21c80de806b00d46a44405807610125d1c51124bd0b0e0fe82c296ef15f45bb4b7387822dca398c03b0e612e7e0358eaa9737175c10b405f8092017a3dcc0650f712e5e1e692329727120c2f7828f23fd2e3682a86b10d721adc822427d8bba09f2539c05114e52e26028919e970b15fc28c859096f744bc235827e96ef0f1c37a4b738aea3ec25b7c57d218a43040e683050de92d8e2b785889597) (ReplayFast.packedGroup 6 0x87a557d21f088a2e1c0378b23243e11145c3806f0086024c1fb86d30a921b441c9853f070e14dc1c681ff26061fe42df8d3d0c06110469191ab036630fc1948cd5060a2aba90fc1ff0bae487a9b1d1b5065d4c0e36986d107ee4c0a9b0c6050da611fc32a829d16c94d7e3689204a6bb1b4430386a6a6b71ac401953599a321ac468e52ad8da21b3c17492aca6af180c68653558872343290fc6d30da20fdc90f53538da615241c9853f0a6e340c67583f70ff14d4643a8c5a88cb1194201534f8d3e2aca660c6d119814d36225844319dd3346668843b199d4d2e2678690a693340c35c8ccaa68f235c95b88c0a68b01f449789a103be27ea9a1cce526654d0621b844319d54cce9998cd0a67f4cfc218843b19dd4cfe684844719d52abe65a8391070e0a8469a828d155d2ac62408ab0955f33541bf838707c6319c1ed8aaea67b163c357533b8da21a9a99cc5a30d4d4cde3008654a66b1b4c36881ff07ea178c2df4ce58d861adc67253338d7234aa992c3a92649388e1378e229c1f01b4707533180ca13ac2114001885a117c2e3841f0002100a447c563111e136a417c041105d344e2be83c50d1219343a28d1296c70eec2aa8b62a65f18fc330532d83ae0d1a8a1c33f22851a0e2bf83cd03ad19b60c684ab004a009c26d81350bc21a0c336474f8b9e1d3a2e6c0390b9a082a86dc2e921b547a6035804123d14cae1ed8f6aa2fb17dc8be4849a60a21223a7c74f080d4ca6036822aa64f05741df81cca64b1bfc3755273858249ca5b1c39d16c624543de87c521921c6464686b507b946b6162835d23594c8e3f68c8ca6430e9c4b2531f87521bf40ab531d8bfa1092318c8bb091a22da22ac63108a94c6e2b585010b1149b689f868124d94c661e381d0a62f1a7c2795315878a24528dfc35f237d33b62bb8ceca2a7046c8a9530983be4c22771c3bf1dc523fe0a288fe97ff15545ff4c6d878a31b25c2c55d170912b616784aca6270e3c02c861f06fa0a12774c57d1dd121ce73388728f4b15d43d2477587821dd2478c42d11e125ae038896a82d70fbc0b547b187761ec28a2c56f228a1622806cdcf088637aa268c2f309a20bc2738d00d1ce20a34743531187461b6a987c37706514b6e96d883aa61b005c00680caa6171334678530987722a92983c3d50729358608c81131ac101e603c911aa60b005c00680c2a607182c2df4d6f821204646b75301821204646b952ff8ade491a8fac1ff23e9306e1d5828118360a1297ec55514114bee24b92f9893227fa224c58108910636255818c89530b2425452f78c7a3ec2585cb0b04a2095466a51f584060a02343d1f505761a1a97ac5dd0c8d4bce72e847285730ae415d89aa85730ae4978c2af137d4bbe9378801121d4bb62ea8412a5d71a8c78d52e98aa6154450644498b2e11242c0859711551126224889ea5c31a844f552d78a02142c53c4dbb875a48ac37749158ade24524aec11b25ad12be4ae84af047a094c6d944af92ba36ec11c8dc4858f0b1c25752a58b4e4a92257c38d059212ba347c4d509ae1a3c20842e785ce4b82973c0bd00514b8689792e0831b0b1c0c647c786ba1f1a972c5dd1d292f1e2d18bc6a5c7252c1558952a5c30ba426d44c7a25e131a462c5550aa6284a343c8c5056a47d2254c6870951053e0a6814f01194b7e53984c789aa0bbc26944c3898e130a96ec3ab05e94b6e0f38826a53705bc94d52d98aaa154451052c9870204d2603c047180d41de1d5907680fb01f4964899500fb07b403e52c983c2248a8c9c5db08193eb61c0837705f13e7e16382f8945328a49644cc987360e744dc410d99920432703c51323251fd60d681a70fe9332607f81031ac91d060378e0e821b381c0868d6e839b15c43a081cc977f010c40a42e385c62efa125c24b1f5a3e7c11b824f19913eb61258257048233227cfcda504863e5a125cf9f1f5a08cc1258cc89f5b3fbc11a8dc49f3f3eb47cf823f1b552ea62c08ba90dda22d296bc1130232359296ac2c7028604d2969c5d70e694b46038807319f1235e8b488b503ce22aa46ac8d511ad2fe68768bf907294b3e03781269e930a3c1458f4891af235c53e82b711bd4036147828b2019235615d88d4a59b16bc2d18690a597184436648cb91960aec96548cb918e0ac446552cb856628d2964ca35055628aa86fc869073a437a8faca2b056e232a8bcc3bd23e928a615882b5145134962b883b922f1304e6928c1291ab0ac415a88d4a58f144c36552c58ad613b25ecc01717b1235e15982ab11ad30f686090c504ba0f3c61e4ee38aee05940e84eab83be3b8a5a6ceab22010cd619a8b4ca58729cc93491a308e5327e1df8c9ea55b17843494b5da55a2d7457c52ad8cfa4ab2077c06901de023a960cb89043217742374d3b801e34ea95fc1a703ad4af6007800d01e1440e8818cb2a577010c0464bd7a1ba2f5c2a652b9844e2f4c03b81b485230a448fe52b793f6078c4d052b59fba1b2a958c35f012d4abe19a83c51699452e1e7914aa55b19ec57b46e99e7e3cac93486e88a570e7436e429187424304148852b1f311fe630387f899374ab464d4c9f8e861dac64f52ad8e861dac3508c9f85820cdc64f51b78b5e46da680c3c71a02483a954c3af07294a9e35184fb0d914a8e00f801901e54a7e205805296bb19fc5ae466d8cda)) (q (ReplayFast.packedGroup 6 0x470c2ff8be5188a49546ab84eb112d095e04d8055003e171c22f8621171e016c01884030f061e348b0872104ae0464128823b010e337465e8e43238630740c58c4484af2e3c69a85e904ae090c2108cdd197a1a7c5e88d568c43015422f861f0136232c32f801f07220dfc7538b3b08fe2fd4142859b8086107608e9186829f047466d409b9196015404d847d003e1b4c36886cf03fe053c2ee8647083a224c92a441d80aa11f43f988cb0da61b3c2ee864704ce10742cd846104a6095411e8bb316c22ebc1f5860917921ac45e5459b88fa232c00f8b3a883b2ef40898006829f232c02a865f013711f42f7801f0da60e44368838703fe175c3f085bf0136225422f84610c4222041158289054a053c20e869f26be00ca0a7c45f002a085c00f86d10d9e1e443c9878523f6193c2cd814f1a8e398c34887cb1741053e22f846117821b3c44e801f0e6219ec5d091c911322e2c08e814e91030e441c38cb905420a3444047e188fa17fc00f8391070e2cec22f84610c4232e41508797851a2b02310c7f3182d01566188cf300aa33dc32e8d0480ab2f8c67d847d17c633ec2f78b93186233cc465801f1676188423187e1176e1e5c04e90a7083e32a402a805b00ca17fc5f08b7d186a047495d817301e12f8e5c9861f186233cc2eb86d307221b441bf81ff0bf216fc00a8215050a30c467985d703fe1b4436985f90b7e005410b82150ff632a4465839104762df408e8c1a8c4330c467985d71196007c0ff8b3b0c42179c2fc85ff19f632a430a91cc8c431b4c36886cf0b7e026c44e86211a0a196c67d85ef0c9e0a2414692a119512e4e6188cf3003e2f8c23f8c6f17261e4a637c0610da2107c2f385f30d4e340a5c9d1fb172633ec32d8d049863094c12a823d19962df4654806d236630c261fc06108fe496a61cc659050930c667e8d02983334c4479803288cb00dc2324c178cba2f325d0c45f08c230643f98ba097d709545c54bd59a8a2f4a07bc0f719e52f463688609251503de398878301ee458499d85e70c12180465a8d3500ce429c35582fd0c9a087a188c5e106212ac60268dfe955f34fc3588d5c86231b443678e6306212a1e11d8cc68eb31acc5ca4311994e1a4200fc01f062244bc3ac88cd887210b45be4759803e0c448978aaf1702111467543118eb2007c557839106fe14fc1c388cb14e64cd42ff85f9062245641508c1701ea2a1c4668cac950f0e441c382a108722e3c5ba8b65051a31ba466c23b1701232e2a4853708e21fcc23743118a9214dc1888a7308e10c461c8837f06211d663ac801f155e4d545c34759955e007c8b642e78b2e1124460401f955e010c00f8b9b015a0b9c9a08d0c85cf007c056804317362abc9a08cf8803f007c0348aaf00d601b400e86d307221b441c3838d03fe0a7c466934105ce2f9c6568c391a1a0a2c2eb87350b7e0cbc68e85f906122ac468a42e7803e1d640448aaf119a4d04677806b00da01a400e86d30da214dc2a281ff19f23a9c2eb85bf187e147c17385a326820e1c1c8829f0a7e076c1c68325085a33cc61a87350bf2232a3accaaf119a4d0467783870722007c034806d053e14fc03581db003a1b441bf86cf071a02543ac81b3035e175c1f182f50d22146435793471a3e314c5ea8a871849233600f806d07fa29cc2f19335225e30fc04a88cd17d601a40358cd117a12fae21a8cb1036630c25e8c095070e0e4414f853f03b60e345e88435086e2fac3ac81b30e6a17e419288ca99a3233400f8a73225e30fc1c3839100d201b414f828b18df11fc08488e2919b2abc00f8a73266a44bc61f8095070e0e44034806d053e2f9c65688cd0516343408488e30bf2120468a4c3f87220dfc8ac4a87870e14fc0ed86d30da20e340ff8c670bae16fc2fd85f9065e2a1c63748cd803e2abc0368cad0482333c0d988cc98630dfc1c68cb1195206bc8d882f4919b2abc29b8545267e334472e83eb119930b61c3838d065e14fc0ed88cb185a08e461848cb91962f6c11c8bde9197232c6528cc3197a13ac182828f1565232e543823919b91d661c38391053e14fc0ed8bef187e1d641b08c670396232a3acccb50472335200fc043155e024c00f83f50b5216c410b837f071a33bc9a08759151a34266868cf9885a33ca00fc04301260dfc1c6801f1a124dc4056401f808602449b3801f01262abc1bf838d03fe33bc8fc81b319f21d9c697821099f3010c0498aaf0a920e44048936719de06cc8d5837f070e029c07183e3269a4bbc67c936d085a32b46678c5f26d630e29b6c37f070e0f8c62d8ca9199630d49b5c3db060227829b3c043071a15140ff8029269234260218091155e0e441bf936d19df33bc220842d1a1133be675843519dd4d361c8837f0422085c2ee8284a69346ac8fc8134955f2abc9b5936726de010c037809326e64d340d9842926914dce557936b26ce4dbc021806f01260dfc1c681ff0bc602b49819371089608f46585371a3621d629b7c741243e0e441bf8cf326db29cc8ac912ea6d72abc90f844f19e64da690f81ff0bc64c0c956c23b196933f635c86b119964ab467e4d539aae1ac46a9536783fe2abc5be85e30a7e0fdc29b86d30a920e4c3fc8b95243e2e1c72e844b1706132c9b2c6b117212abe2218aae964708f45ba4759a3f206cc17a45a183f2199c18485a10eb2) (q (ReplayFast.packedGroup 6 0xdfc1c6800700aa000c8d884cd225e0bd40d98093012a01a405f81248007000c0009335011a02a4304801e8153000c0468ce500064ccc046c055000e00042f185370a8a0fac07f40558002178c8b38006803f08f41298ca48007001c0018001015a29cc8978e5d00aa0e441bf808d029a007a046c37f071a0bd48d8863f1832336435d8d2680ab000472e912f000e178c539839106fe15141f58ab1240206cc00fd1590129001e0008007003e01549b48001266a34342ff810a80b70c6c937400780024cd400385ff161600042f18ab1003e1b4c1fa86d1000e45dc99a85ff00aa000c6988d35182a319c3f9819901be2ef202ac255003f00040018a73171618fc8974007803e000499a800700aa016c2fc92ac80b7046402d8001266a179c00f823b197a11f420f87930f42392c200405587220e1c5ba8b870bf20a845c7847d0f2d001e12a8b228007000c02a8007170e2c8c02a8003000e2e1c0008a730c3e0e441bf8285266a18245ca8b0b21b64d92003c055000229cc30f839106fe0a1499a82930622181404680071a190236188800114e6187c1c8837f050a023499a860500aa02a423f82568153000499a83110c021814539861f07220dfc142805500a2007c04680a9070e14fc43a82a914e203da154c3870a7e0e340ed832f05510c4630f80550cbd023600080ad00a20fd41c6854503fe0232149c00114e61d04054c0bf225d0236034811d013a461404691331866301c09a4055800229cc30f839106fe0a1400193350bce014400f853f070e0e3490f85f90bf617fc15082930eaa02fc05c8091177e02a403581db065e0aa402a847f08fa2fd2154cb41160e311c535429397022e3c5ba861508fa0a348e790a6847f14fc29b933c821708ec65640ff9562135a07bcc5718ea1ae463340dd8e021482001c0010a92187c8978a730a6e11d405c80bf266a007c00180dd0bfe197a06ec3910a7e0e1c15080a90476314a054cbdd068d000e00085490c3e44bc539853708ea02fc99a801f0bf218143008003022e241c34f82551a79000e633824318a5000600091b50006000490f8255255900ae2408ac6800300040158d0d04aa000a015c003000233ac018801f005634442e3845f08061e1c3e980a904ce476407b8d1481530004675802b1a22117c0018031003e171c20187830bae0fbc36986d103fe3b8457280150b7e17fc0548cad1a3208fc1748cce8007232c000801f07220dfc001921f19d62e04753802b1a220a1422f80f71a2a2cec2cd80dc81ef196c68f402b8002487c32e8d1e800700040018b8100023434015800681bb12045f3402b800234340158253199d00ae000802a800f08f4656400383fe037407b8003171617749818b22800700040ff800701fe0fdc46586d103fe0c4408586bd0d6e351c6ad80030c0e4952085c3f70da615241c9853f0a6e07fc6938d290bba1ac43fc8d2a81ff010c465801f0a7e0e1c1c68429021603fc8d5932d0f5611846128b0518a60c2463a40ff8086007c29f838723564cb463587f3174d03de06e83f71196007c36983910da20e1c0ff8d3119e61fcc2ee8bbd260616fc2308cb50c0634d4150828d157d037600f80dd01ee03fc69a853f070e3a2c43a8c6681ff007c29f838701fe33ec7459350821701bc2148093235606cc19440ff81fe01bc88c40ff88be0fdc465801f0da61b440ff80ff0c0616fc2f0823d197e042c35e8cb0821732fc03785370a8a47e460484db167903fe11e8cbc81ef03741fb86d30da207fc5c38b8f0c0616fc2f08b910d624d745ca40dd8c3e192432f405580aa3452054c5e70bf217ec2ff8d151a3a32b430a866703f21c1a04dc06b021501560218649003e0e4429f83871c1e20540488cad17ce0aa40358293158223840ed80d3146d00ae90c83eb26b1001e67b85dd19fa4d4a001c6d30d9e4bd2000c0551196007c36986d103fe001c00185d70bf216fc00a8ae50cae00541c8837f0cb60a14015845f00022ff43fd8a87083a2e62015c65b1a9d000e02a800308be11840158d310fe62ef2015c00700aa000c230802b0fe619645e6402b80aa000c22f8beb04a608f466c8cb924320fac01986b11a8d000e003801f0056000c3f98659177a026c0548b9c800700ac0038055003e03dc6988bbd00022fbc3fd8cb504762e1c08e8bbe8003171c030847f02121274478879f0f3a000c3e8878522c21cac00080dd0b3a0aac31440f7800e00ac00f80a901ee11fc61f87930f42042424e40f784ae09541298b6517be48641f58bfb0d622fda054c7fb0152012411e825516ea01a46a540a9847a2eba04dc47f187e1e4c3d0849d020e31e201bc6050ca900ae04d805501fe00dc0548007003e044c33280f704aa00ac129823d0f0e1c9c3d0849d0946160435784210ff618149b08bdf17e6010c1ad934c884347cc65c40f78da234c45f785c708ca1fec3c18cb522c245f434f92131a79026e003865911961774003809b198e08ec663823d170e007c11e823919aa0fac5588d39155e305407b8d3c81ff018423f80ff1209095e5f7823d17b5026e36887fb252a225423f8bfc800f015446586d30d9e07fc04d82571a861fcc2ee8647178a099c2308113000e11fc5fa8421171e17a469a8253047a337465e83eb2432354a2f4c65d1ab11086368825504a208ec69a8cdd197a) (ReplayFast.packedGroup 6 0x1ec2005c857087e21742d885bb0d4e07ec1fb8845109a1a7c20b800b1a363474085479181d2482a3bec67b0ab21e9236fc0e907a644722d4c3990b5116de2758d5e8b530d241ee44b389024512232c3d31e69108e0498128884311142168d9487f7157428f43f587920fd21fcc3cb21fd0fd61ad890e87db19ec988419d833a091412482311fdd0a9e8ff8964845b1c4c36e42198002322c64284b3193106561c886de804f10dc2278dcc80470d7c91c400b80160fdc85a847d2135007687a9262802b1564253813b24d9002e00a800b087e2174116863f07ea0fe42af84710046187c3cb8659084607ec324883f10c220ac66483bb0afa1bdc40190c90dba156442885190842065200ac43f10ba002c116861f0cb2108c2db85b1004e005432a8fd5074a00740a883fb10c2215c23282a710410076005843f10ba08b431f80150b5219641fa83f90abe11c401185b10b6e19547ea83a50432025c3cb865703f6007495881b323aa457c1f6834687f716a42dd869307f5002e3be87970f22002a3cbc43f10ba16dc2d88f390ca9002e21f800b10b91e461a3884d090e211a3c6cf97047636923bec811108e122c426474f89260d1a39ed34b05e117a61d285e88e5f3f8c11e8fa48e57033c720425781d2095a21fc84d091a2112210c4211055081e21f82068dbf000414043ed9f3a1b7a103c20707d91c86000839106fe0a02386d309218e4a3a384c2c51c651c1e3be83dc8cdb42543de43fb87ea0fec2b184da854f0a9c4284269800209a2211c567084518d602a8e9c8c5318f45d846218dfa1e02302d0d3251d166e1dd859a8bd30d6c48445e79fca491a2f1c309207d167634f8aca8b370e6491691e0896f0d0c10e8ff489473e8411d8dac893b0e041f1446d878a45120cac195108911961d2883688470fe41fa8e6c884320fc0ef8820883f043c6b6441d80c23b5a200c2490462402a1c9c3bf193507ee0fd884486230f2c8b541fb88020c440fd839288031104188439387ee0fd421a844b20b90c462d885a907ee0c441c9861320fd0e4e1fb831107ea110c82d43118b6216a430983f506210c5e1368e3c862310dc216906685ff17cc99842d5807a1d3a149c46d0845095e1e990ca845b157c31a400b801621120fec69f0065002e1fb81fd045a002c2168c5c845b0fdc62f843103f6319a005c19507f20fec005858b0b1a1532005c3f703f6002a0fec3f707ea316c7b58f5d18b210d40858f5e83f716c42d48612832b0fdc1fa8f6b085a3de20c7c1fb03fa0dd20b4d0c118d905061e981d6821716342c590dc81ff0e941f440f78d3e1b1206dc4b9080d02a618b9214813f01b48fb40998d1a46b2046d0cd0d55017e085800b81ee3dec21b8f6c800f04740d381b3000e46d40368891068e47dc90c803f0016017c0028061168e092474f84b7096a3e1c3a98f6080c3018476a84e51eed017e03680010fe601ec02f822d0cbd018627184e11db9015602a8e9909663a8a02ac4b7096a3d9a005c0551eda3ccc74e8f811dae39741f584eb1ebe06547bf400780da04740468007001601840d38891068e026402a8f3305520fac26c4099800e018490c81a7236a01b408e8891068e02647b786b71eed0266036809900da22441a38edd248a396a04cc891068e138435b88c91ca90186005808d00da047401f81b900c20804619920b013e089c1e98d4480c3002c04681b90646001c1a3806080cb135489184d680c3018403290fb1ea9019612990f880c33dec1298f528017001c046806d0402047401f81a90366095c44880b5068e02a400282932346169c2d18bf304561a9c52e4007831e00fc00591ab034e001a01cd0370d764242005c18f03ee02342588187023a00fc07d831100c206cc12b91b5013203fc1f8800b0282019406d81cb1eaa00e474f40db83ee39d4724803985aa00e409582fe8017036c0058141848a3bfa06dc2451d61002e03283f103ee00e4095870d0e12002c397873d0e7205a40a0841705aa036c73a40ff848a40da030c311031e02340c3811d037248648da80ff0216018483f8393088211ac82e4061886a3a147628f192142018423f812b09d617cc0b491af08450e4e036811d1122080401f908b20fe3c3c848826f09ca28c405a87670cbe12ac75443118492063a12bc06d040200a425593491d520e041c482cb054a089a0c7c11d000a063c12b82a9a25e02fc5394257807e46ac036807b0fe6000404684d90bc209a4302865e831f02340368201007e0a4c2f185e109b206cc036803f04020a4c2d1822b0bc602340c782568527085410b818d0ecd095e0368201023a095c12e8767054a12ac964425780da00fc10a91a30b46303c6418bf2831f00fc036808d00f600043028bf3045609a41e785a704ae14cc75480b5031d095e01f800100da01ec30282690b4a169c5f9822b079e0234100866d0ece063e8d186a7121d02360368201023a00fc0d781a3035a447c0a68891016a08440468257236a063a12bc3470f463cca046c06d023a068c44881ad035e0232085c10b04ae112c78781cb1cf9095e78681cb1cf5042e21a84371e4903fe02a80f7889610d47b740df8aba163a046c0a9068e001e8da808d0492001a054c249048a3d52046c249048a10d481b405584923dea003c2452085000e2b09324800300040568a7300a2)))) (q (q (ReplayFast.packedGroup 6 0xe1c27f8219265a092463340078016016c06e8045018e152429b805f011e08a4756809f012606cc00384750bc908a6063805b01ba01e4114408f818e016c06e822900da01e6124807880bf031c02d80dd00be08a4037806d0462023a02fc0c700b6037425a805e811f32d421b8cac80bf011404785490a7e0e1c29b838d0a8a13fc8fb8093012204d40d992bf0bca11d43e8811d250a017c305c8650556218a2f2c5370a8a4a6225ad21d0cbd08a602280010a9214fc29b8545191e08a493f82190896322c1f7d35d236232743588c988433000429f8387043108a6000853f070e10dc10cc4ff265a313a06ec0c70432037412482198002323c12a8b7081df00040778219192503be137826d1781023e000839106fe09fc235819480b7031c0008229191e016c04780dd848e2e1a047c39106fe000413f8c8f07de01e61188cb480b7031c1148cf30002323c06e84050a9214fc1c3853700b610b422284411a1a2e1c691806f036612d432c85e5011e01e40eb80ef023a2ef4238826d08c226ba047c5490a6e1b3c2d98bc7011e11c22f2cd3517de120414789c4896b0e441c384b50cb20a9225ac391070e3a2c150860b0f99016e06380010452323c06e84050a7e0e1c1188247196a2e1c25a81b318ce02541a38875265a095c02d44b58002323c1238b87046232d404f8c1500da08046798391070e14dc2a28d2309aa12d4550826d05562ef45618659011e0a92114c0dd045217942e0408f801600fc1c68545023a02743fa808e8bcb110c00083910a920dfc29f83870a6e1b3c124823d18fa486464e86b719161794627847104fe0d1c9968bc70636345a2f2c03f000214fc1c38c4f10ea338499645c184aa00041248b70887b000411e824918f90fbe005803f071a1514100809f00da3ab427f81350ecd08a6000824919090376063800101ba32141248cf281bb14dc2a4846f018e000406e82290bca002c1f780010da61b4422f84430492223432f8c990b7e18043588c9c87df002c000839106fe0a0436986d1191e09bc22f8a9d10e210b432f93570b7d08a606380dd0a6e152423782290cee00041c8837f0502031c198853f070e323c137845f153a10b4220865f0d9a34343248e8b0fd2432c86090cf145908a629b854908de00041c8837f0502110c00580010492117c54e82731756095415b823d16e2240c63e806d007e001c04940dd8002324c1248d30818f002c20280010da60e442a486d106fe14fc1c3853707de08042ff91c30b7e19742ea828108de0374063932d18b631ac0008c4f04de117c54e40c78a6e1524237843d19ee1704063822908c62eda2e0c8cd236a33aa21ec5370a9211bc2168445087a2e2c3e68d10887b117c11491b5170108a600080c7135e09bc10cc2731755037600583ef0bfe10141c8865b070e0a9411492a100da46d4000837f0cba0a0436886d3040216fc2ea8a8d17a2086409388d512ca037210cc43d0432091c3ac8b90843333bc2a2853709a600042a4853f24fe08647358b3e887b0004645824717050fbe202843d0cb64d743ed85fd00020e441bf91d30cba2a3430982810b82189464b8c7d192632746148c8519320a342f8861500c60fbc2d046258a6e1524237838d070e0cbc1188cc3197232a4137845f0d422a4221ec40500020e441bf843d0b6e20ac32d865d050220dc0fc8387071a08c46618cbd197211f41378a9f085a1a846548a9324220cba0fcc00107220dfc140838705420fc43678c9718fa324c64e85ef08fa07e4146861515022b3c327869d0c4a1f2241bc001106e31f411d8b70906f08c41238b749057101421e85b700020e441bf83870cb619741508281105632c46618cbd086a11f42708b40905720ac00082310556322c64e84e1086a2b12415c0010462322c64b8c9d09c20a3454145b7995a00041188c88887b000421e8c89046232b221eccc1063e17ec21e91d10b6e08c42168ca88b6f00042168c84887b000429f8387265a313c1188c52880b0004650883f1a3e211469f882b1842211c68285cf109a34b421784050f06458421e8cc700ce47044178d5e887b20dc41f8d1f108a34fc4268d2d105630840008ca1108e34142e7842f080a1e0c8b0843d173212d42a2853709aa470c90c8c4b0b6e2d1a21ec001194208d421e8cc717a2357a426c001194221341238b98909b211469f8837108e20ac0008ca10a6e15140d98231198e17fc54684db0a3d211e4228d3f000232848e885ff0462331a417c6d1105d21160008249194120fe0008ca1108a34fc11b883e908b20ac610935d1abe0004650837f070e14dc1c685450bfa2a346ae82f905b6474468284db09721f6c350936315b120fe8da8cc6906f339c0008245194120be2fd86a68e7b0004368837f0d9e0e342e9873d2229026e020809a90570004650882b048a339a415c0011942091c1188b99013e331a410c6cf0d2a31c4408cb4915ce2baa3fcc00b079e097416290d9185e071c9898e1b00524b448dd47e187120dec17847d1801602dc97347cb8f963b446c8818b1d2d1f2e7488d79031236123d1c82f02a11e866e184371b891e7e00585dd252901ee005807b005d1cfe008873e8f2f1e5c6cc823b1e8d1e5e12a823d1b1d16ee1b783dc8b6331b48618688887f0d7452e43f789d63db20fdc3d102e60d74487410b8d3e) (ReplayFast.packedGroup 6 0x216200dc85f112220e419f88530d461ab4427820503fe006c42c85550a021ffc99188350cee053417c83ab056a20b2356c5590cf613ec991401b912216cc2de86ad0a32210400d8826908314642ae918a803720e442986a3003600940e48165030a3c6c2828840921f494c43448919122214a302c39d0696181488048918b5616f4487835d0d2620d444885b30b5616f4353861310821a7c30890ac92d7442c98d49438a020732487c5ab040216f40ff890f0d2620d41a588911fe608c47d9490f90be16ac2de81ff121e213c3488559094e21a433d84fb05ee1ff409b9258921f16cc10085bd040a07fc0a682f106ee1a9c193490981be157479d487190e2385c139826f1c29241e2aa8c8c9207144c90d48e18a121a8c36447678a161d9a464d0c9250520962b88513104715542c4460b8402080c1e988cc866b144c5b1417b8776439c8f040218b7a00841e485b30d52232419a83cb079a006c01288e106c205ec305820103fe1a84411882502ba3bc41188ef890470804155821d1046057477c48e1804216f41e485b30d52232410081ff0d420d0c7fa82311f69232601083c9107121be2aa9310866b00841e6882700420cd41e5883090db193406b926a866b20d42be802107920ecc19a82ab10dd10f628c859487c30a3c1468e7282a3130423340219126008403cc20103fe10f403c8c8e8043054400980210036080c10283a9072a00bc98f80ca82a32324470815107c216cc2d586130c3e19920a8c8e110da232430f85ab0026080c00d85bd040a00841ca85470a72152c01780cb08de240c0a88693120e06cc9008412920f004c00d80929207004c00d8361012505460098025035a0542470c82d07c60e9410085bd03fe067488a8835041207fc1a788911f652206139826f1c4d21b6464888111c20e9443685ab040216f40ff8693094521b610081ff10da09bc6d8823b1f4923861f4888184060814440839503fe0804946488187c2225a251c88109452336074829e919316cc2d5861300b243b444b83e111922334416489d840207fc44e48cd8412232e10081ff0e5d23261d28834913b3f7c11e8fa091333ebc1368e30912f08040ff8895833a224e2d985ab0c25224633e885e805b080c10283a723ea00b41ca488da5b62162440c247046236f243bc0f1021921d60f4883a90e7157c8de47e78fce10e42228eb48fcf35f42168d7a8ce319c43f38fc290db21b433e887690e309cc1368f36864b0ddc192486582e61a9c197486382123582430c6a111e9217612a8da490af0a9473385e4832b00041c8819504fe19642df40c5802e00340624851879a49c23f2c16506721a8c1df87e4909b0b141ae82f4908f105c7e548458afe1d6222ac3d3246509961328454844b0894151483f82be140c0e6483787a603a40e9452f8aae1174297482f8ad61d9a23dc47b08fa1c3c40186f0905732cc0088d4c904315bc2a88713227d1e7e12e911d053e43a43cf827e8e1b0d5c1ce81df0e1920061dd89148fff19f41a5932284f7057c4a1427784ee09ec1ca400b813a011c00547f594e64b9423947cd84ba2aa487f47c980ea109a081ce5b0206367a3b3c5510b111d662af85928e7b05bc0ba87d08d6f1864050c0a108b1002e0058e8e8d63002c6dd462d80163102315c00b17f105e600581788c4b002c61945e5801630422e0c00b0ffd16fe00588728b6f002c94a45498016495229bc00b17591376005911e880b002c3154387801618b2138c00b245508b6005876683f3002c4b5408f8016460a02fc00b0b7d00a6005802880b7016c743847f2105016e23e84811cf500de0268270803f15542b7822c800f001c047801f00be01b402d8007011e07e41c3838d05b200dc036822b2356484401f839106fe000413f860f0a9214dc3678471178e197a01bc6d3006d016e02d805f8b82023a02dc405000e07e4047800106fe14fc1c3838d00da016c1f186af00be137417880950a3206a4996882080bf000479c83470492313a02dc60f236a016c022806d06fe0e1c1f186af00be0a7432f92250a32024a02fd1b50c1e016c1c3838d00be48449af83288a8b129c25ac55924d90fbe022840e85b320041948226847f05a43fb41f983f2023c00386d1240a4d0a10cd0f516ed07e621e808e81df2054002408f800e023c06ec00101ba2de41228b7081bb000412382511901023e0478007080a00041bf8387071a0f8c06e82f30e7a08fa06ec405000e023c06e837f00020e440fc82190cba0a048d5803f01de269a0fcc405000e0e1c1bf83e3047e0e1c3678405000e0dfc1f1870303f21754022841323b6146432d87e3105e0e441c382a1012616dc0348c2c83f310143f182d90bf617fc0fc42d9880a001c1c387e30da20e3416c86a706510b666608bf303f108a619e8eaa83f30e4432d865d00020dfc14085b70c4a07e206ec6d10d9e0b4c88a80dd008208640d78e6523f2037210cc38706fe0f8c11f40dd800203746408c9905b2301206ecc1f05ae0b6c60640c780da47e2047c0070002323c1228cd480bf01b41c8838717a9016e9a08d08800f031c20286d10a7e0e1c29b86cf0a8a016c06e8045000e176c912805f011e01b404f80930366163c26b869321e21aba047c0010a9214fc29b854500f2323c225843719160fbc93f405f818e016c06e80450a7e)) (q (ReplayFast.packedGroup 6 0x7fc44a85b30b56184c01640798d86065c43c402d8d860084016835d00f1065e155801280f3221c2d985bd0d521a8403c82010462092480c4079840207fc7f0823d1f4500b60ff820100420bec3618013055621e4016928900f20adc13384150c16219c44182090b5616f41b183cf21da1cac371889d051e065c445402d80420bec32d8363079e399a010c2fb00420e9c3ff82fb07be00b20cbc2fb0df6065c44643218c160c8443346c3856a004a35ec56724a118b61238dbe8c2f08ec6d844158042205c15a8812880708e41228da286430da41e7881f0e550bee449885885db189c019428f8cfa220a134c6a30011081628c80de83f315fc8d041978b6608042de820507a221920b5c6a1001104b634f8008820721a43fb90c12499033680e8b4e81630f4c43a408794e6013426c407f8cc6185c332405d8d3e483c28492b480af0834316403580da010c2f08268801300247c4828f1ed2110c01a8d9f00121b0a01ac0091f1200d41248f3c806b015c01a8f4b00da00247c4828f0086094c35e8f591f020fac27f809f00c2136402a8b4680af0bec01ac009047a3e22018c1a9105500260188f4b153a00d402b8d9f051e3da42eb80430fc63ddc0048f8100fe3a9402e81b307d6024c3098f9300d217e43988e5b0fde3e3a03fc0311e96390c549400980ae367c3f18f770e0e0b4c7538267008600d40188f4b051e3da402e8e4307d63a947c9803b0e621e0c3c3878922c21c9c39c917d2462018472d8a71023a03ec70c84610162002428491f080bb3d6401882391e9500d601a8f3d0bae01743ab8f7680bb0a3c543405780622a7a01aca91006300d46cf80570062238a02bc1191b3d00c601a8d9f23863b7402b828f1ed2111402e80311d4a00ec2ff80870e3a1e14398810280bb00d46cf80311d4a067c0c58f5923863b7201ac28f1ed200c4752803b18e620b479e805d00fe396c70c828f1ed2118413688db024a1c9c12287871eb200d48eb84411f0101fe02e8e1918e620b479e806d0ff63e3c136828f1ed2044c38f807e80bb00fc02e811d1d59017672d803f00da033402e807fa2563dda02ecedd00ba0a3c7b48c73105a3cf42e785ff17e60bf403680311d4a1054216812d1f021c1403f412d80c205aa03fcc73105a01fc79e4103951a3e4a066cc73105a3cf48e1807f848a3d62018c5ff04020a3c6398c750f3e00c46cf80c700da2fcc02087e31f024a841e78061025a068c04d8b9f064200a40fc90cb04c614ec29883950f460bb40664031851e3da4639807f0062111452e8edd00ae091c79e8e43006e398c7ac80731f26065c08185cb010e1c743c2840308be118401987f31c3129768e188e28f3f1e7c52e809f1b3d29763cf8e43048e3cf23cfc79f1b3e238e1288f588f3f47a403692a10bfe2fcc1e78a5d06520104100806d0bfe2fcc1658029254231cc4168f3d018e3e041478f691d5a038c3cf88e3085e2ba41048aa2953b08c479e4a9184623d2a41ac04503661e52399c5a308210bee8da8f4a851f0a3c7c48a9d1e7a014439988351cb601a417d86bd84a62a4217dc28f1f121ccc7c08a9d1e7a0bec1f586bc85f70bec7c446bd8d7a3e4a399c7331b3d20d641a8f3d153b0a3c1248f8891c746d47bb4835819e1ccc6cf8835153a383a41ac28f1f1208f47a54733851e1b0e12a8f8885f71b0c7c0428f851e3ddc3f18d9f0e662a7a147c5d505f620d472d810908fe476c72d8f8f051e3d2c151823111c63cf454ec2a9024920d641a806900e62a7c6cf4a918e0a3d6241aca911e7a2a746cf8c73106a2a7e11d8f4a953b31cc41a8f4b00a23a9c3aa8707102a39741d58a9309fe06340479158952708e47ac4a918462476c7a54a53808a294a543c42d1ed11b0e3618f588fdb155433e87ed22012a062e985d10dcd29ae1af86aa946f0ba45364a2d802200340c048cb934644fc4ce4891838a08b4989485f8506214e0568472899306bc26486a68f3f0f3c1bc82cb059a08b43cf484f879e097414f82210d9e0ebc427822d038a469a427c3af0d9e0f3c12e931322761e7a41dc575262d09de0008276907315bc9244037800200da06dc03b01b50cde19b9272906b00047234099875a02622e6c2db0b9920c62be931885170e0c145482d80022c8235bc4690d6d1c1e2eb915c871700fc61342c787160b1a2e0c1e71a490f861a28fa685bf000416f42e380020b8a1c8d169256d0a2e1c885c0832b0f2453f401b8e0e1622009c82d0516006c4168013074e2242012c33910bd004e4488013004a20c47ea83cb032a20d200dc82d00360a2e1d7884e840702fc63b401b803620b441d83a723ea187c02c828b0cba0804101820503fe01e44298394851707fc10183a723ea09fc31f90d507d20f2441c820103fe087442c8fa50cae091c145811d1b7d0a2e1f08e8d0516407a448c01b107521d636792a88e57080410182a1053e1924395485f8582331240dcf491035216610088cb104f08c4124901a903f20ec41381df103d1e363c68231048e36ca429c3df033900b60168020909f18f48fa4629875e18a241ac3cb0059206e727828d1cad20361e7832e8fff47d432e8078866b48843bc401b87ae217c1ce801b103e0d5c19a83bb10a6483c404880b0e8a1c6498483dd104e21d44068f39056220c219ac85f0036207c1eb881b066a) (q (ReplayFast.packedGroup 6 0x432435992fe866b0cd48a14bbd873626ba5dbc26316392ed646487bc89670f1c25992aa97670e8c4334bb18ade0eec42c4baf879e45ea5d6c22306cd125e244849711752eae07180e700511bbe2b286ee974f0e6c4c64883910616225d0c36b1eb60d3434c4b9da52647f258ec125024e00fc065489384ba44c49898b1d0002224a5ccc92703c226625cac1e1131d1db6855876c972707845c74ab1956219921a0c34109e92e4697c88b88adb15b446d4ac189122712558cbc716412a8686488fb943644044eb427785e6187c02c8276905f2ac447d42d1801a0b422dec3c115410fc60d385bc80431774010403b807647b2031c06307e11cc627c882e89fb0f24398417987a205e200ac4fd002920960f088248beb07b456045cb83c631220a7c069029d036e2e580da85c743cc12e83cb26260e9c171447b8af211ea1f8c5f507e1035639080d491c30d14470483f83c220fa29bc3ab0a6d1bbe1d7863d0ddd2e0e2aa8b82970f15545c34b8f8912266a5c3c39d00352e0e1ce88598a2621625c0c48912512df624489f496f7154c4e14b79939a498c4d247c193fa1f044d54b0b80f2049247dc8fb11f1060e6648b0b03052dd62d385af16cb09745b28bf09137016444d93128ca3010c32847e1971a427a328c0410fc219425b8cf450476365a5b7d12f16f60a025b6c2550476406a319c255048e3f8a054c25d044618cc054408f811e09fa5b2c2170cb20a02168c01105a1226e30f889a96c308841884b498cfe29ea5a3cf4504723d4a171c2e304fd2d1629891b896830e2409a808e84c30a1432f8261266d2cfe4e691011375040672c81011b392cf68c6828496773dec11e8f448c671b443198720966b09741d390b722092c8e12e8b6d0122010c65746358c6a3dfc25c8f5e8ea307143a84b218cc601fc32a4b1d850a177413f4b0b874227f257fc50b13ed2bee57f8afd07fe2bea583c53317692c163b68b1695d7159c20a4ae98a162852573c5110a16280a571c51114112b7e285801a95b3217c3184ad3892227d2567c55513f92b0e2a889f692c3102c060847290bf124424c8a0081630974058461b8182217a22cc61b014a1162358c9610d622b0a4b0c6b112c12b161b28f5a92c30d5c1a58960958725a41a88ad292172cd4571867b15bd0b4616885af23a91f161dd87bb16de1f1247bc90b09122432451c8f71145190e162832e8c67190c319805e95830eec2d444bf8cf612fa269c0ad14da134a55fc49909222d124c1c49713052ac6248849716492abe35488b2955319fc551c76d0d420ce47f248fb891223ea550c6a123221db2316c62d1f492a7e1d48964953b15f495748938152224c14782a095270adc555498b98861eea427ce071a6e262a406c2c50446203214fc84f053d2a462a98a0e950f1a845804a718b42272252ec14b03711f4e3e991d892d71aa44f549638d522aca483c6ab25c20022471c9c9043a27aa46dc3a310a9232e350934e913b0e8c2b78854912f22fc44aca17091e28123b9c64f23f61dca449c6d122751f4e3e987728b4331b450b43f187e216823b9c3f10ee51ece1f887b291231a8458c431587960e9c12e831521e5215e1e981c30c7e0eac12e820f16862f0c39080c1051e30bc42b488d8ada285a445c16b1639221e1a887ec90d722fc2488a16867b0cf44354883a2961eea43cc3d102f202749194875819e0c42433d05121ea1db2432cc9f229d216e2af8a48909f04c4427485986ae006a42ad05122161d9a427c0770301212e86288238ef21eec3fb83dd10461b04483408784223cac0434843873a3e6485e9142907b09741e790d919462f0c390822305f505ae355816a90670d6c757482b903e432a359c6b30db520a604e81b718c200fc014466d8cda16221f8c3f110b6212c2468842903f03940708028902f0f4c19081d2901f03948f747f98aaa25ac88044f5843a0c3a1f8c4f51086215441483c707e113d63fc88170d06056442a84f50f5a20144078cbb1065203e4218f39101e123c42548178aea21523fcc7f91079204e38085948fff158437f85908ff3210c1dd83f110a91fbe1168029081613523e8c04b0ea51e8e2af918a8f13109421385a3001a10421f8c50507e11b9e2b086fb0b2109a617e826887e710348c985df0dcd09a6355826887e30fcc1f887888f3f1a7c699920e8f131a7c90785751a651e1e19f90de8f071c0492b473d8396121227ac3f307e21a7c27a4739873a4a3a39bc6c30f5a20145a74731874a45ea200c4010e6d09d613a82e28e5719dc9884727853e235238fc2c51cde0be238ec25d06f20b2c14090e9009200a2371c8cb13211b0e29385250d3e13b2358c33f068a0ce44b141798afe05e40eb46a98aaa428c3b6462587760e745b1855507ba1aec360901d25fd182e0b9920b036a0384072822c8bcb08ec1238fa28b7b28b427f45b984c6029a026c04d173516ce07482a28027004c42745ab80262242005c01300151526009873c8a6f004c3fc44dd80261f4220ac0130d6110160098bd682f3004c0bc438780261892190c0130bc90bee0098548851f004c29b4271802616e2116c01309b90806009840483ff004c1c34197802609c203cc0130459017e009805e8053004c014402d83c24c9a010c2770429004e44b8021005a004c3618079056e0c8440b402d8402) (ReplayFast.packedGroup 6 0x1bf485f8958978b3d040da427b878e1a7c13d4b998aca2e625e1c0e324f50c961bc8324977b0b2c0a29242977740fc21c8dc8973318ec5c4481d903a27ea5c4c4dd12a92c861e8880f1642074a08fd1a314de047a590c17709ba0492548c35900b929c62828fb692db142444549598556272a19ec3b503be0cf223bcb8924d211da4aac47308ea102c22b802885330e5414c832e8c831904575494999da4524771493d9432121c503488b8d3e3f9465d481d856a26da3e1c25d0f851a8e4f68269111513d6351834302ca33b488384f48f871e441e9867482930224014414382860524014476186720a422abc5750d3e4974884905089bf114c326855687f719f41d080cc847f4b345468b20815708fc49787010b2a02ac1fd8a488157249c055892f047e1c0426f878307922464355817f068e255434f8f29090e05944b644df81560d1c26f84871279137e49780ab047e1c0440e8347078e1f0c7ea83a5125a137c3b0481da4e20f2438080970b2a147c31083668aaf155c34f84a71fb61be2242c4e709091d962ba85791309137e3b284de897f129c25f423f847e248a22ac01d241d08fe49780ab047e249c40e8b5f112e0eec2ad920f1006432493191010a56187c48d8bbb08aa097460d891e903b24c40fc8b5e89bf156c9319101129108fe493892f015608fc40e84de92ab121c4c2481d9e720ac44ac848712a9206603c881d02511d86243898689bf415c498855b073a0eec158891d04ba29c42ae892d0d3e483c2ba8803100a202486487150dba440430f891f0e420eac1aa892908a6137c27b88190d95137e2c78541175e2a44355817f19c6411c78084df0ec129c61dd9057126224ac43487f72182483c49645bb8fee4304538423f925e02ac2dd8f39123a16ec0fc89291262246c11f92628b7724a4243834688bb04dc09a4307838215dc27d84a708b903261838830815724bc2dd80ab01921c047934b7d92421a9449640c98e02497c92b83c916fa24d449e89370c9a1a847c890f7001102ae49385bb125e02ac4938b991e7224645cc80c90e023f541d2837b079624c448f855b173902ae38080aa9733246c155891c95631aac004883d8d3e24b23e1cab10f8619842fc92810c251f0e5e387c28b7724bc5cc8bbd124616ec15d889e8b773ce448c9057126215f45e183cf187a328c3bc82210e7216ac3db83ab10790c2e2be83b90d420cfc5d29247019e201440582a30ed61c6410d85bb06152f0e4218920977b248c5ddc2b112392e6649182b51235180e30184249727464c8a08664840308048864b7d923a16c44944acb9776491a37fc2c505f1032637f90be815702ac0644aa1a236481c9674a9186d62ebc1b446038f92180c8da82a28d330d3c34c4969868625a2538cc6d125102ae44f80ab123528ce623897091f715f442148c58d461fb2443c5030ade0f04352883f0a4e2452395d0c90e5521761df86a3159520fe5b98161107d183e281860e909f144c33643418682213c0f6885d1522231497483bb110e4bdc5de8357177620e2443c1ed0b36275242ec84f03da0d044438a0e909f213c42e834111f627cc1e683a51dda0f8c4f2833116e60f04402805d0ed608f46484a1384c600a247dc8fb23ca27ca47dc5031426183c4ea485d909e0d045cc8d011331213e1a08a0e90031dac27a445d88ba1d82379c263175d0d061a081ed0aa6221c37947b387120dec17a42c385861eca379c6f306820ad44da46f390ba0d040f6855311f61bcc443855303da160497b884f25c22002379c8fb10ba0d040f68553110e1bcc15889c88de71b3c86c85370a721bca47dc34111f6154c0f6888691f70eec2b781ed1706289242ec34103da154c443885d13b5221e281869f100121760f6855307322ec241fc6a52445125e198869f0fd90d061a0849689df058435184ee8c1f1a7c443434196fa0d0430747bf96e628ca33ac0e91b1a20da1a0c34115662e4c0748077106e19d45ec8b1c8ceb42e42a98eed0b6619243bb880309122a822d9c83708ca16cc1bd831b23010d062a98ab3068247941e687bf0cea0e9477683e306621f04402876b091227144f38823843a32423e0cb73197626f23dfc7f7218232ec56046758aa6122447d434183c2263c65d8803100a43243b583411322440419b89a3032a264a1a0c1e10d3e3bb44c981610681183e4118553107e15bc28989f914e2162434f921b07a603a43dd87bd0f7e278486090c90e2a1ddc324911d08ca16cc3e0838906f6088c1108359258e1b2430786770cbe080442e8c03063646cc0ed853b0ce921761ac89ab13a20dac9348209000a217241fc553107e095c2b488371566140c2c487bb21821a7c3bb80090c920c8c2d9483f8aa62acc281883f2436264c41990b913221fe44d14bc197860a3a18ac6ab025901de41b82570a7e03a41e981c30622447418a80770ca64752559c489142d29c64fc8995107f0f1c41f48238aa6208c2898a7123ca2f02538c5130ade16243dd90c114e2340465d898e94e315bc2c487bb218229c2411c8230d56154c289856f243616243dd90c1025a2acc6368b18946732ec5194bc193f21dec4df48238aa615bc28985890f761ef486090c9104627e459fccbb137d208e7768b3f197616823bdc69f26291ace1e1883e8c4b0e741dd856f16c61894411877b2182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170477689068eef1eec8608b050aa22ba22e0cbf905a605fc56c80e90d6628d42e089f88d670eb431d8d070d161a1414782650546197c2ff81968b0709741d59286876f142c49a812302fe0edc03e85831dda2484346c86d125116760b292ea8b0724641dbc07d1dda07844c983c5241e1a7c0b08345100220120bfc3b71dda05fa1dec555126105fe2ce83b70a1624d4091817f077a0f0c51985550b050ef649b8945077a238a0bfc6ab02fe160431086fd0a3a381c3468f1d21521cc427587bb2112430488b9013051a1dda346c96f127d160e49081651285149e5dc8165218a1eec98d85270b0621722cec50b076e048c6808eed110e264a281c7bb21821efa1dbc9350a16140c2ce868d12621acc1db8be7124f154c49346b3876e154449543b7876e2f8a346c3b70ad614041aa8b868b3b24d428181231272142c1e1859d12fa155428092ab01ae25d22cec59d12ee2f9c60c89728b3b15445f145038a1624d409185030562307a281c50306820eb4683868d14c60edc552815f0d66149c2ce4aa594c60edc51c8be294c7298c1e18aa50e8a202465d4a6394c630862a8877a983f2b3c359899492df311c4b7450b926a048c28583a5183e309461090f1112e0e0c8ac8ab39566283a612cc2112b23bb44cf89b5144a27ac1d180c9142d30864cf81e11259307e0918935133e16c450b4bf9868224b2574c9e715d2486a5c1c127024a022426e4a5b918622f446d88ac92670d1c24689288293022c0a4484b891a265a005c00b03791d6e7768a5a8d1324cc4a2889d127d142e559850a8b831894512450b941e2e0c49a89f90a16079c1e18571144a0e744258689142d142e44b8be700a2079c5fc85c10b62142a064c1c118da200c40388090eb61d140644bf98aa216c450a4bdd81ae26c22e0c5c101ae2ece15689b097632b3c1e192ab01ae27d25cad15915b12e0e091899e96f715544d14b5582522ae60928069012529ee32a85f90cc9290e0929195025128fe4cd848d068d28e62a8899c946b1554512498b811600a24abc5550aa229ea285c50b16a924d64dd872b926a048c4ab898b14720e9451a872b21e20e0c8ac874f13851cae4c78361074a155451f814d134a397c87889bd070248a417a872b100528fe72f89c7134a2ecc4de4a39926a262c72f88ca9317048c4c589570aaa18944df4957926a255c4ac89cc946b263c0f288ae92af048c4ab898b931e079c4df49578246262c4e68a3516f62f9c4ab4a35946a0ee45f189c8946b2aec90687bb26361cc42a98ab917ce2ada4c5ca35148628fc1dd8be30aa6154451c8be71479255e2a889c6928f4c7c1a049359376048c49a891d172a0d0498f898f128e27341e482c506b6262c41249478e5226f249ac12317f226fc49a89bf0b024d144a3895717ba257a4abc957131d251e2c09345137e01445c182b5128d2e0e31d8fb1134a271c1cd8bb092af15c41dc8b83139924d61a0895b126a255c0f383b91833154c5f14bf997f222ba60bc3ad02ad048e0918c148b5f16bc8934bf781120394093412382463062543cbf70c61238e2aa8be290cf247c0f588b08adb27f44fa89ab0ada27da1f6c97d12ee0fb44a54123982e048c6698c1c90471a7c543442389ba04a214ac47b09d9048e60b8ad9183a0a544948c6d100a1dac5c083cd074a4c7c4988eed07c6248419886a1055645e448d836f0246219c4954295983a15bc1a083cd074a3bb41f183310846193463688070eb6208c1d283cd07c60cc477683c522b202fc12c8125019e0a54471823d00b9208e63688050ed60f341f18331055626d441189a88847108c4f38805043a1dac6488a16983b27d424689f098372b4c45a4961913e124449444239f32279a091ceed079a02fc31f89611876108c0914c1993ae12344e9477b8a021dea602c0bf0c7e301260bc2b118292b0656089c2982b271424689c091971aac46580088edb0cfc3b64c11935e12244d84c0f93ca12244f34c0d87b60022604c2ad1369301e15689b8980b4bcc1014b819702249a601c2ad1365108e00c842297fb05dc0c6425f8f8216820edc0bf075618fc12f4123903e048c65981da97f7168400e8a0e976315445d84bf9892227125fbc49113ad2fd6280889697df00fc8ce4beb892228525f3c3ad0d1a341a5f1d31b244e1eea5efc4eb1ef12f762aa862497b724a45c18a1a97af16045d185211f052f563528b7317a31ebc4674bcd96e626a23e9c6150fa5214e05f863f10a6080a5a6c67d0d921fa43f5879b21922d323f2c3c323c51dbe3f2876f254d1fbe2b187ee979715245de84dc9793468c23b4bc782de4982127c3cf1885090e1278dad1fbe090c7d04a6d8c8a40320f9c37903e50616008800d030924f66e38f5703323aca127c93d046e093c6de493da02e08d46fa481d98ca2dac1278c4c8c8b1104225844d1ba109de03891350b3d01461d7864521c6080c8ac83890706161c0288a37015a09dc72e45aba4de2f4c0904277875e1a3413b8fb080271b3c00990d901ce16aa1bac81d0c7a0dd41018587127a4bdc72e493d903a0dd4101863d0b0e014453690e2850b146c0dc425f85060a14106838304be0e1c0eb81d30a7603940a18b4086eb24f4508425b80124244839842d068d03261e3825b0c9a035c1ba80c90529207640e89b692b31bf4932481d903a) (ReplayFast.packedGroup 6 0xb4c0098361074a09640bf872b078605340e68159093a2f12161c2d30026096419a809902fe1cac28582c3055a149c4d443358c420966169817f0246142c2b583ed04b2255c96b83350b110fd64ce898d11b6268a12cc3ed05a605fc28592d90a020964169817f0e560fb4285856b0b121ef486483f5055a15b21fac9b9136621a44d5425985a605fc285850105a6004c1f692d902fe1cac1e1850b0ad616042c481cd0f7a05640b287a704b204dc72f89ef097e27a21f6c2d302fe142c09183ed0e5630844ce43ed85a605fc39583ed07ea15446018ac287eb0b4c0bf8ae707da1cac1e192ab01ae0fd415689f487eb0b4c0bf8ae70e560f0c5ee92aa87db256400943358f76430465d872a84b30d84142424f85a605fc285877b0e5505fe127825902fe0fb44c6839b066a2dec31289a2866b004c04c833513250fb6127801302fe3b344ca430b93de149c512424f849e0ad4127801304b20c2c179862513710c2e3c08fb10132196418589a8849f004c12c8ecd07da0264567824f263627e2127c013049e0fb60098ecd0587278429389f8849f093c3dd42598ade05fc12c82c3145e004c3b387bb218228c441c8ecd14550b0e12c89b30aa20f1c5f189b484b30fb4161817f0026096415a899484b30eb41b0825885870ad41fa82c313ed0fd62a880131d9a004c57f83c7122a486c0e6869b13c2056421f424f858a0d7412743ed87da4b6400983f51d9a18944d543f593720fb60bf83ed00260fd476683a30ae20ad442a89f687eb004c76682b513f90fb64d1889d13390bce2aa89b885873b3400942a585e60004111428b8cf627da132c2b51159098e757870284b31bf428b4223858a2ad40a181fb838e1bca0c7ce770c2505fe009817f031e065e41b817102da1e4407483d301160a920c7c17f01d2049a0bfc0130d66036e162817303f60d7455a919904461dfc905853b01d6050c0da8135102e010c8e382f6807704ac00dc0db222600ea009c01b05a605fc56c8581031e004c41987031066321c5e7418f9562007e1a0801b07560b4c0bf825d1729006e00d801f068200b200fc01b0516098a00dc01f003600b62888924803700b42c0801b17ce007c0cb870305a60ef40bf818f0ae216243dd90c5078e451448a902110fa192434d8159019e43bc8da8f790906261c5b18974832f00b400d8be7003e065c1de835b05a605fc2b88882832f2f9c1de818fa43624820adcacd0e6900b6145801f1231006e00f802d031e0a2c169817f0d1215c42c487bd2192056c1f6818f0ae216243dd83c71992006c3e28331229624820c7c5550aa226220adc02d003e0ef414589190ae216243dd90c1218a408443e8b77219e056434d83f509021dda016c3ad1a0e0b4c0bf86850c820a3c13281970c76160432f85ff0a461b7a00fc513005a056c0c78b630e520b4c0bf89e1079e26ac169801f02fd056e016872902b600b41e3857105a605fc12c82c317ce2f6c311c48d25f90b0e2a882b51365096639483c70ae24aac8a28859019e1924664839b04ca18ec4d482a304462baa110c3cf0442190a0adc18f02b62f9c4fe415b805a0f1c0c782d302fe27f4561863b039a451448a81590c921a6c13289e1101a2baa016c02d031e0a2c5b18994805b063c145815b17ce29a45bd802c82b728e44ca802d877615bc5d38858803f15542b885890f7643045bb869d0f7a432401683a32622007c33c862302b5063e2898eed05a605fc1e587130e5e15c42aa85890f7643045bb90cf0f7a4324016869d13ce26a432583a310de19e40add0c1218a07041e392932042433c5bb825902b617b40c782c30ee11cbe77687130aaa0a2c48189928e273bb4389931f0e5227ba389d31f05162dec289921b0eb5098e1a089270ade16241a087bb218224645a7892c814f098c0718457016e029a36fcf4516762dc41188ea71e6519062d185a50c811ace18a88968d17209c3974653887241fa319c5550e26458a0ffc60d03fd18ae0e981d7233a30ea2e0cc3b00962d1228ec6330fb913f65b68d0e85170a2c5eb441587a6070c12e820f07562f0436f428b85160b4c0bf841501d20a7e1a0829e882b0b4c0bf81c3082a160477686af21b20a2c1a08703075a2ebc1318b1d053d105618a85c0854b284c6a2429f91460a7c4c142258ca6089214fc49111450a2e1458581053e3bb4152429f8516160414f82a597ce1c0a14fc2d302fe17041e981c30d56002414f80e901d603b43ef8ba3000e180c04a8f6d09d63b5c42e84fc853f0b4c0bf885707a6074c516829f2352049a14fcbd9145a440c3df429781d21acc381428b853e3bb42c0828b1c0e14743818c6305a605fc0e183ad1a0e0a945d782e9052e3ccc1188f44853f0a7c169817f1c0e160428e83690e060a961d6863b1a0e159c3458685051e197c13284150bfe2d1a14fc5c105a605fc14580e91c0e215c2b586fd25b216243bb849114b50a2e2e08e070b021474169817f0ad60f4c14586b325b21c0c2c48eed0eee074c0938e53090211fc0358f7d243a3db2145c2d302fe215c2e0856b07a616040e9862b0e060eb4683868b0d0a0a3c15282a30516088c14f462b8b02381c28e8eed0dfa440c9808a5a853f0da414f44fd874a18ac27e8a2c90bb0a5c5b84801a0da13ac78247bf81860434318429f945a41541c4829e8b83)) (q (ReplayFast.packedGroup 6 0x26412b88370ad2056400e816d151100760b6801d15e106160b882f3030a048a0b8c2d902e2014c06182f3066a097c4fa89ab050a26fa19ac9ef23ca278216cc17100a609a61348ac1055a3042134c791181d097e905880f02e60d7c0708bbd1316182a0b8c1710132097c512847123ca27e212fc83713b605640b6417196e6200c86482fd0ad6014c179812304be09a40b88b7884d3014c8f2833484bf4abc4e1416d86720b042de405381860264029812304d205b416c89630d52097c58c42d981860264134816d00a6048c60a81ef197509a62b1877f2416203c0b9853d01c22f2c5de8bc9005208b4045929e82db05b451280c30132014c0b689cd024615ac0b8d2af13dd05b60b891e502da30244fc416da3ca30740b682ad135105b60b680c282e30264061805323ca26fc04c80c300a626f44e4816d8a021db45fb86771732341c1bc88fe80a7158c12b8837032e029c134853d02e205b41c381a509ba102c23b805284d3095c41b80a70a7605c40b687ee84bf31b40f7c8c9100504e633f841a82430c5445f40c3818604840f740c385b209a409185510242030c2b7839f02722b9c12f85890f7a432489f8a9f07da26e212fc0c304d215bc2a88ae70b121eec860825f0f8227221cfc551117622bc3268ae708d90b6613483bb090509a6090886b0186048404c831504d22a1c60d85510ade0f4c57385890f7a432489f8173094e1eec3cd90c1054e1a6c37892c508fa42e450d42a786be0a9a134c121018602642cd8a8682cf2dcc4e7412182ce09a44e389b3142a12241568a0d024227da134c16701861e444f482691439059e1798123073e117455982d902cd11761cf82f30246030c09089c909f2208498f89cc873f0e7c179845d08e9120e09180c3073215bc2a8834b15bd11d64fc84719812272222ec2f30246154406184f9094e1cc43dd87bd21821e9c864913f0f821dfc407817308ba18ec4fe8c07097d117629e85310a762d1423a83fd09ba12f4165845c82734bc44d540c38272030c5c8848925f622ea1f6c8c3055e27320c2c501030904e609c80c3141a122450a413987da0bcc09c82d982e60d7c40783cd12ca46fc1bc82d882730264061813907da0bcc559816789f22b048f28166850b122414243ed81860e7e179833598220cd424489f5055a271219ac9c3050b0ab44f9413993aa12244eb40c38b0a04e406181ef97d622f2061c1390132030c98f81ef02e60d7c44b84a715ce1604543839f096a04dc14241efa63e026454381ef0922279c3548a1a83df2abc46140c38272225c04c813903de13e425383350efe482c0b985310a7a0fb4241913f0d0212d43fe81370f5212ec1fe8471013a030c01f849703690fb609c83ec83df22c40f789d0890727f40f788c287db0cd41e881730c76120a19ac33516e61a94401880521921eb438a88cf02b20fb4091913f0a16273424e89fc8a1718ec24183771a0e19dc20dc339254d0fb604c83d30906187c31d81830dba0e7e55f88c2830b0ce44624139830a0f5c07d81c9030e07c43a3873b027204860908123263e2b9c1cf816713d21aa4510439f82420f341af896506f222120b3c25f1006432489f8a2513de19fc19c888a8273048409189a5073e271c4e484a709f227141f681230392061c98f89cd227e12d43fb81390d52155c34f879b02ce106c276450389f2151225fc9cd138e040c4e4449d9006432489f8c0687db15ac4464185824206144d5830b855626fa0c2c12102ff0ac415a89a4813305fc2c280988243065c41b80e902e205b4090409984b2061404c8ba902fd06160c28099052f0d045c0418585a602641db825902fe16049a280e916421aac14b8521174642a441181ed16f9048626e812081330b4c0c2812301320bce07482c3832e049a14acb731449036e246899a813305fc169825911ae048c06d88970a0209640bf88d705a6048c44b869f0d56160404c870321520cd4161829481330b4c12c817f11ae048c2c082f306ba05cc04c830a85e72fd444b869f075a05fc12c82d311ae048c1e9833507da18ec2418be702b20bca241c1d70b8218aa1f6c82f25f60992179cb73100a1eb417988cf1a0e2fac33b876d11f90cd64f081ef11650c2e1e981d301d603b40a1828485e720bc97d88f717a220e2161c3d3036606ac70281d304aa08ec07690af227a408a12cc25905a60edc16181851dda20dc0748a2d074a460427f8126858705fc12c896103d618c20c2c17f030a28fa14ac34320b1096612c82d31d9a0aac395425999a606144c6424f8cf6033200ec01d1f3107360538b8301ce13749278028830b093c0bf81e1039224cc1d281cd03920b4c2c0836104b21cac28590f112ca0e0414a8185058627a20c2c14d178a061471942c390da285214ac2d30a16129c27c857103821f0434f8165100a279c3d6829484c70aac4d9425986c2098c04b416582ca2f520e6c1cd049f05fc0f38c1c839b256416990b9076d05fe169817f024609640e68b7b049d0966161855304b20734169817f02462f9c4cc42c385a605fc285850105a605fc09181cd0026096404c850b0ad6140c2c441cd85a605fc28585010616073416182d302fe1cac56782ad05e50c2e169817f0e560f0c95580d7039a0b0c4d882ad17610736169817f0a16140400982c3039a155472f830a839b) (ReplayFast.packedGroup 6 0x11dc24144918aaa0e8433e85bb0db5120e8f2893082f70144091848308ee15bc1cc89290c9a05ea241c92308ef098456c405180a2263c0288ad904c2079c4c8848308f611da241c05115b209840f3899108ee15bc0288483132a0e641a490eb091319344cd448380a22b64130848288ef014456c82611231014660a85b100a22b6413081e7091211dc4eb405195b216c450d82970b624c7c0288bb313e912262d882611251120e4d18263123111ee2aa856f109d11de4cd8bb510490d9e1b3809688eb17fc1954471a4ae0e0c07b445d8d3e4b82026c5310a7602b402684d4883701ac0be43718d2e2a3212bc379261d074e48c89210d1a247203ac4271d9e01d40e94167937208244ef4163935608244e8407d81d22c8200fc16300fa059c12b801f1a02264212bc29704c2078412b855504b30a5c1308581268a264412c81e684af16041b8931f2689059e14b807d02460edc04c80e902c6098412b88371642049c0b385310a7a28b44e7880525821a943b58715000a0d146488237258d01f60b1860f00f90fd61a8888a86e307844d1407d86e2058c03e82970836098c680888707ea268a1b8c16305a60a5c20d826306e1106e03e83658b36307203ec163052e07841b2807d263e268c19b83f581d22c844f7407d82c607b414b826100fa03a419b8b2113c10d96169829706ca4c7c1b8c853139a0aac4dc436582c607b460e416384c2058c009891f02c61fe41fa8261052e0d9498f83bd02c614045f1931b24360f1c3dd8371128a43048cf85b287eb058c3fc8261052e0d9498f83bd02c61dec4af436584c2058c009891f06ca058c13083f50a0224e434f83c7174a245439b847f12e90fd60b1859a86e31fe44b8436584c2058c14b836501d22c84558436582c60d9413083f508ba106c4a5436584c2058c0098297017e18fc30d812518760dc440f81d702ee2ac20b1c29704c2058c1b2931f077a11b448f825984b20b8e05f82e288db079c48f436584c216049a2829704c2048c0748125123e02fc04c416386ca140434f816286cb0d9414b931f04c224c21b2c26108da01f416982970b021c0c429891b08ba24740748b2106c911b6169829704c218ec2b3807d10a6246c236891d01d2095c09381250a7a2c8401f92c10d561a7c002826f006511b6130829705a6214c48d845d855a248a20dc59b129d0fd64ad859b12a50d961b286b10d3e41121f6c0e50b8601ac093429784c20a5a134c35d0a6d098600e81db07da00740ed849304d1076e31f820304c2301405f83b72272076c092812908ae479a1f6ca01091227fa1dbc63f0406098405f8b42821713ec085422386ba088a1d4c50909dd0e7e2b189548683158c5c443358ae629c2199c3cf16190b462ba883e810f4b7c0434263830e251a130c8532585083610682d084bf02ec2c140b1838602c20f8c9351559007e0c3801e83cf0b4c1db4185830e0d0209ed0e904c103de1d7929c803b00744d6848d136100760c2801d013203dc1a389d3041204f450487f9140904f61d486fd0dd103de28880f704be04f433e92830ffa1c54131413d83ce2b8c0f8869f144903de0c280f707521bf42b290b912ca1bac33b813d0a220aac55189bc860f105c39b42f3a34629bc09440f781ee26cc18382f301ee02644d389b9227e1fdc86083c7062f483c4da4307860e06141d486fd1d9642e4179857101ee269495789a8860f03dc04c89a685e7007407b898c84c70d3c96540f784c62fac07b4263803a098c179834724ce265c2b8885514110bce24c80f781ee18c2131c0f7030a098c45b931f25f5098e07b8499030a4c7c24988b8849f1fdc8a841e5934607944614219843209cc7114219862e3f4a07bcae701ed002e00581be83e328245bb834f0c224ad20b2c9d9043241420b1c34f0fd903de04c801d02c603dc0b2824f0ae207c4313867d0e9e18ca0f8c553144a288433f8b4f100620243d3830682cb03dc00e8b8e82c7061400e83a921721bf44b28097066204f40b18165143a2aa44f5416582ca098c4e341658cfe0bcc44589bc82c715bc0b2867f02c60cd20b2ca3d255e29520b1c67f1116263a09ec2ab126903de04c801d02ca093c96c80f7133a28841fd8a1c81ef026400e818502ca093c07b899f141e289494187f7218a430435489eb06be0f244b2837916ee0ccc77440f7813200740b2824f25b203ec07b81c1094e15ac33f83c7169e1a7c3d28803100a04f43d387ad09761d8c276816308f623c207bc4a70ad619fc96c80fb030a0f5c00e818701321b8c4d183f50ffa140c0f887a90e2a04f43a484bb0f0a455407b424fa5b2277c4c889d913b60e8c1274165830a007404c83a9263e25940b2899913ca28341798a0e82cb2b545238aef02ca2bc219acaa314ad0cce067869b178e2e0a179c67f06721dba16cc16f177906160c28c1c84d3123450540db81b6265a0c2c01d030a09a4142ca05091a285a12fc09904bd09a604c82690b36274a134c0990b36097e24689d683cf00744cd801d109506160f38a3e82e30b041998cc4803b217c00e863082db22c42cd88b48187205c0a281b880a712ac900401d818600740b8805313d61e440b640c382e20614091801d00a6030c13481ef167e097c3e041858f2200740298c0e803b05c400e86a9024505b64da8bfb139100760c2817100a6))) (q (q (ReplayFast.packedGroup 6 0x19fc00a83f5137242e44d2407b816607141be81c3079601ec5d580e701fa00bc1f1804709ba02ac060876906b60c6c10340c196ce30045b5818b184501ee02c861f01660e3c0e2837d0796084c44d9313050203040a7807b0b7e01cc02c861f038609c491e86650e020b9c3cb427180b2187c2a5853908dd084e0e381c301e202cc1be807300d24c14109862703860b9c11d8c50840f4a341c6800d00f502ce312835f071e070c1e5820705422fc403987ab19ae17fc03d802f16d2012c05983471039081e0e1862507960df41f4835f148a3a2c103834706c2196c0598271050d081e32d87ce816702cc0d982068c4f1c047ea4287850e02b4103427180d209c2312c3cb06fa0f8a1c6d28d17361e6438d42f1871a0004178449392f616040ef8492883f107c6cd41a18d5637220cfc93d033e366c0cd8d80833f067c0d08ea08c471c0c34a85b31f2918861aa826285d30ba41b5461b8baa176c332460fa59a2a32305c8d90cbd17d61bc8ccc86eb02fc31f84728027004c1ba40ab802602aa2e0c013152516f600986a28b77004c43045b380262d72068c01301a116860098a408b13004c5f64585802623d22c1c01311c9160600989008ae3004c5ad456f80262b6a2b6c013162515ae0098b028acf004c58f456580262cca2b1c013155515560098a228aa7004c59b41f5802607d22a8c0131341153e0098a588a8b004c52645278026299a291c0131671145e0098b2a8a27004c545451180262bca285c01311d9140e00989668a03004c57b44f980262b82277c01315f11356009892e897f004c54d44bd802626da25dc013140d12d60098a108967004c50f449f8026230224ec013093d12660098a18892f004c58d44938026229a248c013122d12360098ad0890b004c55e447b802629d223bc01315e911c62ae8519045a036a126c47108ee11ec11b8eff09c640da120c24d04823e82241d0171fbe08cc825447b9fd6138c7794477a08608dc7f644719f5624ec7d4444988e222dc22488b888e311b44ff848f141511b624a848b1401114e04e811d24ed112624a848711750fde4fe81df13450ef63a187ad1075017e36886d300bd04fe1bb813e86cb004c4f643218026289a18ac01313950b8e00989cb13da289c3b089dc853f226413782731c390a460858263802627ea0b2c3cf178e07320a5c2d90399042e15a810a80c301841fb80088217098c08581450026288c1dd920f1006432400989b70026289c880885317fd051600989dc8217098c08589db07761a7c2ba920f1006201c40490c90e2e1d1414889df134e26441ce8853038205944ea85190aba08142ad853b0db6275c33b845309ae1c3c0a58145053e26ec165cbab16160224093429f8aea1f9432680d709090a462bf820513be040c4ec410b84c6042c4da834b07761a7c2ba89b90cfa25fc28289ac8217042c4298a0f142e121c502410b90a6042c1dd920f100a1c542cd869f06960d1c2828c6882170d2c86687c302160a7c8c5854f139227ac1488a24853f0d2c27b8519143a285c4f58a250cf642ca085c34b077615d4907810b1006432414f854f0aba4404510429f8aea1a7c8c584f70a3225fc408867d16ae121c5a94297987a1de214ac0790251098e009837520ae468491b85690a32098a142c63b0d7a2d143e88c3a84c7269c4d98261821626d212cc90b11de078c0f7c1ef149619ec52741ef8cfa2d220f6c1ed0fc22e3482586bb215907b633b87b5171a4284360904c83d729b4322844f088a419a0f3c01315c219fc59941e580262a6c15b890083c304540828d76830b197459e417b802623944688d13122104be349863921f9048e38181151c09036e4a6920081ab0d3c34f83c712fd02660098d4880fb129c27d84b4805b078c2cd401f825e4c1a00ecb310027004c00e81ed03dd007600e8477183a048c016801f02f60a5c1718098803f048c016807d01d20a5c00f8b2112d501f6009807d03c2036a03ec07d005b048c1e580130892070c01688670132097487980d50c7e0a7a016c02d12c1048e2aa8013030a07840f281e7024609620f3c1850c1e272494187f7218216820f2c013030a079c0168866830b2474248846c805b183c44b401d802600b407d81eb030a24c44fe81e5003a0e9c1e683e3112e2594280869f066227bc14a88050e2a1b2c3088a08830b00b40098581030a1bb48f29146830b00740c280518dfa01420c2cad3005b00b4461801f144900b6016931f0dfa061414b889f003a01464ac8470805b22d400f89f8802700b423b8012805b0144016817b803e276a0b5c72102f50146543802d80a22b64289826100590146028816b062a27aa028cad904c60b2c028407d803e24b2028c56f052e0984028828500fa11ec4d142cb95b2098c2b78261050a124c3118ad904c215bc13182850966124a142c3bd0cda24c2131cad9052e4c7c1b2828483df2b641308929091a2492054c3a7015243ca061ca5d018505ee0e183cf04ba0e9c8828395018202e4165832116c200a2028cc1510be18c400f8051091a2812028c051024605ec0f78263092507be0bd856f00a2048c0f78c1d07320d24875864d0905124e23d8a1a8907007c50b41ef82f6014409181ef10161c642fa88b483df31b445d417b90be01440918477113e05ec00f81ef18da26120bdc17b00a2) (ReplayFast.packedGroup 6 0x61c0e484930e5111be009870307c31bf4190433b867641021eeccab0116047459a43c38e0203fa191c3dd07860f846ee431b8d560d1c18d42f390e2005207fc097079601f42ca81b3024e03fc79382f300ba0c8c5f085ff0a390c8e1e580ff08dd01f602e83cb00f90c6e22e800882cf06446c0414b8b4e4ce202ec14b00ba48e209cc5af238d01761af805d063a052c77683cb0f061c0409c82f30c02477c345414b9dda051403b855107ce052c02e869b16ee201438a867d0d921b1c22584ba80ef01741e58077239620dc19188cc82970cc487983e700ba1a6c77681670f220d3c2a2851316ee200c8648d2124c614040a5851082cf3bb408fc34f06b2140a02ec11f00260174190411f823e0f2c938805d06be24c47768f390f060bcc0b389a3144a057c34f8ef106361cfc2f284ff1b5d04e61e586270e0219841bd86630ba20a845d6861280ef03a409c807716422eda237c4fd1dc2082631682310c2d04e61e780e90b860c6c466405d82721c0409c8f39023e0d7c1988eed0412264448f83c713b6017430889d284133bb409c8f2705e616541e783e906f611bc79c820888cb1cfc049420984120052193c5af1519082633e86d504123cfc7f385af0d2a446c2658347151a492a09cc11f0272056441b835f0aa213540af85548273047c1af83311dda13540a281390aa9047e1e7811f012e46041bc837b065211947e48159019e1c042a888310e8a20245a78554823f047c04b429d848a0924814411fa3020e9c32c8eed079e0de4193829d023e196c09384a5092a41241248fae894b049c776811f02c2001224ac245000911be1e7923e887b125425d43fb9fe60a3482943f58b421604158858287cf004c19043e187ba10dc6f543dd8786112c21a8dde8787113c2268652862f0c5c4cc43a99336077c4fa43a18a6625321c6d22510e50d9e1d586fe85f30be4162836886b713349014351a00240442758ef6866f13842718f2085a33fcc11b8482804f0b44221802683173b646cd818b1d410cd66bd84431afd08ce231845f1c52387c1198e2a862f077c4f9430796a21a9458742d185a211142168dde85a3374421c905c857f207c94b42b98a6a17aa152c10b12150a6e29a829a84e3297c55b8b29164a21b457e426189f6129c3cf421387762b2a0c0c351027105861378014829f012c3a5413ba41e2cba059c69f112101f607f8366805b012c0944015828e12f400a802d131a15fc05989ab0ffe26e4341815900fa246c10989b5027315d434f8509169902ce1dd8015028e12f4016898d0afe1b9c8ad89b9135e156c88087f721820c5a03ec9b5028e00b44c684bd219a26a416082d30afe084c66281590d06075c4d583d302160ae44564015828e00b44c684bd002a26cc03e891b219a26a44da81391fba2dca03ec147002a01f44d94015897a005427b8147005a26342bf8205136a246c2ba833704261a7c4d483d103ae05645a686fb137101f609d89b50aea051c016898d097a098403e89ab10a226e200ac4f7028e00b44c684bd002a246c8668b85135226cc4da80b30d4a15d43d889aa802b12f4016898d0afe46842c9855d1366051c16980151369051e0a38181137226c44d584bd005a26342bf814f115a3ce44d28c6d1006201486487ad10d226cc420891b135a26d434f833502b205840eb83d11351053e0a789b08303060437d84bc830326c415289b9097a00b44c68271115a3ce44d28147135615fc6368803219221a40c042a5805a263425e857f0ac2164a138c1471356269c25e802d131a15fc4d8857904e207a448d90cd170a26a44d9833f0d42491c401880521921c5443489b90ac20eb437585910cee47aa138c9b10af2051c4d583bb005a263425e82711372332442189a9219a246c1ab83dd0ef2430492689b484e326c44d38c17091626ba0c0c9b30aba164a0a3c9a7028e3bb44d44147897a00b44c689a7136a1a7c2ba8b970d0601c40ac83cd07822dcc402876b0f5a1c5492e89b30aba051c878891a828f0bf41d2818707520f844708181094a0afc33b814705f229cc26d4213805a263425e83510672246c86689a8819b0b141528450805b26d41e3920f10121d140168213135500b60168271115900b60168155123612f410986fb135626e466482d11366157428c810b029a08144da853b1362135c33b80cd135a141418342d1897a00b437d89b9042626ac08189b4850f0474005402d842626ac0aa891b050e269c4da810b005a22b2143c2131356055448d84bd136a165428c89b3050e26a467687ad100a2f32143c4bd135a16541ae82c506aa184482782871b9606a40d78bc51cee0ddc39a8328850f10e4222904123a640ca138c5cb1361084e0e482710426246a138c4bd01661c0421e4213931a05564da815f136226b434f8b4f0f5e0cd20a7c48f135900564dc8015134d02ce25e8701136602cc109898d029e0f2c85c83e702aa26e2109c4bd0e0226d434183cd10a205641f389b9134e0e842ab40b3936a26cc059891a829f053c48d89ad042626e498f89af090e26c2109c4bd02aa0d8491c4155936615644d383fb1369053e25e8701030e05544dc857d029d05564d289b3263e26bc2be83c3038226c426f89b4829f26cc48d86d50cf644a44d485e9134e055434a89808167129c25e87010a1e0b444d485e9134e)) (q (ReplayFast.packedGroup 6 0x133c0128303026d055e0ab8024821f043c01242e3836a02ac35887ca8587415c00941eb83d60092087c421021d04fe012813f22561f9a0f8c2311fe9065e2ed916682d7105c01241318c7e05aa087cd9308723d7203ec70100f9023634f88be806300941e98031011a157c524810f06d1048e00a8113822638841378e38822709b41398fc6821f15fc62a918a811b180c04680510daa01dc24f810f01321aac0918008821f023403b8031093e043c04c85bd14d6225c24c8417022a379a087c6ab021d023630186ab006201dc046810f912e02640cb408d8366026444b8847093100c60f880770062180c089808d093e188403d85bd112e1aac04c8499082e04540878de717de38ea046c55f022601dc0188a49112e0234098869f00120f6c45a413188ba047e08d8008822700c40b8885b1d5e047a018c60300ee00c424f82c303e203b40988091007e044a098c2c303e203b403b881508f200fc239865d0261044e0898e2f086e38b2018c55f0afe0b0c03b83d3231600c40eb42c383e20b0c076912b00ee225c355869f17750b0e1e9807505c61e820f8c3d3246601dc0f888970c06014436a80990d561c0c84d8417093107c63018077172e127c2de889701321aac24c8417020a3a0a0cbc4990a42211a0b8c35906aa25a20abd0751b8210e481241478df6055a042c085004904be191802481d3186c209407781d2049c0a3812f00ee0fc441b4147825e01dc1e983e306f607c2097c0e9058603a441b812f145a065a097cf3901d22c840b8841505a6004c18d8321096a1554097814686373ce413141719e72051479c801306420c6c79c80e902e22c84055883702b206042aa431b9e720a420b8cf39106e05640a2826306ca05c42aa4197824e20dc035819701250c461548be9004f009c01242ef87fe0092173c4f30a5213c2171c44f087240da15ec315055a005212ac5150049081e2608b0683931a7c44b41b9a1822d3c44b413f866a11142278eb6826f04dc75e842d1d6d04de21b84431d69009625d802514121bec09b8997068e12ec0128a09027e27c40dc9275124a340450241b9826e0c6a09fc137068e07240dc813e839304dc1a389d30b3628120dcc137068e0d547ad8997004a28243c0835d1406249413d8a04826f009450481f90975009610389f1026e265c1e684bb004a274c1d2870107d1009610389f1097604dc4cb868302b228140dc8925219a00944f141b9840e27c425d8137132e1a0c0ac8181140904de50281c9068e04dc62389e2826f07241a38a05040e27c436a84bb078e2d3c680869f10062024860892521921d141af90210012056409b8a030a3206f40dc8429029a274c09c867d1efe093e2718f74826f281434f800902961b54258877d049e4144888813713a60e5c426420d9cba1342103c207057622da103c4bb041a281410389250daa435c10bc5750d3e0d5c10942078976081c4f190cd132e15f41a386d521ae281434f83550425081e25d8207041b0d1c79c923a840f12ec36a90d711f6265c79c89c1040e249464a8779218231b45004207876a12ec4208787140506160ef88aa82ab049c9a38d6f093d04fe3558b09001104c6820842d206504be1dd845481771abc673400181f612f400082e680f74c842de80018002046c24f4001a64200041b08ecd00f6022411386ab01320d9425b831480f700041b08ecd19a602ec03d84ae817700048788383074e4c840288cd31d9a0d840aa865d0cb604fc140812700f602d42cf81b5029a0bbc1b28343062a0fec33d84b280034c8400983a700024604429805117fe0b8a03dc129024e02d443d4001800e05541ef835304ba0e9c03d800104fe02ec99082810c722d94890801316ea04bc32c90ff19d2187c02c85bf030a1f0c144805110a62ffc19880fb04ce0f5c3a88395026206dc27b84770afa11ec15e875f0eba1d348b08207041a091c7758fc51fc210e43dc420d9afe37d42e68daa840f092412a83e71b0636a423e82fe80f7097499083dc800300041a9815507be4c84103927d000209741d38fc917e201ec2d18395041a085a103c35304ba1f0c990805110a62ffc0aa83df06620e9c18883f9040e039c3248395052a04c43a881b709ee11dc2be847b878e1bdc40190c92202051223bc47b0a8a153c2bc867d22e90d4e990805110a62ffc00982e282ab0e9c7ea8315074e3b2c1b2809706c2497c0a28a9d0aa103460c3934502aa0514131855101a208a615a801481a3098c1a98c5701a2127c0098321073a0ac418a853704520d920aac2630aa2061c9a2821d05a6098c00983210c0a0ad45ff885302a9087615d849e83e30f2c33a417b86ca087418a405182f6135419081f108de01441f081f088df0adc00a41e581f607921f3cfe104aa36ba0f8c1f1064105ee19081f102f60f8615d826283cb0aec0f2417b82f60c821c9c0d1093d05ee0bd91e50aa107c6009849e82f7061c0e483e107ce11bc173817b0afa07c42c2850b0b7621920f8d0b902f64c7c24583930d4207c46898476891715b4245849682f742e40e480d10b7605ea237c56707ce12440ee80d108dd0f861f0801313fa077c394856688df0e4c27743e1894a0f842b581870392124c2c280d10ade0d2456243e18392061c1f0846f092612942b585850b1203442b785a90ef243142e58496894b) (q (ReplayFast.packedGroup 6 0x1352012c02500a606cc4094025804a011402a809100de01e402981a7036606b444b80610522456c29d82df05d901560128045011e034c02981a7036606b4044829b074209fc0f781db09ba052409d8a28804b023c069807900a606cc0d68ad705ca0dfc18180250c1e0152172c1ad0366014c56b808f01a60b9482b868685cb06b40d9807901a6023c172835d034e0bb644b83030d560182172c69500ab267402a8634849f3dfc1278eda804b00947b78f7b08423d82170c44107ba3d7a16fc14b0b2a0d7420986fb02724802148c14b0821034e0698079036627d418189f9087205ac7b64025852210dc0128f5c85233db42168f5e81a70c0c069807905221aac1ae810b02da225a148c079034e06cc0308009112e042c109c35d08b9034e07d889700f20cc40d98577034e0c0c030869b0d562e94109835d01a60e644eb4079860601e2145c9f7133a078c45e40db81b6111445e81e313ed029e15188d480f3029c02981b3035a0e8403c827f808a019420740798366014c1d081ad045e06cc02985950df606cc0d38053011e029c03c828b03fe0fac44b860f259a1a541ae8bf3225a19c419b82df08721674148827f15f50b7e44b80db06a10a2e2ca8331112e0a2c37d89950d3e268c356899c8517165437d825a84ff078c459425b84b6078c14589fc84b722f433d88c280f3029c02981b3035a022c03c837f07420c0c03282a507de1a540ffc1ff0862107483541ffa10a0fe483040658aba01920c1cfd11f8a10847de40798366069c029830306ba022404580a7011e06b42ca83a125aa060c0a483ef038e0b8403c87f10cba0dfc12d8335002a0ad4355882313fa0bb41384113843210c4089407983fe01e45a083230756197c13f83d505bd0b861d0818307de1654181865b03fe0e842ca807916820eac61c425b80f22d0486841ff84521aac411839104b5060e2ae868e82772eac2dc40db8872111453c40a7811e014c0d381b30abe036c045808922b614ec2ca830302762654085835d25aa1aac0a484dd014e485c1328bd30cb2197425481fe8277014c0d9915b0a8214fc29d80890116157c0d381ad06fe076c0f7814909ba029c90b8265078e187c26b81250cee028c170835d0216060c4fe86d90fee430409d8b4f18da2aea170c36307aa0b84172839484cb0e3424d41efa5aa38241b140db8366014c06d88730c7e11bc13288b481b7023c06d88ab112e06cc06d88bb007e069c181843902d607bc0e58f0c81b700fc0d980db03c627d4069889703df2054181843902d639ea06dc1b300a6069c0d680db06ba07bc1d092d5112e1aac414869f020e3a2206dc1b300a648dc06d41ef8872225a06dc1b300a6023c0d381ad22b6225c29d803f0abe212475683030c7e2d1405680ef01b60efc0f78695080a0f9c2198336877f135c193833708720d4611b835081b7157c0a5813901b6104a148c80120b5023e0d681b3034e014c0479297102a06b40d981a700a6023c2bf81d707a634ec94b408f8afe075c1c092970116207c1d0813480a7014c1af808f0439089e2ba869f0425023e029835d06be0a42029c1b3089e127c009808f00f60d8453780530d2a16cc1c88227213e1fc422a4227888a10e42b84053889e127c047836100f606cc0d6846509b2014c18183bf0eaa3bbc90084ab039a02641138439093205ac84342278ac60aac2464053835a06cc26c80890116089c6a08bf30796168c5e1841100a605221dfca6f077e100223bd00304623f12232c08f00f60d84537844f093e004c2d78bf3064e06cc200912d0112446c0d383dd066e155222acfd70462403a15ecffb04623ef2047c363089e127c15e80130112022c0d381b3035a0eac22a808f031a3e7c181875308c911560d981a7089e127c0098455031a397418184658e061aac04c909b2152108483e4455889e127c0458089057a0c8c1da42bd84520af21dfc4390aa90af61b1844f093e0af403b80130116069c0d989fd0ad612fc293839108aa0efc0678bab031a154c4a48564877f15ac03b8527077e0a8c00e86490af61bdc40190c91a42498c2b28517031a2e0a22ad2190fe21eac19b8552857b0af425f82ab0909113e22383e0843b08741314447856e01ec00a4025888e0092041c0830049113624780248897121c01244458a1a0092221c445004911062218024887b1134012443b8a0e009221cc505004910de21d8024886b10e40124433886e0092218c435004910be2198024885b10c40124421885e009220ec42d0049106620c8024882f113c01243dd889600921c8c61100490cde19b83dc84c30eec13040678bee019a000c001072103361ae80cc8387061c0e142cf859e4a6a1adc1a506b510568d0801286ff48dc00942f186fe0bc2202c5d522cd07e60fc801285330f3c14c43ff830e2e82153c3cf054d0a4e1e78892843f06a4264405f80be1012033c0670526087a1fdc303263a07aa1fcc44100490fc624f839321e2165a19bc3371e3213ac850406180c210721f3d099210a3c4c272889687bf02ac28c914087bb3c3c83f84e521210f3621e84b4876b0c541d2c2b104c50e0e0138e8b0cc5070e0e18185a312061445a437b9036232a1a9c06b08c90d1e0358cb3246a05f219acbab05450066008801901250c8e03c8bab0249023e03c808e863702940924137a362) (ReplayFast.packedGroup 6 0x2a82029ce6107de04a2028c2e104f100c60188f61083a3dba018c44108663d72009c3910d99000602880990002098c018801500260ed41ae826906aa02ea009c00100f64d14009833100a501460a2807b0002098c05484d5268a0d24009c09900f6154424c805100260c8401880150002098c2d88739052e0c52054c00104c6042c028409980020ed404c800104c601440098321073a0d9424c807b0aa215ec19e84d5006200541db8bff121e44942598145031a07ba04cc05100260c8401880150002098c1ce8365093201ec2a8857b067a135419f815903b62ffc1c880a9019e035c18a825d1b1a02641bb8f9b121e44945b78803100a12cc0a290c90e2a053436d86cb0cee4772054c00106ca126403d85510af6098c1dc811503a101ee028807700f502060b5843b05cd01ee18a800107490146000821c8063000415a8262800300041b28343006200041b284990af23e64402876b00a201ec26a817b19221552028c03101020c52018c051015200c43fb90c100020d947cd8498815301441e5800106ca0db41b7839700c20f8c03d833109aa03442a881b701a901460008050806302a400a90f3066201ec26a800106ca02641e080310aa206dc914857d100a20243b58745061e074410d8874806301dc0188180815302a42a880d180ee127c1e68001006102a61e5800106ca070405484d521e2051416083390cfa44048ab852524521dd4401826b05b902a60008365068a0264914805d900a1c5402ac25501a100060ca805500020c8202ac055002601741908eed062a15540a2834f0cfa10e44454055893e015400e84d480ab015424f931f079901561908181093e15547768145069a015418a813108dd015633e896c8003000402e831500aa0206155801480ab000402e83151dda05144298bff220201543fb40018aa20f2424f83f1028a0374133807b0002135404080a9062a16c424c40a9874e0f241f1807b194609745ce8293063a0c4c5ff838b16d602a206ec0dd093d04060f08100836f0d940ae855080fb01f444b81b712522d3c4048745113e046c0e7407d836e1d9426a892d0156069403e931f0372257c155895083731a7c380859509ee48e4198807d078e02ac42d897f0cfa247c2f481d2836f02ac26a885b1231069631f8701017e30ec3ac4181879a127a0a3c18113a103ce04e814701e505564fb82ef13e5051e01880f08273054497641158e8a20247cd4105820a0f742188e7c820b39ec2198e8481ef4b340f640d581320c348c7922880eb01d406a844681bb0adc25e40d580ea48e408d8075112a29ac09640cd9bb210746f340b1883a379203ac3e1057613dc00e80fb0a32225c03a81a5132a15dc06a89d080eb01d400e82bb0162146409c80fb0722225c08a81b7019a03743439057041e1a7c9669111151a37da06ec2bb016204144a489e1056e0d7400a80dd0a6d033615d80b1020a03dc15b80cc81ef007415d8994819b252400a89e10756033203ac14702aa051c07d80f7036e00744ae8d6f1aa246741d58075019a03d20aac35d00e9051e0a3851901ee06dc0aa81a583720aec15b81a50cfe415c54241a5856e0aec82b8a96828f03dc0db80fb03ca0e4c0a38155057613e433e86ef0a45051e07d839301ee06dc0a38155810636720a3c2bb03cd03de07d814707ea07941c981b7003a09740aa80f703c61a542d78a8d0349078e1d786e121f906962658603004d03de07b86950b5e132c5468382828f03ec28c81b7003a078c46a8075028e0d740fd92cd151a0a9c0d2820d05d64692106c2c501f634bc38492bd021907ee162835d156a03ec36783ad03f6088c6978876828f1a5c34a8a8d0df610940a386e50cc9051e37d8561028e0fcc01341e38a32078c82b869483c714640db9057259a01d41ae83ab058a08345468425004d06de07d81af035206cc1f0851903c60bc408d81b7049e46c49668a8d054e19441d58091102a454c06282b316460e1415742b38abe18fc52890bb0ca90abe86c8074854f03ec46a8075238e10fa127c0fb05ee1ecc5df8e0f049e0ddc1d58726849f114403a41e382360f8428c801d01f606dc34a81b90212438472c41b98576242a0dbc3e101f606dc82b88d4836f007407d81b7109243848a941b781f60ebc59183cf00e905ce0dc89f2827303ec14540ed9336078c4fa40eb88520b7a061c2e5165902c615989be803b02c400e80c300f61682061c01d002a0abc18a401d803a02c6866811b00eb03ec359401d823616f400e811b02e6482c07680eb016201d4061822d004a06da058c173003a046c07d839300f642e41af82a7237e17040618139236a16cc127407581f60e4c0f286230c7a1c74058401d85da03ec90580eb01da1dfc298853b02e6046c1c983d30a3601d411682d9102e0c8c0d9835f112e0aec041801d02d63652191c0fb036a2efc01f804509b60c8c0f290b902720a9a191c5f50c5204e419442ed823616f2172c2ef16490b7e8da832a8597003420942919ef6097c2198f6c84f33d841fc8f7a84bf0c0c3e4812680f33dac220841d00f23e2a0f7c25f059506e64cc81e3117106b60dc8778834f14641c88a91015505a6240847d077a20c209dcf2f0d89034e53980af0fe6443a068c3910d95023e13c8f3117a6009a03cd31d1ef101861d1801480ab05a424c405381a2))))) (q (q (q (ReplayFast.packedGroup 6 0x9400f8089084e013401a864900a2060c05181230fe6197a028c46b0cbd013601a8649004a007c143808b01120ce4026875525da0aa405f80b717960dbc00287f111e60a8c122805080cb0a8c1bd405182fe208c0f8404d804a007c143808900a2109c0268065000a0914051c43105bd01960448051084e009400f8287009a0194383404d810e0e5419c82f90a8214c429d837f0cba09141c68b45009a0012043cf5f083a3db2032c2f900a214ec045865d045a2d14032403585f2022402884270a76009404580870cb6197401a810b01462d1405a822d00cb053403240b5872a0f6c7be40a3806a0be400f8087004a196c1438089084e476c1548005016a028c7be40b5858a028e1ed82311fe100d604382f900a214f4187801f004a0ce432e837f0cb60a1c04484270a8214ec04589fd006a076c057806125da476c7778bcb0546208c0648439214900d6012874b03460be419c822d006a0e52043c089084e03e4043808b0112109c1298413029600943a981ec810f0be41868025003e0a1c02885310a76022c05180b7016a0194043814d000a042c0b140a38112014421382f90cb2009400f853d0a76022c0a482e105b202bc6a082a9033900e62199086803f0be40448051084e022c09280390146038c06b837f003e07fc0a180f883ff0be429d865d18761d2c0d1c06506920534193401f861a0c3c2a0853f0a7600948db87fb0cb2484c61d80650346053419582bd003e0a0c1d841438286049401c80e305f20c340ff89f9137e09e44fa41ff80a2035c29d808b0216053403281db0451050e02881250072038c1878489131d03e607c83dd0866420a07cd09d0862423206bc08b04ca014c044842704a60dfc17c830d0116099402981250072028c04484270cba183c0ff82a521a22b9408980148073049417c808900a2109c187853b004a022c07c830d06fe00e432e8c3b01ae081430781ff054a050c5a180dd1cee3a5201cc2f9061a0144044830f024a03e40a484270a7a14ec012808b05c209941db82d90522034c01c86ab04ba0f6c10d88231fb209b471f40398d560f74218803885c3035c1028253830608b621c844514390816116806481ef0b0c1d68e3280a3014412982ed05ce08140128aa10c0e03da129c7e300a1086e54a8a9904a6086a028c2e100a20d7c012820505da014c29c82e7072a0ce41c94395a06a1074813439380a60be41c6c18307b600d44fe41838306416c219906683071074220907e806b196c01a82450472060c416841d2001060e20e8fc2806b416c834847d165a19ec122823903fe3eec7fc92cd0069048e12282530305008e14181228003008c00042018402000206bc0d70001034e0698000834f069c000406580ca0002117c22f000106960d2800087170f7c0004347868e0002057c0af000109961328000870b0f0c00040ff81fe000215fc2bf00010ae615c800086ef0e84000429b85360002102c20500010dbe238800086db1e8c000436590f200020bcc17900010d7e8ad800086a32104000434d90e600021a4c90900010d16422800081bf037c0004003800600021a1d05700010cfe8668000867b4a5c0004339a47200020ecc1d900010cd68c580008653443c00043238b160002190c51900010c562ae800086271bec000430f8afe0002186c70100010be62ca800085e3164c00042ed8b1e0002175c58d00010b9e2b0800085cb157c00042e180020b84028915b004a081400083db24720b942258445164d0b962228b2c85c300048ad80250862081402982df87f24092028c00100a2456c16f8f6d040a014c20e8f5e85bf0004028915b0002081402982dd88620fe47ae40518fc600048ad820500a60142148c29108620b461ee8f6e858b10c47b942c1925a05ac49442bd8002157426942bb8576110c2208df6857741cc20b8dd8856f00b401342b39e0e41cc275905c855f1e341288402855729ec330403780e600da153c665024e04a42358382852f380421a90968527117c2318e3684ff4bb4016c045005909e621c816b04d71a7c32682411a2501761ac805d0de909061e385770df2201440387ad0e2e13b4173852d0e7908361068241090509a60a287230705099e309873508e9098e21e843107f2373212ed043086640d2100c6fb0401093e6f48145082e424c01692ec84870a0c00a41ad835a4a42111c67d002508062b08200809b131c026421d87b6410210dc16b20fd08669959032841b0b447d941fb8cf6234a0f4c1e913e507d608e847308b107be0f78441083a422a0f7d06f0866417a0f3c2190029072e0e5899c83cb185414685f10c9d078e6c984351eb907862218d9a83a73d8c20e8f7083a3426420e9078839f073c20e84351ba5073e82f84431bc1070615e841d08ed06e64fc81df133d06de17c836a832b364c2208d98831b358c2318d808317062c22184411b89062e6e08417205106062218f6082f737b421a908081932c045978a651532032455d416792161a5412140d9839603643a381f4828b051420e84351bb505166f4844320c904c62218df2822b2a6454b8a8f145613d453e40dd9cee0bdc966861281af0fbc116827e816302c483084351bad02c622180b081ab062c06a81990312362206ac1671d2503461cd80148177026405540a99ed610747bc4099862e112c1d4407b8bfa) (ReplayFast.packedGroup 6 0x378400a826f055236a20a9c4391259048e18a82e51cc103e60fd829b05f2197405781530156095407c807b0245054e00f807b034503e617c830d030e196c3f1808702a603e48b7812482a7061c01f811d003246a415f83a903b606e20a3c37d071e054c140930c813f051c76a405d813e05a402e8a7f07921aac22e8176828f1074769409f85f20c840b4805d14fe0f2435580030996133c03e825f08ba00240c48ec1083a3aea02ec05d142e017451282f90642051c0b4807d00ba267c04b833101fe13dc4e48c6d100a202438a87450fca05744f585e90446276a02ec16905f20c8403e80ff062a0bc42b48147013e05b451d83c500b905b617c832102d201f40af809f028e05b407f81a707920fa41bc83911e46453419792a100e601b4093417785f20c840a3816902da097c0bb41a785f20c840a3816902da097c35580b302ef3c5421a841d08660be4190814702d205b407f80971e423c2c0f98d8a813f0be40b58321028e05a40b6807d012e097c0d38f17032206246f48ec3013e133480490650882424c72182311f9d05a610282f90642051c0bb81690372069a0b4c17705f20c840a381a7075207c40b4417785f205dc1908922840b05dc17c8321028e26520b4c2f909ee057c34f8169048107ce01682f90e0a474400b85ad148611ac15541f1837205ac1d441a784be01e47bc8435086636847c591db1e9a1d5411891d11e7e17e49978ea682ef0be4190814704be0f5c0bb80791ef21334265802d086a10cc6d08f8b23b61d542ea81a706ae3d6c38291d11dde0d4c1ff836900d217e40f98125265e1c7a0d3c92902d611fc23e8e41128105de17c832104be13dc0bb82c1125a087434f924d07b6426c40286ab063a1c54804823d0d9505de1eb831505e215a417c8321028e06e41dd805d8d3e01720b6c0ff04ee0d4c0934147861e0be417883150a3d04c6220813082671ccc88d40e19f0a10cc7b840a59e221074784405180222062007c0a500ae187c02c83130cba0c3402881f106460bac003800f004e035c070814702b204cc10d854c82b30d1c40f841a828f147c0a3861f00b2001c39f8a2d0086086c261836700ee005415a830a81c3147c30f8059000e038410d84c303ce289433e89da828f2e7c392804107a205dc41540e18a3e02ac0ac80e10776069a070c14713f9035e32e80a5001e009c02b8094801f07c402b851f0c3e016419182eb000e003c92040a59d9e014202bc65d00a207c419081a92326009c21582bb0f92049c0e4405183e20c8c175830d0cba0c4c0b680e101560c8402b8051014a035a0ebc32103ab05cc236804c8203117483c84412159035e0d781b30642035c93b8101236a1d040ce41018062079c0808bbf05ee09640ce81d7067e0f4c95c410183aa454c02640a58c3e01642ec86910cd6035c7c6405183e203840558057064205b4189865d004e02940da80510cd21a5410982ba814b46d40d884ae80bf031421340518cba225c1908313061a13dc0da805f00a20d74355845d05750146198865d004e46d444b8313061a014419f80a504b21e5a052c69f0aea179a02fc1b5064202941ae890b00bd0296355820480bf009c3e481011169015e12f81f101c202ac190816d0cb20c4c32e830d004e06cc0d7808b045a079c02f890b05ee1cb442682f50d560b2402b405f811206bc0d9861f00b20c4c19182eb04a61aac0a5825b0d4e087c2da92a502922c2c052805e84b71824192884d0215094e0d781b306421964189865d06460bac129810b00af022c04482f725ca1cb417d8c13109a18341c0805717864ae2129c089254a12b40a48b0b0216029416392dc845b0c8430f805906260c8c17585d90d22086c335413b93fa2ca459385590cf61a7c1c8813b0dad079e0f38441083a423a0f3d061086641c2070c1e702da197407081ff84be009a070c1e704be001c0f883230c3e01640c3851f061a19740b681e703fe094c08e8069045a01dc0eb80e104360e041e884c5248600a402185ab06d20672116c11d062e0994116825b0312383420e8e0a845b098c0c484610459099603491f884c7118478184331e0d096e708841d1c25094e0ea809883ff097c01841e782da1964189865d061a079c01881ff04b6225c8da881b05460c0c6b7825284b719740b681e70f9200c20ffc1ff0061079e32e816d03e20c8c18681e684a7231c46f870d11cd079e0c38143067a075c1e981ff196e009a0b6c61f00b20c4c18681f106460bac003870b225e464c2ed846b0b32079c19084cb0982257444b854d0c32191c0b6814303ae094c1e88fad05c505b6090836702d9094e8cd81d6814709b400a400f8982003c051422d9d6e10cc75a421b8d6e0c6c7c642058d3e0aea0ffc7c9067907c60f8865d07f6038a0f4c1e9117107ee12f80e283e3166432e8185025d07b61ed902483cf00b492041db8876016a0e3d141081a0fbc20785a30c5e04ba0dfc44d089622e20c1c65d05f1038e07181828347098c091c1231b9e10746ee41858f120fea0a1c18516bd013e9768405009e06fa043c2dd010d048e21a844320b503b607688ba81b705cc14582ef0d2a036c12c906a81f30a0c0f340e387ba10c41fc905c81af003c00b809081930a0c17940b585ca071c87240a39f1a1532028c30d06c5013612d81fb051500d60518394803f)) (q (ReplayFast.packedGroup 6 0x45c3079076806f030c20e808f04be00ec2218dc3006e033e1228da8806f030c20e808f0642097c01d8339088636546e183db165204a4093809d16fe012406781b51b0e036457d8301006e36da06cc41d011e0c8412f80c30076049c094809d0672110c6ca8dc307b62ca402480cf02a6099a067cb27019e01c41c3802914be05bc4a48afa807706cc0d4803b186e3bf412282391dce20b477a403b83660ce40d78321030e04c42d385a30ba639dc099813901b23a6c7ba803b1ea103660d98339011606a40448321229a061c07d832b04ae4a841008289079e042c15280d9178e2eac740413995aa2bec587834b0cfe40f2099c2fd0fe22b34099413183660ce40d483210c261cd413385f90bfe19841898131026704cc1828301200d04ce2f18fea82632bec5878b1102062c52061c321011e097c20e845f08c20bbc06a8f711c7206a408e8f11067a072c73f408f84be023c1fe8027012f19740a2408f811e06bc12f808b035206cc220841d0c7618dc31f833922e2025c81b82451f89025e19082670c1e1cd406e810b054a208c84c408f88821074190800f011e112c1778131036602240d48097026604e42e8826701860cec58b4139812e3dbc10e80c282671f8c90e86628263003c1fe8127026201ec1c1413187fa03de0078144811f003c220844307fa023c6fc807b0289023e00783fd011e097c220841d2125023e00781b3012e022c0d481af0c3e107419084f700f6174432b861304ce17fc047813101ee0b0c0fc83810712005415082b504e104c604b8f79043a04ea047c00f0216023c0d9809702a9023e085800f0882110c20e812904fa055407f92b1011e37e403d8da9046236da08bc1ff083a00f403d824e807b049c391827f024e196c06a803d083a10d46ea861508fa17bc08b8da703ee17241b88313061a02c4485824504620ac46e08db50ee62f9433380cc822f45fc094403d84fe04a401e8dcd048e45fc7dc403d84fe04a432d80d50b8e110c22f8de306261a5405881170c1603e46d491d9007a1f543eb878b0e22101c33f820a822f17fc6db917f02d103560998131039e045c976804b1cba035421a8022822f035421a813901aa04cc09881cf087a05ec8e283211d7e225c7b88117033201f445088a50ae61a7c92382971006201418990c90f5a22a4361852a827304c40e781330c3a05dc0c98d110271064e21a80d4827304e402e40d5826604c40e7861d1bc22e2c218817b01aa04e402e827e8323012c3a592ed040e119a09cc32304fe04a401684c108ce1d2a06ac1310266378406a8e010cb637ec23e88ba81ab035470081311bc210c40bd8b8b0266073c30e8323083e012c09c40d58262073c0998de1086205ec8e2838b0e96225c0c380d5033e28b418f81fc826704c40998de1086637ca099c417086a422a098c191026204ca0c8c1330bfa1f6c90381910326196c19e8127088607846c483e51bf5064e2218d74832304cc2218e00826704cc0c891b5032608ec80a4193a3a646d4099819120de3ff43ab85d7046a3efa0c8c1331ba6474c6f94133882e374c09983dd1bd904ce05284cb1bfa42c49ad40e18642029621284270b460b2a020c0a5099a01040f7830302620382020c0a5099a010498e81ce81c33c247b181911ba5010605284cd030e01043f181d301c23c2482f81932056475c382801900d20afc8a68e79154e00ca070c0a5018e1f8c0e9841d1e2240140c990391c8608c47e340a581aa02940708ec70fc61d5475f841d1d71038622084331d7204cc75f40a5814a03540e98f8501c211040998f6283a71f8c3aa81d2814b03540c4821b1e3e1f8c3aa80a4843711042198f091e2204ce0378045026505760ae843308823ad20aecebd083a3ada01cc15d007211040fdc43320c500e60ae8255007207ec0ae91b10436087c84c82230d7e40fa111ce5d106a3f3411b9006843f10cc0ae421b80120574266821b03f6062421992111e29086e2198ec083f705740f9c433082e379a0aec255214242440ae8df7085e41cc004819103323c841ad8ec8838f0c8c02e415da1221074839804504aa42840c3815d1d92133472e8fe10f2a08c480c415d82ba3c840c4800882bb0954850841d242241ca066c0cd088610d483141539cba175c01340f99bc209bc6d44099a126105c6f4401f82ba05dc181829101f2054c0e38315066a057400f80ab042602620a9c1f302ba007c12a815283e70574181817701f2011400f81f320fe1e5411e900083e707cc0bb82f906da081418681f083e707cc07c846b02ba0c0c0bb801f0cbe0b040fd420588663dea0fdc64906da3db4494892d0d3e090448c41f382ba03e4022801f1571076e1b5864306d1019e23e806682ef076c109815d01f21d540f9820503f61f8c00f81771239084e18682f8840b057400f80f9008a1e54738875506da206c0a9843b037107ee07c815d0eaa007c0228795054607ce08e82f903cb19741a641db8cb60be20aec15d024d069e0d3843d086237a20d3cdf1086a42220bbc9c903b627120b6c1c50956119a0b4c2311b51057607c82f9005a04a404e846b02460cd412f812f0baa1d2c22d865b02ba05a421a823b0f1e40020b4c0fb1bda37bc6ee86150bde11f424e879d0fb207943278db9051221ea0aec0f90252097c016812f0e9602fc235843d0862) (q (ReplayFast.packedGroup 6 0xafc08e80ab01960d64029836b008e00e418c827500a3018c002404984be003402b83210156009c087914d019a0d640ab836906ca011e34f81b8801b015c02e800f064202ac258800d00a200fc0238049027e035403f807b021e06640cd815706d60b4c04481611b4d022606a841d08be03e416a8da880ff097c15b405780ba003c1908129024a2d540348043005a014403f808f0112097c02b40898112022a047c02d00ba003c12f81ee811738942208e1e80ff01740078129024a01a41908b5500a200b4021807b00ae01fc0448e1f083a3882044c273002901fe7df841d1f8d015e016812900ba003c092806900a2028c0b0805680cf0da40b8805280c709240e040579c6a107471c403d838e015c20584cd0982132c190800716aa0aa423380bf05ee016434c8c0b19be31fc01e82db04de2a1202bc40b038e130419092b3070a001c23380b5148604a41f68092807b080c1eb832106d600dc01e802d04be014e04e841d088240da01ec321007a024c036819c807b01741918007031604a4093816d175605fa01bc007003600dc13f802d015a1d2c260805d04060c8c32e80ad0f6e0f5c1b58015053e119c30e826f18fd00de00d87b707ae0dac01b8707007a017403d865d0cb60c4c8a68057083a0c9c0294057804240c2029d025207e40ec7d4903d207217b40fb85cf0cce117c13787d2807b006c28f403b9e9e10747a8403780f6055a017c01b1ece00bc093872303c500be7b185c51eca1854029806b00da01a47a1881b00c601bc04f40218d360f5c00d851f00f6017432e865b004200bc1b5803700763d747b18f65007a203c029c0931e5a00fc064403d8c2a11f42f98353013e0bfc3c991fb0562193a01dc69b007601dc407809300a205fa01dc35305620ad401d82210126014400a403b923a077c4c7403787ae0dac02e865b00f6049c0f18037056a00f401d85ff00e608ac309820f002900f61eb823b1b9a375423e887e806f049c0728bfd052a08a2017c01b0a3e017432d865d00f60f5c0178699006e0f6c0f14037806e0cac89b83d106a500de06385ff031d00be03d801b02ae3d3c8128019005e01b42ff9329068201dc0f880aa805f40b4815807b204a11f400d815700320cac1998fe900d605645a5828d068200fc1198ac680430f5c1b4817102ae1fc400c8cb300ad006e190801b006e0084017827f00f60ce402981af03521fc40ad803d1046015c32d821880af0d5477d9025205a3fa4158830909d6019a01ec27f2062303419c803d0bf608e47ff403d8c262a342eb803d1cee023a029c037067200bc03d832104fe008400d81e302ae0f6c41186ab019900ee6da84351fed00be0108037064200bc044803b1cba459c2d191d5033900ee12f80370672008400d8031012e1aac41181fb20e500be0ff8321006e008409380a50b462f842574021807600dc00d832100a602940ff81af0352022c075809d005e14cc29c82e705ca0bac70486650cc601fc323802105f616dc300832a805f0c8405281ff0352022c0d7802f0a7615041918e090cca198c01085b724260caa010c2cd236e0f3c5d58021092900be0458089014a001c17880af00ae197c01780b7059e030c8cb92090291030e2a386730cde46dc12b8298816f0a3c9099173065500be092802f03ea1fec2a684a1065502be1ba8e95015e0ca42a184571c120522057c11d09290296016841280a700ec01b8321014a04a4093814b03fe014c2ed854907b2197a052c5a50b4600ec01b801b064206bc0d4832d014a014c2ed865f0caa052c0b240a58062025c04e80a508661ae40a59062814b02942f0829d1f7902962d3833920e202942ee865f0cca484c1898257109a242a052c2451f79027681484332049025e0f683db086640a201dc0370672006c190827f007606bc0d482670ba639dc2eb803d0216023e4858fc1048a40ba01ec2e706262a0201dc07b064209fc01b801b02ae00f41338153007500f6190827f003601ec01b81570252049c04e817502de00a4024803b84a209146d3403783660c8401b8053007a01ec01d835d0d561174066403d824e009c1538e8b001e197a01dc321006e014c0d9807b01ee00f40a24037836604a419080bd006e00ec18680e8807700dc0d98127061a09a201bc1b3025202f405f8321007639748b88036807700ec0d9812908d6023c03d8096811f06cc0ff403b836604a405e8127064200dc976803b02160a9c32f83130ff6059a01dc1b3025202f4190841325da0d7456680a508ba07cc6fb82471fc100de0d98129017e06ac19080af160e0ae412f8027007a0d7496a81cd02fe453441180cc80370c841fe841d0886023c12f801b08e6161c58380bd006e06cc0d58127022e4b541b0835d039a207c188817f01f2045201bc3fd011e006c23980bd016e2c1c2c3825f0886107401b8dc3019e0ff45728026806f06bc0d4811d029204d496a83790702084408583e302c6001200dc0c30642023c12f8441083a0ff40038187006e009c6858f6f036602240d781a9011640dc0ae8f0f07b604ac332833900360c4c1228239069e079c7e2900315ba4b342f08e68806f030c190808f04be110c20e803b025200dc0d88d7d01b20ff402492d3146e45fc06680b106ba12e418340d9806e06c420e808f0642097c061803b08860ff407c80150586) (ReplayFast.packedGroup 6 0x1e3c1514011801204bc17c865b061a007c0d185d519ea00443094013855a22ba008c5ff014d003e9808119021210c46b8400d8346053c09740098012007c982842680130024917931d14a1002600f805e8003002400d800d005a0002006c00900360c840068897001e004c013400f912e1a7c00b400d801a002400d8321030e0e2c98e800f06720d841b88003023623bc058400f8036225c006869f263a061c1c5800906420334355833f001d0036004801b00190026181801103660c840228197003600bc010800900460c8c1758339035200c419f8141067a4a8c0348033242e00a2018c8970642003c0964011803600bc0108009004606cc19c81a9064200c432e8473007e3ab41958033067a0044007c00f112d00ce03480f28063225c34f803a804706cc19c832108521aac0a5833f22ce44448a6802280130c841f7802f03660ce400d800908521aac0a5833f2222453401b40098642008400d80d7005e06cc19c8897035200e401886770d3e0fbc27b8009006500ee01d8433083a0aca01dd06308824242004c0090076418c81f845f02360f6c47c403b801210cc20e86c519fe40c47858c0d02361fa43f584e909ce23f445c87a70a5d00c619081b3035200e41f7803103920742018c321036606a401c83ef0062002435a803a80630c841f781a903ae0cfc03a803080730fbc44b832d01d61f8c9668101006211b4096817302220cf42298d54806322e40468121009a00cc19e845305250086181801b03660ce444b81a9064200c4010830f067a0bc417283ef037e114c054869f1c8a426c83e811108322412010c1a9112e0c84007889700420022018c01b03660ce444b83210d56052c19f916700f2003e076844d001d008e0f380310046013201bc1e703aa00c2017c01b06420b9c18982f1050a1122008c02f0011000644b869f001a005c008811f0d56000419f8023889a03b200bc0e1002d004601b800d112e0c84011800f00020ce43558361019a00444778e5d23a217fc2514023912e00dc19082e5061e0cfc17886ab019a004472e92ed0cba012c06a8283004600540b58881121a19ec489400f81da0a2c2ba816b04c222d2006c00d039200248a6800e801b038498e800c806f0c8401692cd084a00dc09487d10c1e009a01bc02d06424b348e38425112e1a7c3078010805f048422680b2805b0c841728313050a0bc2015c30d13e9003e0078435082e3dba006c00d032900865ef8ede803301cc0784013881a052c34f801183e637dc21a9090800f147c002c3210022001c00280950026005e98e90b10575004e0038321000a0254013914d0199004600281c8801b105c0c040078642001404a84c1001a0c8c44b8007061a004420580b50026005c096800d000e13040088321000a02541868323081602d40098017229a42c40074017828605e41b4817108ba0682009c0850106227a008c3210156021419080ab001a0c3400280950022070c5b54011800a003419180070022130418a800d000e0c8c2a68005002622e42668321012a035c06a912f01560c34265818d08c6005c6b28d690286066c3e48d6703b206da00bc005002622e40068321012a035c06a8463086635ac8e8874b0b5a3932009c005001a0c8c00380d7064202ac186809508da07a40098b6b086636640c8895c80270c8405581e916d636543e4810d0023012c26083150a9a0544475400d800a11241908005012a102400686130bf217fc9978a730411003e6cc84331b2900360028321012a00348da84fc801b026400684351bf100362198098800b071c0068007001e04940088151024e00fc1908019068e0afc049806d017e097c02e84f700260014160892d12521a7c1c880210cb60a8c00b402188ee42440a58214802f28a4135891c800b004c0928127007e00641a382bf012601b402e80170cb62fa415180050042027c40d8a2902be2a0c15a8aba804306e40f88a290462057c77a4017824a049c01f8019068e0afc009809300da00c4023803902963a540284013861a0172008c00f024a0c8400680bf00ba0df42a5805901a6187c678930b099600f418681b6801f097c0068321001e0df40e2854b00b203f430f812919e24c2c1a080bf0622132c01e8071036e030403e400f80ba0c34008800d04be01740e3832109ee105400b811d00d22d541cf91f9005a187c32e863f0062223c33b8137001e01dc0bf89fd00c21b643fe87150026066c971400f82fa003c010883d03e206241c88f0e804300841d483f7037206248b291090101008649689290ae60d542f3400f93fa018436c87f70ffa430438a800f004225e45a7893880430d6402a40178022001c00681c70252108c073815104be003409480bf017a0c84013914d019a043c0bf80168023097c02e8007001a071c19083150962004400c84ab16aa153405f831102da11a4013830d229a033408780170042110c04482d3006d005e4118365001f011c34f8978801b01740078007038e0c5402b800d098244bc01684110b4a051c050854c801b0174186832100ae003402480ab00ba003c8d4804100a6453408e865b012601b4151806f002e006415f80cb0176002440d88cb0656076c56482e9005e107422f8e5100563dca029c09300de00648d482bf015600c418b844b1112024c0378067006201b400b80192352)))) (q (q (ReplayFast.packedGroup 4 0x109431f822510c6005400988b480170ce4005400d8226090a005c00100160fec006800b8002007c44b800f001644bc0df8011025e01141f78411012203bc2ef806b00da31ec106824d05ae23a42368aec802344bc3aa91d10bfe0aba005c00f00020024008800b003e225c00f8045012201b4035819d015a1fd41d5863f027a0e4419b400b80220114005401180020024007812f03ca069a007c001003e46d48e98a5304963974056814d1d9e06ea006c001001a007c004829b0652003c1b9804306ee08bc17c831301c606fc043803501ba036c00e8ee4801f007c93c809b00de01a40df8087067a03b2006c1a303d61f6c0de400b80020a6c17c8009009e1d2c32e91388013000400f8009001600340718123066a225c701810505f20c340078439020e009445a83db04b9003e00784310409003e1688f6c801b002c01f800d25da003c1728183168a0bb2007c00b007e007c0628090801b45341a8800b0012007c17c830d112e196c701801b0259002e00f8009034611ac006804b025e4bb41a882f90cb6004405c800f01ea461400c87cd18c2390c005400f801204bc17c865b061a007c0d1889700964bb41a885d5001e005c00d80230bfe01943e38020804700240d191d1025d008640d88b5118e06b446e401b803e03b421c805a802f) (ReplayFast.packedGroup 3 0xc0058a1b0206285a005c00d1429000e173800505e215a400584f700220ce453f800306620ecc1e48677016625fa008c00f001a0d0c0fc83a900220d5c0688227142d00465308b2d04f62cba006c00500b90026000800880170be4002c00d061a285c002810313e9001650a830d0016003c1d4830f000a037a007c0011251002e18980010056003c4c3800b16b1003e015839d0002285c10b8928801b0c4c50d400b842e0e7450d4009942e002c0048928801725d46808a6080130d5c6808227073a29da000c00b0002002417c800f004a068c097865d069a44bc006400f8606000400f8213001206141a687c9084e)) (q (ReplayFast.packedGroup 2 0x160008007003d000e0018009061e001417882e5089100260008929000600244cd8d01142d00264cd81dd1175000e007800d0016000c0048339034a0cc450b8a150d3e286c0308c2a8013000c002800b068a003c1d480088017003450a800b000600340028a0b13ea286c07f867b17260bbc11f907a8017) (q (ReplayFast.packedGroup 1 0x21498e8ddc800700140008095025e225c21d8085000648bc3e48def090235ca006c0050002227a005c44d00050026002889702d6000a003c001000d) (ReplayFast.packedGroup 0 0xb001a001c0028001012a000c44b80090876)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31561 : (runProg 6 (evenMask 217) (s31561,get4 s31561 0) p31561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h40 h60 h63 h64 h78 h80 h84 h88 h100 h103 h104 h107 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,Z7598,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R Z6174 u80 80),Z1734,Z1734⟩,⟨(R u113 Z2612 113),(R Z6877 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u20 Z158 20),(R Z4392 u103 103),Z7777,(R u20 Z158 20)⟩,⟨(R Z1143 u88 88),(R Z5423 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z1987 40),Z6360,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2965,Z7142,Z2965,Z2965⟩⟩,⟨⟨(R u24 Z359 24),Z4854,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1368,(R Z5657 u107 107),Z1368,Z1368⟩,⟨(R u60 Z2248 60),Z6562,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u120 Z3310 120),Z7351,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z562 u107 107),(R (R Z5015 u100 100) u107 107),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u93 Z1489 93),Z5996,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6759,Z2435,Z2435⟩,⟨Z3620,(R Z7472 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4052 u14 14) u78 78),(R Z7631 u64 64),(R u65 Z29 65)⟩,⟨Z979,(R (R Z5176 u14 14) u78 78),Z979,Z979⟩,⟨Z1789,(R Z6232 u64 64),Z1789,Z1789⟩,⟨Z2742,Z6950,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z227 65),Z4740,Z7821,(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),(R Z5466 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u40 Z2055 40) u56 56),(R Z6400 u64 64),(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7197 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4909 u14 14) u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1400,(R (R Z5709 u100 100) u103 103),Z1400,Z1400⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),Z6630,(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,⟨Z3359,Z7386,Z3359,Z3359⟩⟩,⟨⟨Z582,(R (R Z5068 u14 14) u78 78),Z582,Z582⟩,⟨(R u29 Z1507 29),Z6036,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2505 49),(R (R Z6792 u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3691,Z7498,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4150 u14 14) u78 78) u100 100),(R Z7704 u64 64),(R u65 Z63 65)⟩,⟨(R u20 Z998 20),Z5230,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u40 Z1829 40),Z6274,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2777,Z7025,Z2777,Z2777⟩⟩,⟨⟨Z292,(R (R Z4763 u14 14) u78 78),Z292,Z292⟩,⟨(R u29 Z1255 29),(R (R Z5543 u100 100) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2164,Z6442,Z2164,Z2164⟩,⟨(R u60 Z3068 60),Z7263,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z483,(R Z4931 u107 107),Z483,Z483⟩,⟨(R u20 Z1421 20),(R (R (R Z5762 u100 100) u103 103) u107 107),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2321 109),Z6674,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R Z7412 u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6084,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2522,Z6829,Z2522,Z2522⟩,⟨Z3762,Z7528,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4184 u14 14) u78 78),Z7738,(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R Z5260 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1937 40),(R Z6322 u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z7085,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z328,(R Z4816 u100 100),Z328,Z328⟩,⟨Z1337,Z5603,Z1337,Z1337⟩,⟨Z2197,Z6524,Z2197,Z2197⟩,⟨Z3195,Z7307,Z3195,Z3195⟩⟩,⟨⟨Z522,Z4979,Z522,Z522⟩,⟨Z1451,Z5956,Z1451,Z1451⟩,⟨(R u109 Z2358 109),Z6713,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3559,(R Z7447 u80 80),Z3559,Z3559⟩⟩,⟨⟨Z784,(R (R Z5127 u14 14) u78 78),Z784,Z784⟩,⟨Z1645,Z6130,Z1645,Z1645⟩,⟨(R u113 Z2557 113),Z6851,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3824,Z7555,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R Z7604 u64 64),(R u1 Z12 1)⟩,⟨(R u20 Z894 20),(R (R (R Z5155 u14 14) u78 78) u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1755,Z6184,Z1755,Z1755⟩,⟨(R u113 Z2616 113),Z6887,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z172,(R Z4522 u103 103),(R Z7781 u64 64),Z172⟩,⟨Z1148,(R Z5437 u107 107),Z1148,Z1148⟩,⟨(R u40 Z2032 40),Z6368,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2989,Z7156,Z2989,Z2989⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),(R Z4863 u100 100),(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨Z1380,(R (R Z5666 u100 100) u107 107),Z1380,Z1380⟩,⟨(R u60 Z2252 60),Z6576,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,Z7357,Z3319,Z3319⟩⟩,⟨⟨Z566,Z5040,Z566,Z566⟩,⟨(R u93 Z1493 93),Z6010,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2458 u64 64),Z6774,(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3637,(R Z7477 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4123 u14 14) u78 78),Z7691,(R u65 Z34 65)⟩,⟨(R Z984 u84 84),Z5208,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6240,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2757 u56 56),Z6961,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z247,Z4749,(R Z7832 u64 64),Z247⟩,⟨Z1200,(R (R Z5482 u103 103) u107 107),Z1200,Z1200⟩,⟨(R u109 Z2115 109),Z6412,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7205,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z4913 u14 14) u78 78) u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1409,(R Z5719 u107 107),Z1409,Z1409⟩,⟨(R u45 Z2302 45),Z6644,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3376,(R Z7397 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z600,(R (R Z5090 u14 14) u78 78),Z600,Z600⟩,⟨(R u93 Z1530 93),Z6046,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z6797,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3710,Z7513,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4158 u14 14) u78 78) u103 103),Z7718,(R u65 Z67 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R Z5239 u103 103),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1834,Z6286,Z1834,Z1834⟩,⟨Z2787,Z7047,Z2787,Z2787⟩⟩,⟨⟨(R Z297 u78 78),Z4772,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),(R Z5559 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2175,Z6494,Z2175,Z2175⟩,⟨(R (R u60 Z3075 60) u64 64),Z7281,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z499,Z4953,Z499,Z499⟩,⟨Z1425,(R Z5772 u100 100),Z1425,Z1425⟩,⟨(R u109 Z2325 109),Z6681,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3470,(R Z7419 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z724,(R (R (R Z5109 u14 14) u78 78) u107 107),Z724,Z724⟩,⟨(R u93 Z1580 93),Z6092,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z6837,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3767,Z7535,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4222 u103 103),Z7750,(R u65 Z115 65)⟩,⟨(R u24 Z1098 24),Z5266,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1960,(R Z6330 u80 80),Z1960,Z1960⟩,⟨(R u113 Z2921 113),Z7090,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z334,(R Z4830 u103 103),Z334,Z334⟩,⟨Z1348,(R (R Z5611 u100 100) u107 107),Z1348,Z1348⟩,⟨Z2207,Z6534,Z2207,Z2207⟩,⟨Z3206,Z7313,Z3206,Z3206⟩⟩,⟨⟨Z534,Z4991,Z534,Z534⟩,⟨(R (R Z1464 u84 84) u124 124),Z5966,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2382,Z6722,Z2382,Z2382⟩,⟨Z3572,(R Z7451 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z794,(R (R Z5131 u14 14) u78 78),Z794,Z794⟩,⟨(R (R Z1656 u80 80) u88 88),Z6142,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z6855 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3858,Z7578,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3980 u14 14) u78 78),Z7616,(R u65 Z21 65)⟩,⟨(R Z930 u84 84),(R (R Z5160 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1761 u100 100),Z6198,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6922,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4558 u100 100) u103 103),Z7785,(R (R Z190 u84 84) u100 100)⟩,⟨Z1161,Z5445,Z1161,Z1161⟩,⟨(R u40 Z2039 40),Z6382,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2993 u124 124),Z7177,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4878 u103 103),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1385,(R Z5674 u107 107),Z1385,Z1385⟩,⟨(R u60 Z2259 60),Z6584,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3328,Z7365,Z3328,Z3328⟩⟩,⟨⟨Z570,(R (R Z5060 u14 14) u78 78),Z570,Z570⟩,⟨(R u93 Z1497 93),Z6020,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2484 u80 80),(R Z6782 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3644,(R (R Z7485 u64 64) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4134 u14 14) u78 78),Z7695,(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z990 20) 24),(R Z5216 u107 107),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1821,Z6252,Z1821,Z1821⟩,⟨Z2768,Z6987,Z2768,Z2768⟩⟩,⟨⟨Z270,(R (R Z4755 u14 14) u78 78),Z7844,Z270⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z5524 u103 103),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2136,Z6424,Z2136,Z2136⟩,⟨(R u60 Z3054 60),Z7242,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4919 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R Z5727 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3386,(R Z7402 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z607,(R (R (R Z5094 u14 14) u78 78) u103 103),Z607,Z607⟩,⟨(R Z1552 u78 78),Z6058,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2513 113),(R Z6805 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3729,Z7518,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4164 u14 14) u78 78),Z7725,(R u65 Z71 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R Z5248 u100 100),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1871,(R Z6298 u80 80),Z1871,Z1871⟩,⟨(R u120 Z2817 120),(R Z7073 u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z308,Z4779,Z308,Z308⟩,⟨Z1304,(R Z5572 u107 107),Z1304,Z1304⟩,⟨Z2182,Z6508,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7296 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z506 u78 78),Z4964,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1429 60),(R Z5796 u107 107),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2330 45),Z6690,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3496,(R Z7435 u80 80),Z3496,Z3496⟩⟩,⟨⟨Z750,(R (R Z5116 u14 14) u78 78),Z750,Z750⟩,⟨(R u93 Z1591 93),Z6108,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),Z6842,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3811,Z7546,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4334,Z7756,(R u65 Z125 65)⟩,⟨(R u24 Z1109 24),(R Z5272 u100 100),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R Z1972 u104 104),(R Z6340 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2934 113),Z7100,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4839 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1354,(R Z5619 u107 107),Z1354,Z1354⟩,⟨Z2213,Z6546,Z2213,Z2213⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7318,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z543,Z5000,Z543,Z543⟩,⟨(R u29 Z1473 29),Z5976,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),Z6739,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3589,(R Z7456 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R Z798 u14 14),(R (R (R Z5138 u14 14) u78 78) u100 100),(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6150,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6868 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3864,Z7584,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,Z7621,(R u65 Z25 65)⟩,⟨Z934,(R (R (R Z5167 u14 14) u78 78) u103 103),Z934,Z934⟩,⟨Z1774,Z6216,Z1774,Z1774⟩,⟨(R u113 Z2713 113),(R Z6944 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z194,(R Z4624 u103 103),Z7794,Z194⟩,⟨Z1187,(R Z5458 u107 107),Z1187,Z1187⟩,⟨(R u40 Z2048 40),Z6392,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2998 u124 124),(R Z7192 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),(R (R Z4904 u14 14) u78 78),(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨Z1393,(R (R Z5681 u103 103) u107 107),Z1393,Z1393⟩,⟨Z2281,Z6592,Z2281,Z2281⟩,⟨Z3339,Z7377,Z3339,Z3339⟩⟩,⟨⟨Z576,(R (R Z5064 u14 14) u78 78),Z576,Z576⟩,⟨(R u29 Z1501 29),(R Z6028 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R Z6787 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3651,Z7491,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4142 u14 14) u78 78),Z7700,(R u1 Z43 1)⟩,⟨(R u24 (R u20 Z994 20) 24),Z5226,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R u40 Z1825 40),Z6260,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u120 Z2773 120),Z7004,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z283,(R (R Z4759 u14 14) u78 78),Z283,Z283⟩,⟨(R u24 Z1215 24),Z5535,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2156,Z6432,Z2156,Z2156⟩,⟨(R u60 Z3061 60),Z7252,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z469,Z4926,Z469,Z469⟩,⟨(R u60 Z1417 60),Z5745,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2317 109),Z6664,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R Z7407 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5100 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1556 29),Z6066,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z6811,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3756,Z7522,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4170 u14 14) u78 78),(R Z7732 u64 64),(R u1 Z91 1)⟩,⟨Z1042,Z5253,Z1042,Z1042⟩,⟨(R Z1920 u103 103),(R Z6310 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2868 120),(R Z7079 u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z321,(R Z4803 u100 100),Z321,Z321⟩,⟨Z1323,Z5591,Z1323,Z1323⟩,⟨Z2186,Z6516,Z2186,Z2186⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7302 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z512,(R Z4971 u103 103),Z512,Z512⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5826 u103 103) u107 107),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2335 45),(R Z6700 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3506,(R Z7442 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5120 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u24 Z1620 24),Z6118,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2553 113),Z6846,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3818,Z7550,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4378,Z7766,(R u65 Z129 65)⟩,⟨Z1138,(R Z5292 u107 107),Z1138,Z1138⟩,⟨(R Z1976 u104 104),(R (R Z6348 u64 64) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z2957 60),Z7132,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4850,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1358,Z5645,Z1358,Z1358⟩,⟨Z2243,Z6554,Z2243,Z2243⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7330,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z555,(R Z5006 u107 107),Z555,Z555⟩,⟨(R u93 Z1485 93),Z5988,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6753,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3614,(R (R Z7460 u64 64) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5142 u14 14) u78 78) u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6162,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6873 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3874,Z7590,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,Z7599,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5150 u14 14) u78 78) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z6178,Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R Z6882 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u20 Z160 20),Z4426,Z7778,(R u20 Z160 20)⟩,⟨(R Z1144 u88 88),(R Z5425 u107 107),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,Z6362,Z1996,Z1996⟩,⟨Z2978,Z7143,Z2978,Z2978⟩⟩,⟨⟨(R u40 Z360 40),(R Z4859 u100 100),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1369,Z5658,Z1369,Z1369⟩,⟨Z2249,Z6564,Z2249,Z2249⟩,⟨(R (R Z3313 u124 124) u127 127),Z7353,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z563 u107 107),(R Z5021 u103 103),(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u93 Z1490 93),Z6004,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u40 Z2446 40),Z6765,(R u40 Z2446 40),(R u40 Z2446 40)⟩,⟨Z3632,(R (R Z7473 u64 64) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4062,(R Z7632 u64 64),(R u65 Z30 65)⟩,⟨Z980,(R (R (R Z5178 u14 14) u78 78) u107 107),Z980,Z980⟩,⟨Z1791,(R Z6234 u80 80),Z1791,Z1791⟩,⟨Z2743,Z6952,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z232 65),Z4742,Z7825,(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),(R (R Z5467 u100 100) u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u40 Z2056 40) u56 56),Z6406,(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u60 Z3009 60),(R Z7199 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4910 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1406,(R Z5712 u100 100),Z1406,Z1406⟩,⟨(R (R Z2294 u100 100) u124 124),Z6632,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3372,(R Z7387 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z593,(R (R Z5071 u14 14) u78 78),Z593,Z593⟩,⟨(R u29 Z1509 29),Z6038,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),Z6793,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3696,Z7499,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4151 u14 14) u78 78) u100 100),Z7712,(R u65 Z64 65)⟩,⟨(R u20 Z999 20),Z5233,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u40 Z1830 40),Z6278,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2779,Z7029,Z2779,Z2779⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4766 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1278,(R Z5544 u100 100),Z1278,Z1278⟩,⟨Z2165,Z6444,Z2165,Z2165⟩,⟨(R u60 Z3072 60),(R Z7264 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z488,Z4932,Z488,Z488⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5763 u100 100) u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2322 109),Z6676,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R Z7413 u80 80),Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5106 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z6086,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),Z6830,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3763,Z7532,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4194,Z7739,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z5261,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1940 40),(R Z6324 u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z7086,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z329,(R Z4818 u103 103),Z329,Z329⟩,⟨Z1344,Z5606,Z1344,Z1344⟩,⟨Z2198,Z6525,Z2198,Z2198⟩,⟨Z3197,Z7309,Z3197,Z3197⟩⟩,⟨⟨Z530,Z4980,Z530,Z530⟩,⟨(R (R Z1461 u84 84) u124 124),Z5958,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2360 109),Z6714,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3563,(R Z7448 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z785,(R (R (R Z5128 u14 14) u78 78) u100 100),Z785,Z785⟩,⟨(R (R Z1653 u80 80) u88 88),Z6132,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6852,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3825,(R Z7556 u64 64),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,Z7612,(R u1 Z18 1)⟩,⟨Z908,(R (R (R Z5157 u14 14) u78 78) u103 103),Z908,Z908⟩,⟨Z1756,Z6190,Z1756,Z1756⟩,⟨(R u113 Z2617 113),Z6907,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z178,Z4546,Z7782,Z178⟩,⟨(R u24 Z1154 24),Z5438,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u40 Z2034 40),Z6376,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2990,Z7165,Z2990,Z2990⟩⟩,⟨⟨(R u24 Z365 24),Z4869,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1382,(R Z5667 u100 100),Z1382,Z1382⟩,⟨(R u60 Z2254 60),Z6578,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3320,Z7360,Z3320,Z3320⟩⟩,⟨⟨Z567,(R Z5042 u107 107),Z567,Z567⟩,⟨(R u93 Z1494 93),Z6012,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2467,Z6777,Z2467,Z2467⟩,⟨Z3639,(R (R Z7478 u64 64) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4124 u14 14) u78 78),Z7692,Z35⟩,⟨(R Z985 u84 84),Z5211,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6242,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u120 Z2762 120),Z6982,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z263,(R (R Z4751 u14 14) u78 78),Z7835,Z263⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5494 u107 107),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u109 Z2116 109),Z6414,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7206,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4914 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,Z5720,Z1410,Z1410⟩,⟨(R u45 Z2305 45),Z6648,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3382,(R Z7398 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z601,(R (R Z5091 u14 14) u78 78),Z601,Z601⟩,⟨(R u93 Z1531 93),Z6048,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6800,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3716,Z7515,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4159 u14 14) u78 78) u103 103),Z7720,(R u65 Z68 65)⟩,⟨(R u20 Z1003 20),Z5240,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u40 Z1835 40),(R Z6292 u64 64),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u63 Z2801 63),Z7054,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z298 u78 78),Z4773,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z5560 u103 103) u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,Z6496,Z2176,Z2176⟩,⟨(R (R u60 Z3077 60) u64 64),Z7285,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z500,Z4955,Z500,Z500⟩,⟨(R u60 Z1426 60),(R (R Z5774 u100 100) u107 107),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2326 109),Z6682,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3472,(R Z7421 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z729,(R (R Z5110 u14 14) u78 78),Z729,Z729⟩,⟨(R u93 Z1581 93),Z6096,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R Z6838 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3769,Z7536,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4314,Z7751,(R u65 Z116 65)⟩,⟨Z1102,(R (R Z5269 u100 100) u103 103),Z1102,Z1102⟩,⟨Z1968,(R Z6332 u80 80),Z1968,Z1968⟩,⟨(R u113 Z2927 113),Z7091,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z340,Z4831,Z340,Z340⟩,⟨Z1351,(R Z5615 u100 100),Z1351,Z1351⟩,⟨Z2209,Z6536,Z2209,Z2209⟩,⟨Z3207,Z7314,Z3207,Z3207⟩⟩,⟨⟨Z536,(R Z4992 u100 100),Z536,Z536⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5970 u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2383 45),Z6725,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3575,(R (R Z7452 u64 64) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z795,(R (R (R Z5132 u14 14) u78 78) u107 107),Z795,Z795⟩,⟨(R (R Z1657 u80 80) u88 88),Z6144,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z6863,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3859,Z7579,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R Z7617 u64 64),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),(R (R Z5163 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1762 u100 100),Z6210,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6923,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4560 u100 100) u103 103),(R Z7786 u64 64),(R (R Z191 u84 84) u100 100)⟩,⟨Z1167,(R Z5446 u103 103),Z1167,Z1167⟩,⟨(R u40 Z2041 40),Z6384,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2994 u124 124),Z7183,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),(R Z4881 u103 103),(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨Z1388,Z5675,Z1388,Z1388⟩,⟨(R u60 Z2261 60),Z6586,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3331,Z7367,Z3331,Z3331⟩⟩,⟨⟨Z571,(R (R Z5061 u14 14) u78 78),Z571,Z571⟩,⟨(R u93 Z1498 93),Z6022,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6783 u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3645,(R Z7486 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4135 u14 14) u78 78),(R Z7696 u64 64),(R u1 Z40 1)⟩,⟨(R u20 Z991 20),Z5223,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1822,Z6254,Z1822,Z1822⟩,⟨Z2770,Z6990,Z2770,Z2770⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4756 u14 14) u78 78),Z7846,(R Z273 u14 14)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R Z5526 u107 107),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2150,Z6426,Z2150,Z2150⟩,⟨(R u60 Z3055 60),Z7243,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4922,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,Z5733,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3388,(R Z7404 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z611,(R (R Z5095 u14 14) u78 78),Z611,Z611⟩,⟨Z1553,Z6060,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6807,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3733,Z7519,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4166 u14 14) u78 78) u107 107),Z7727,Z87⟩,⟨(R u24 (R u20 Z1007 20) 24),(R Z5250 u103 103),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u45 Z1873 45),(R Z6300 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2820 120),(R Z7075 u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z309,Z4782,Z309,Z309⟩,⟨Z1307,Z5587,Z1307,Z1307⟩,⟨Z2183,Z6510,Z2183,Z2183⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7297 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z507 u78 78),Z4968,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u20 Z1430 20),Z5800,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2331 45),Z6692,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3498,(R Z7437 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5117 u14 14) u78 78) u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),(R Z6110 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z6843,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3813,Z7547,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4336,Z7757,(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),(R (R Z5286 u103 103) u107 107),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1973 u104 104),(R Z6342 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2939 113),(R Z7106 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4841 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1355,Z5620,Z1355,Z1355⟩,⟨Z2214,Z6548,Z2214,Z2214⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7321,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z544,Z5003,Z544,Z544⟩,⟨(R u29 Z1477 29),Z5978,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),Z6741,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3591,(R Z7457 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R Z799 u14 14),(R (R Z5139 u14 14) u78 78),(R Z799 u14 14),(R Z799 u14 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6154,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z6869,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3866,Z7585,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4020 u103 103),(R Z7622 u64 64),(R u65 Z26 65)⟩,⟨Z936,(R (R (R Z5170 u14 14) u78 78) u103 103),Z936,Z936⟩,⟨Z1783,Z6218,Z1783,Z1783⟩,⟨(R u113 Z2719 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4630 u103 103),(R Z7796 u64 64),(R u1 Z195 1)⟩,⟨Z1192,Z5459,Z1192,Z1192⟩,⟨(R u40 Z2052 40),Z6394,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2999,(R Z7193 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u40 (R u24 Z373 24) 40),(R (R Z4906 u14 14) u78 78),(R u40 (R u24 Z373 24) 40),(R u40 (R u24 Z373 24) 40)⟩,⟨Z1394,(R Z5682 u103 103),Z1394,Z1394⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6594,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨Z3351,Z7381,Z3351,Z3351⟩⟩,⟨⟨Z577,(R (R (R Z5065 u14 14) u78 78) u103 103),Z577,Z577⟩,⟨(R u29 Z1502 29),Z6030,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),(R Z6788 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3684,Z7492,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4146 u14 14) u78 78),Z7701,(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z995 20) 24),(R Z5227 u103 103),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1826,Z6266,Z1826,Z1826⟩,⟨(R u120 Z2774 120),Z7007,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z285,(R (R (R Z4760 u14 14) u78 78) u103 103),Z285,Z285⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z5536 u107 107),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2157,Z6434,Z2157,Z2157⟩,⟨(R u60 Z3062 60),Z7255,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z475,(R Z4927 u100 100),Z475,Z475⟩,⟨(R u20 Z1418 20),(R (R Z5753 u100 100) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2318 109),Z6666,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,(R Z7408 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z615,(R (R Z5102 u14 14) u78 78),Z615,Z615⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6078,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3758,Z7524,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4171 u14 14) u78 78),Z7734,(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z5256,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z6312 u80 80),Z1924,Z1924⟩,⟨(R u120 Z2871 120),(R Z7080 u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z322,Z4804,Z322,Z322⟩,⟨Z1327,Z5593,Z1327,Z1327⟩,⟨Z2187,Z6518,Z2187,Z2187⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7304 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z513,(R Z4973 u107 107),Z513,Z513⟩,⟨Z1440,(R Z5838 u107 107),Z1440,Z1440⟩,⟨(R u45 Z2337 45),Z6704,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3540,(R (R Z7443 u64 64) u80 80),Z3540,Z3540⟩⟩,⟨⟨Z776,(R (R (R Z5121 u14 14) u78 78) u107 107),Z776,Z776⟩,⟨(R u24 Z1623 24),Z6120,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2554 113),(R Z6847 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3820,Z7552,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4382 u100 100),(R Z7767 u64 64),(R u65 Z130 65)⟩,⟨Z1139,Z5296,Z1139,Z1139⟩,⟨(R u40 Z1978 40),Z6350,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u60 Z2958 60),Z7138,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z353,(R Z4851 u103 103),Z353,Z353⟩,⟨Z1359,(R Z5653 u100 100),Z1359,Z1359⟩,⟨(R u60 Z2245 60),Z6556,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u120 Z3304 120),Z7343,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z559,Z5007,Z559,Z559⟩,⟨(R u93 Z1486 93),Z5990,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),Z6754,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3615,(R Z7468 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5143 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6164,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6874,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3875,Z7591,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,Z7600,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5151 u14 14) u78 78) u100 100) u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z6180,Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R Z6883 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u20 Z161 20),(R Z4438 u103 103),Z7779,(R u20 Z161 20)⟩,⟨(R Z1145 u88 88),Z5432,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2003,Z6364,Z2003,Z2003⟩,⟨Z2979,Z7152,Z2979,Z2979⟩⟩,⟨⟨(R u24 Z361 24),(R (R Z4860 u100 100) u103 103),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1370,(R Z5663 u100 100),Z1370,Z1370⟩,⟨(R u60 Z2250 60),(R Z6568 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3317,Z7355,Z3317,Z3317⟩⟩,⟨⟨(R Z564 u107 107),(R (R Z5030 u103 103) u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1491 93),Z6006,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u40 Z2450 40),Z6768,(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3633,(R Z7474 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4066,Z7688,(R u65 Z31 65)⟩,⟨Z981,(R (R (R Z5181 u14 14) u78 78) u107 107),Z981,Z981⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R Z6236 u80 80),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨Z2752,Z6953,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z233 65),(R Z4743 u103 103),Z7828,(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),(R Z5473 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,⟨(R u63 Z3018 63),(R Z7200 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z4911 u14 14) u78 78) u100 100),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1407,(R Z5717 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6634,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3373,Z7390,Z3373,Z3373⟩⟩,⟨⟨Z595,(R (R Z5088 u14 14) u78 78),Z595,Z595⟩,⟨(R u93 Z1527 93),(R Z6042 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z6795,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3707,(R Z7500 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4152 u14 14) u78 78) u100 100),Z7715,(R u65 Z65 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R Z5237 u100 100),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u40 Z1831 40),Z6280,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2780,(R Z7036 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z295 u78 78),Z4769,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z5545 u100 100) u107 107),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,(R Z6446 u64 64),Z2166,Z2166⟩,⟨(R (R u60 Z3073 60) u64 64),Z7272,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z489,Z4935,Z489,Z489⟩,⟨(R u60 Z1423 60),(R (R Z5766 u100 100) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2323 109),Z6678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3465,(R Z7416 u80 80),Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6088,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2527 49),Z6833,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3764,Z7533,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4198,(R Z7740 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R Z5262 u107 107),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,(R Z6326 u80 80),Z1943,Z1943⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z7088,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z331,Z4821,Z331,Z331⟩,⟨Z1346,(R (R Z5609 u100 100) u103 103),Z1346,Z1346⟩,⟨Z2199,Z6528,Z2199,Z2199⟩,⟨Z3202,Z7310,Z3202,Z3202⟩⟩,⟨⟨Z531,(R Z4983 u103 103),Z531,Z531⟩,⟨(R Z1462 u124 124),Z5960,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2361 109),(R Z6716 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3564,(R Z7449 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z786,(R (R Z5129 u14 14) u78 78),Z786,Z786⟩,⟨(R Z1654 u88 88),Z6134,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2574,Z6853,Z2574,Z2574⟩,⟨Z3830,Z7559,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3978 u14 14) u78 78),Z7614,(R u65 Z19 65)⟩,⟨Z926,(R (R Z5158 u14 14) u78 78),Z926,Z926⟩,⟨(R Z1759 u100 100),Z6192,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2626,Z6908,Z2626,Z2626⟩⟩,⟨⟨(R Z188 u84 84),(R Z4554 u100 100),Z7783,(R Z188 u84 84)⟩,⟨(R u24 Z1155 24),Z5441,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u40 Z2035 40),Z6378,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2991,(R Z7169 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u40 Z366 40),(R Z4876 u103 103),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1383,(R Z5670 u100 100),Z1383,Z1383⟩,⟨(R u60 Z2256 60),Z6580,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3321,Z7363,Z3321,Z3321⟩⟩,⟨⟨Z568,(R (R Z5058 u14 14) u78 78),Z568,Z568⟩,⟨(R u93 Z1495 93),Z6014,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2473,(R Z6779 u80 80),Z2473,Z2473⟩,⟨Z3641,(R Z7481 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4130 u14 14) u78 78),Z7693,(R u1 Z36 1)⟩,⟨(R Z986 u84 84),Z5213,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z1819 40),Z6244,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u120 Z2763 120),Z6983,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4753 u14 14) u78 78),Z7840,(R Z268 u14 14)⟩,⟨(R u24 Z1203 24),Z5516,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2128 109),Z6416,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3049 u107 107) u124 124),Z7208,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4915 u14 14) u78 78) u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R Z5725 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2306 45),(R Z6652 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3384,(R Z7400 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z605,(R (R (R Z5092 u14 14) u78 78) u100 100),Z605,Z605⟩,⟨(R u93 Z1533 93),Z6050,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6803,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3719,Z7516,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4160 u14 14) u78 78) u103 103),Z7721,(R u65 Z69 65)⟩,⟨(R u20 Z1004 20),Z5242,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u40 Z1836 40),(R Z6294 u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2807 63),(R Z7068 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4774 u100 100),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1293 93),(R Z5561 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,Z6498,Z2177,Z2177⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7291 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z501,Z4957,Z501,Z501⟩,⟨(R u20 Z1427 20),(R (R Z5777 u100 100) u107 107),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2328 109),Z6684,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,(R (R Z7422 u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z747,(R (R Z5113 u14 14) u78 78),Z747,Z747⟩,⟨(R u93 Z1582 93),(R Z6100 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),Z6839,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3771,Z7537,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4318,Z7752,(R u65 Z117 65)⟩,⟨(R u24 Z1107 24),(R Z5270 u100 100),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,(R Z6334 u80 80),Z1969,Z1969⟩,⟨(R u113 Z2928 113),Z7092,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,Z4833,Z343,Z343⟩,⟨Z1352,(R Z5617 u103 103),Z1352,Z1352⟩,⟨Z2210,Z6542,Z2210,Z2210⟩,⟨Z3208,Z7316,Z3208,Z3208⟩⟩,⟨⟨Z539,(R Z4994 u103 103),Z539,Z539⟩,⟨(R u29 Z1468 29),(R Z5972 u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2384 45),Z6726,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3578,(R Z7454 u80 80),Z3578,Z3578⟩⟩,⟨⟨Z796,(R (R Z5133 u14 14) u78 78),Z796,Z796⟩,⟨(R (R Z1658 u80 80) u88 88),Z6146,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6864,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3860,Z7581,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,Z7618,(R u65 Z23 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5165 u14 14) u78 78) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R Z6932 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4592 u103 103),Z7789,(R (R Z192 u84 84) u100 100)⟩,⟨Z1174,(R Z5456 u103 103),Z1174,Z1174⟩,⟨(R u40 Z2043 40),Z6386,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2995 u124 124),(R Z7188 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u24 Z370 24),Z4887,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1389,Z5678,Z1389,Z1389⟩,⟨(R u60 Z2262 60),Z6588,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3333,Z7368,Z3333,Z3333⟩⟩,⟨⟨Z572,(R (R Z5062 u14 14) u78 78),Z572,Z572⟩,⟨(R u93 Z1499 93),Z6024,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6784 u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3647,(R (R Z7487 u64 64) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4138 u14 14) u78 78),Z7698,(R u1 Z41 1)⟩,⟨(R u20 Z992 20),Z5224,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u40 Z1823 40),Z6256,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u120 Z2771 120),Z6996,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z276,(R (R Z4757 u14 14) u78 78),(R Z7851 u64 64),Z276⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5527,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2151,Z6428,Z2151,Z2151⟩,⟨(R u60 Z3056 60),Z7248,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z455,Z4923,Z455,Z455⟩,⟨(R u20 Z1415 20),Z5736,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2315 109),Z6660,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3390,(R Z7405 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5096 u14 14) u78 78) u107 107),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1554 29),Z6062,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6808,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3735,Z7520,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4167 u14 14) u78 78) u107 107),Z7730,Z88⟩,⟨(R u24 (R u20 Z1008 20) 24),Z5251,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u109 Z1905 109),(R Z6306 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7076 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z310,Z4799,Z310,Z310⟩,⟨Z1321,Z5589,Z1321,Z1321⟩,⟨Z2184,Z6512,Z2184,Z2184⟩,⟨Z3158,(R Z7298 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z508 u78 78),(R Z4969 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5817 u103 103) u107 107),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2332 45),Z6694,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3501,(R Z7438 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5118 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1604 u127 127),(R Z6112 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2551 113),Z6844,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3816,Z7548,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4348 u107 107),(R Z7758 u64 64),(R u65 Z127 65)⟩,⟨Z1127,(R Z5287 u103 103),Z1127,Z1127⟩,⟨(R Z1974 u104 104),(R Z6344 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2942,Z7122,Z2942,Z2942⟩⟩,⟨⟨(R Z350 u103 103),Z4844,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1356,(R Z5627 u103 103),Z1356,Z1356⟩,⟨Z2215,Z6550,Z2215,Z2215⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7323,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z546,(R Z5004 u103 103),Z546,Z546⟩,⟨(R (R u29 Z1483 29) u61 61),Z5980,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6743,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3596,(R Z7458 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z802,(R (R (R Z5140 u14 14) u78 78) u103 103),Z802,Z802⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6156,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z6871,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3868,Z7586,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4025 u107 107),Z7625,(R u65 Z27 65)⟩,⟨(R u20 Z941 20),(R (R (R Z5172 u14 14) u78 78) u107 107),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1786,Z6220,Z1786,Z1786⟩,⟨Z2731,Z6948,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),(R Z4644 u103 103),Z7819,(R u65 Z221 65)⟩,⟨Z1193,(R Z5464 u100 100),Z1193,Z1193⟩,⟨(R (R u40 Z2053 40) u56 56),Z6396,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7195 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z380,(R (R Z4907 u14 14) u78 78),Z380,Z380⟩,⟨Z1395,(R Z5693 u107 107),Z1395,Z1395⟩,⟨(R (R Z2291 u107 107) u124 124),Z6596,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3352,(R Z7382 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z578,(R (R Z5066 u14 14) u78 78),Z578,Z578⟩,⟨(R u29 Z1504 29),Z6032,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2495 49),(R Z6790 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3689,Z7494,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4147 u14 14) u78 78),Z7702,(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z996 20) 24),Z5228,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1827,Z6270,Z1827,Z1827⟩,⟨(R u120 Z2775 120),Z7017,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z286,(R (R Z4761 u14 14) u78 78),Z286,Z286⟩,⟨(R (R u24 Z1225 24) u56 56),Z5537,(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z2158,Z6436,Z2158,Z2158⟩,⟨(R u60 Z3066 60),Z7259,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z479,(R Z4929 u103 103),Z479,Z479⟩,⟨Z1419,(R Z5754 u100 100),Z1419,Z1419⟩,⟨(R u109 Z2319 109),Z6668,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3424,(R Z7409 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5103 u14 14) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),Z6080,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6815,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3759,Z7525,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4172 u14 14) u78 78),Z7735,(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R Z5258 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1925 40),(R Z6314 u80 80),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u120 Z2877 120),Z7082,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z323,Z4813,Z323,Z323⟩,⟨Z1329,Z5599,Z1329,Z1329⟩,⟨Z2188,Z6520,Z2188,Z2188⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7305 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z518,Z4974,Z518,Z518⟩,⟨Z1442,Z5845,Z1442,Z1442⟩,⟨(R u109 Z2356 109),(R Z6708 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3545,(R Z7444 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z782,(R (R Z5122 u14 14) u78 78),Z782,Z782⟩,⟨(R Z1629 u64 64),Z6126,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2555 113),Z6849,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3821,Z7553,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z139,Z4388,(R Z7768 u64 64),Z139⟩,⟨Z1140,Z5420,Z1140,Z1140⟩,⟨(R u40 Z1983 40),Z6352,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u60 Z2959 60),Z7139,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u24 Z356 24),Z4852,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1360,Z5654,Z1360,Z1360⟩,⟨Z2246,Z6560,Z2246,Z2246⟩,⟨(R u120 Z3305 120),Z7344,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z560 u107 107),Z5010,(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u93 Z1487 93),Z5992,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6755,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3618,(R Z7470 u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5146 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R Z6168 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6875,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3876,Z7592,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,Z7603,(R u1 Z8 1)⟩,⟨Z883,(R (R (R Z5152 u14 14) u78 78) u100 100),Z883,Z883⟩,⟨Z1737,Z6182,Z1737,Z1737⟩,⟨(R u113 Z2615 113),(R Z6886 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z163,Z4470,Z7780,Z163⟩,⟨(R Z1147 u88 88),Z5436,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2031 40),Z6366,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2982,Z7154,Z2982,Z2982⟩⟩,⟨⟨(R u40 Z362 40),(R (R Z4862 u100 100) u107 107),(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1374,(R (R Z5664 u100 100) u103 103),Z1374,Z1374⟩,⟨Z2251,Z6574,Z2251,Z2251⟩,⟨Z3318,Z7356,Z3318,Z3318⟩⟩,⟨⟨Z565,(R Z5034 u103 103),Z565,Z565⟩,⟨(R u93 Z1492 93),Z6008,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u40 Z2453 40),Z6770,(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3635,(R Z7476 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4122 u14 14) u78 78),Z7690,(R u65 Z32 65)⟩,⟨(R Z983 u84 84),(R (R Z5185 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6238,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2754,Z6956,Z2754,Z2754⟩⟩,⟨⟨Z244,Z4746,Z7830,Z244⟩,⟨(R Z1199 u88 88),(R Z5475 u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z6410,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7202,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4912 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1408,Z5718,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6636,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3375,Z7395,Z3375,Z3375⟩⟩,⟨⟨Z599,(R (R Z5089 u14 14) u78 78),Z599,Z599⟩,⟨(R u93 Z1528 93),(R Z6044 u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z6796,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3708,Z7512,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4156 u14 14) u78 78),Z7716,(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z5238,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1832,Z6282,Z1832,Z1832⟩,⟨Z2785,Z7039,Z2785,Z2785⟩⟩,⟨⟨Z296,Z4770,Z296,Z296⟩,⟨(R u93 Z1286 93),(R Z5551 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2174,(R Z6448 u64 64),Z2174,Z2174⟩,⟨(R (R u60 Z3074 60) u64 64),Z7278,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z495,Z4952,Z495,Z495⟩,⟨(R u20 Z1424 20),(R (R Z5768 u100 100) u107 107),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2324 109),Z6680,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3469,(R Z7417 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5108 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6090,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2528 49),Z6834,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3765,Z7534,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4210,Z7748,(R u1 Z104 1)⟩,⟨Z1095,Z5263,Z1095,Z1095⟩,⟨Z1957,(R Z6328 u80 80),Z1957,Z1957⟩,⟨(R u49 Z2895 49),Z7089,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z332,Z4824,Z332,Z332⟩,⟨Z1347,(R Z5610 u100 100),Z1347,Z1347⟩,⟨Z2204,(R Z6532 u64 64),Z2204,Z2204⟩,⟨Z3205,Z7311,Z3205,Z3205⟩⟩,⟨⟨Z533,Z4986,Z533,Z533⟩,⟨(R (R Z1463 u84 84) u124 124),Z5962,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2363 109),Z6720,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3566,(R Z7450 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z787,(R (R (R Z5130 u14 14) u78 78) u103 103),Z787,Z787⟩,⟨(R Z1655 u80 80),Z6136,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,Z6854,Z2575,Z2575⟩,⟨Z3854,(R Z7565 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3979 u14 14) u78 78),Z7615,(R u65 Z20 65)⟩,⟨Z927,(R (R (R Z5159 u14 14) u78 78) u107 107),Z927,Z927⟩,⟨(R Z1760 u100 100),Z6194,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2628,Z6918,Z2628,Z2628⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4557 u100 100) u103 103),Z7784,(R Z189 u100 100)⟩,⟨(R u24 Z1158 24),Z5443,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u40 Z2037 40),Z6380,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2992,Z7174,Z2992,Z2992⟩⟩,⟨⟨(R u24 Z367 24),(R (R Z4877 u103 103) u107 107),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1384,Z5673,Z1384,Z1384⟩,⟨(R u60 Z2258 60),Z6582,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3323,Z7364,Z3323,Z3323⟩⟩,⟨⟨Z569,(R (R Z5059 u14 14) u78 78),Z569,Z569⟩,⟨(R u93 Z1496 93),Z6016,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6780 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3642,(R Z7484 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4132 u14 14) u78 78),Z7694,(R u1 Z38 1)⟩,⟨Z988,Z5215,Z988,Z988⟩,⟨Z1820,Z6250,Z1820,Z1820⟩,⟨(R u120 Z2764 120),Z6986,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4754 u14 14) u78 78),(R Z7842 u64 64),(R Z269 u14 14)⟩,⟨(R u24 Z1204 24),Z5521,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2133 u107 107),Z6422,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7209,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4916 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R Z5726 u103 103) u107 107),Z1412,Z1412⟩,⟨(R (R u45 Z2312 45) u61 61),Z6654,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3385,(R Z7401 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z606,(R (R Z5093 u14 14) u78 78),Z606,Z606⟩,⟨(R u93 Z1535 93),Z6052,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6804,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3722,Z7517,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4162 u14 14) u78 78),(R Z7722 u64 64),(R u65 Z70 65)⟩,⟨(R u20 Z1005 20),Z5245,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u40 Z1837 40),(R Z6296 u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2810 u56 56),(R Z7069 u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z300,(R Z4776 u103 103),Z300,Z300⟩,⟨(R u93 Z1299 93),(R Z5564 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2178,Z6500,Z2178,Z2178⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7293 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z505,(R Z4960 u107 107),Z505,Z505⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5781 u100 100),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2329,(R Z6688 u64 64),Z2329,Z2329⟩,⟨Z3495,(R Z7434 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z748,(R (R Z5115 u14 14) u78 78),Z748,Z748⟩,⟨(R u93 Z1590 93),Z6106,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),Z6841,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3774,(R Z7538 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4322,Z7754,(R u65 Z118 65)⟩,⟨(R u24 Z1108 24),(R (R Z5271 u100 100) u107 107),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1971 u104 104),(R Z6336 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2933 113),Z7093,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z347,Z4836,Z347,Z347⟩,⟨Z1353,Z5618,Z1353,Z1353⟩,⟨Z2212,Z6544,Z2212,Z2212⟩,⟨Z3209,Z7317,Z3209,Z3209⟩⟩,⟨⟨Z541,Z4995,Z541,Z541⟩,⟨(R u29 Z1469 29),Z5974,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6733 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3579,(R Z7455 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z797,(R (R Z5136 u14 14) u78 78),Z797,Z797⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),Z6865,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3861,Z7582,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4006,Z7620,(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1770,Z6214,Z1770,Z1770⟩,⟨(R u113 Z2708 113),(R Z6941 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4600 u107 107),(R Z7790 u64 64),(R (R Z193 u84 84) u100 100)⟩,⟨Z1186,Z5457,Z1186,Z1186⟩,⟨(R u40 Z2045 40),Z6388,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2996 u124 124),(R Z7191 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u40 Z371 40),Z4896,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1391,(R Z5680 u103 103),Z1391,Z1391⟩,⟨Z2264,Z6590,Z2264,Z2264⟩,⟨Z3335,(R Z7369 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z573,(R (R (R Z5063 u14 14) u78 78) u100 100),Z573,Z573⟩,⟨Z1500,(R Z6026 u64 64),Z1500,Z1500⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6786 u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3649,Z7490,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4140 u14 14) u78 78),Z7699,(R u1 Z42 1)⟩,⟨(R u20 Z993 20),(R Z5225 u100 100),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u40 Z1824 40),Z6258,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u120 Z2772 120),Z6999,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z277,(R (R (R Z4758 u14 14) u78 78) u100 100),(R Z7852 u64 64),Z277⟩,⟨(R u24 (R u20 Z1213 20) 24),Z5533,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2152,Z6430,Z2152,Z2152⟩,⟨(R u60 Z3060 60),Z7251,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z459,Z4925,Z459,Z459⟩,⟨Z1416,(R Z5738 u107 107),Z1416,Z1416⟩,⟨(R u109 Z2316 109),Z6662,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3413,(R Z7406 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5097 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1555 29),Z6064,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6809,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3739,(R Z7521 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4168 u14 14) u78 78) u107 107),(R Z7731 u64 64),(R u1 Z90 1)⟩,⟨(R u20 Z1009 20),(R Z5252 u107 107),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1906 109),(R Z6308 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2867 120),(R Z7078 u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z320,Z4802,Z320,Z320⟩,⟨Z1322,(R Z5590 u103 103),Z1322,Z1322⟩,⟨Z2185,Z6514,Z2185,Z2185⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7300 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),Z4970,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1432 60),(R Z5821 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2334 45),Z6696,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3505,(R Z7439 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z6845,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3817,Z7549,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4362,Z7761,(R u65 Z128 65)⟩,⟨Z1128,(R Z5290 u103 103),Z1128,Z1128⟩,⟨Z1975,(R (R Z6346 u64 64) u80 80),Z1975,Z1975⟩,⟨Z2946,Z7126,Z2946,Z2946⟩⟩,⟨⟨(R Z351 u103 103),(R Z4849 u100 100),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1357,Z5633,Z1357,Z1357⟩,⟨Z2242,Z6552,Z2242,Z2242⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7325,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z550,Z5005,Z550,Z550⟩,⟨(R u93 Z1484 93),Z5986,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6745,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3613,(R Z7459 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5141 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6160,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6872,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3873,Z7588,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4050 u14 14) u78 78),(R Z7629 u64 64),(R u65 Z28 65)⟩,⟨Z962,(R (R Z5173 u14 14) u78 78),Z962,Z962⟩,⟨Z1788,Z6224,Z1788,Z1788⟩,⟨Z2734,Z6949,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4733 u14 14) u78 78),Z7820,(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),(R (R Z5465 u100 100) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u40 Z2054 40) u56 56),(R Z6398 u64 64),(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7196 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4908 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1396,Z5700,Z1396,Z1396⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),(R Z6600 u64 64),(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,⟨Z3353,Z7383,Z3353,Z3353⟩⟩,⟨⟨Z579,(R (R (R Z5067 u14 14) u78 78) u107 107),Z579,Z579⟩,⟨(R u29 Z1505 29),Z6034,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2498 49),(R Z6791 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3690,Z7495,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4148 u14 14) u78 78),Z7703,(R u65 Z62 65)⟩,⟨(R u20 Z997 20),(R Z5229 u107 107),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1828,Z6272,Z1828,Z1828⟩,⟨(R u120 Z2776 120),Z7020,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z289,(R (R (R Z4762 u14 14) u78 78) u107 107),Z289,Z289⟩,⟨Z1254,(R Z5542 u100 100),Z1254,Z1254⟩,⟨Z2159,Z6440,Z2159,Z2159⟩,⟨(R u60 Z3067 60),Z7260,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z481 u14 14),Z4930,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u60 Z1420 60),(R (R Z5761 u100 100) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),(R Z6672 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,(R (R Z7410 u64 64) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5104 u14 14) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1565 29),Z6082,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R Z6817 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3760,Z7526,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4182 u14 14) u78 78),Z7736,(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z5259,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1936 40),(R Z6316 u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7084,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z325,Z4815,Z325,Z325⟩,⟨Z1335,Z5601,Z1335,Z1335⟩,⟨Z2193,Z6522,Z2193,Z2193⟩,⟨(R Z3183 u61 61),(R (R Z7306 u64 64) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z519,Z4977,Z519,Z519⟩,⟨Z1445,Z5954,Z1445,Z1445⟩,⟨(R u109 Z2357 109),(R Z6712 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3546,(R Z7446 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z783,(R (R Z5125 u14 14) u78 78),Z783,Z783⟩,⟨Z1639,Z6128,Z1639,Z1639⟩,⟨(R u113 Z2556 113),Z6850,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3823,Z7554,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R Z4390 u103 103),Z7776,Z141⟩,⟨(R Z1142 u88 88),Z5422,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1984 40),Z6358,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u60 Z2962 60),Z7140,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4853 u107 107),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1363,Z5656,Z1363,Z1363⟩,⟨Z2247,Z6561,Z2247,Z2247⟩,⟨Z3306,Z7347,Z3306,Z3306⟩⟩,⟨⟨(R Z561 u107 107),(R (R Z5013 u100 100) u103 103),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u93 Z1488 93),Z5994,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),Z6758,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3619,(R Z7471 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z6170,Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z6876,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3880,Z7595,Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31561 ok31561)
