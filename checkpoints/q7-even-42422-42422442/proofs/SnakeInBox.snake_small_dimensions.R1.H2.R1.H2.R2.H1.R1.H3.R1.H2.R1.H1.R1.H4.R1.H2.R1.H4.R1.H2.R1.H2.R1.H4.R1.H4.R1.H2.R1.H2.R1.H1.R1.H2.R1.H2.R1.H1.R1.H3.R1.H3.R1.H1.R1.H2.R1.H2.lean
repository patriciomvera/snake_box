import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s31518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 7822284265248361283614) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 882790748645785614) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 130853695766576) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 1134996726899245086) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751783085) (lf 116559775957036) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750363153) (lf 882802294390292528) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566549) (lf 828759099599880230) (lf 8389566549) (lf 8389566549))) (node (node (lf 114361021636750) (lf 112161125417036) (lf 114361021636750) (lf 114361021636750)) (node (lf 7010591510958326464662) (lf 963869282075787316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255881) (lf 891813890416492552) (lf 15101255881) (lf 15101255881)) (node (lf 141304157438144) (lf 9003074085033454960744) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 105014031999119) (lf 7084333429808762830864) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744825) (lf 954875276826361932) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321425) (lf 828752500919402510) (lf 15101321425) (lf 15101321425)) (lf 3359035))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 129754184655012) (lf 963857187447881758) (lf 129754184655012) (lf 129754184655012)) (node (lf 1663051) (lf 10403102742) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 129755526299716) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217707533) (lf 11544059948) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 8264961095818015064110) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1098986071620747332) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 8707800042780114944038) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5704687637) (lf 117653516173379) (lf 5704687637) (lf 5704687637)) (node (lf 1007677) (lf 109963377180726) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 9003056017858387312648) (lf 1810643) (lf 1810643)) (lf 3293453)) (node (node (lf 3557138469) (lf 7379562399781945344016) (lf 3557138469) (lf 3557138469)) (node (lf 1728707) (lf 16912449614) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 12349243412) (lf 1876163) (lf 1876163)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 864770297789153296) (lf 11074183301) (lf 11074183301)) (node (lf 97318524510375) (lf 95669054717996) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 13154345028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 17181573200) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96216999387271) (lf 918841538447507508) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573461) (lf 963865983540903982) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916741) (lf 9126903816) (lf 14295916741) (lf 14295916741)) (node (lf 206716105818216) (lf 1153049059767681072) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 100615985488019) (lf 14362001443) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 138550679928886) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 13959299084) (lf 8389369941) (lf 8389369941)) (lf 3408159)) (node (node (lf 100617059360903) (lf 123154966773776) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 101165472743432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 130851950936086) (lf 7852630117) (lf 7852630117)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 774708756708950046) (lf 13355786375) (lf 13355786375)) (node (lf 8781442908838841073806) (lf 9298023798844391161900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 891802896575283236) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040911023) (lf 1153012775078117412) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398543) (lf 954870336271843392) (lf 44533509398543) (lf 44533509398543)) (node (lf 11437512784544503480342) (lf 7527136372163099492404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248672278) (lf 135249057988616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104597410012) (lf 7674737355146901635140) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 18790645768) (lf 6715326490739862650896) (lf 18790645768) (lf 18790645768)) (node (lf 12953575583) (lf 116561118134336) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 1099008059235991564) (lf 6376054863) (lf 6376054863)) (lf 3457325)) (node (node (lf 7046733833) (lf 7084360459103108497438) (lf 7046733833) (lf 7046733833)) (node (lf 1646665) (lf 12349300748) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 17181212708) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3244399) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 7527172388865490616350) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147913) (lf 1071941932995690510) (lf 128106595147913) (lf 128106595147913)) (node (lf 860233) (lf 13154844740) (lf 860233) (lf 860233))) (node (node (lf 109960827576452) (lf 878297596391964716) (lf 109960827576452) (lf 109960827576452)) (node (lf 864788446912544912) (lf 9298167914032467279916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502259728) (lf 1062946279485440048) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 68727329169461) (lf 8560081975002093977638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 954875284275494988) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 116560312827956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034138824) (lf 1071957875511640072) (lf 15034138824) (lf 15034138824)) (lf 3293443)) (node (node (lf 999903581552459926) (lf 9297942718657935556624) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231119024) (lf 8265096220299510841420) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821469) (lf 1153012773601722382) (lf 17248821469) (lf 17248821469)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 8265096195010743402526) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 101165472858134) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478797) (lf 17181474884) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81000834017446539126980612) (lf 1135014320024813612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 864786791201767470) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 1071965573368102982) (lf 16309199059) (lf 16309199059)) (node (lf 7986798679) (lf 882806693846089776) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558232961156) (lf 639043) (lf 116558232961156) (lf 116558232961156)) (node (lf 417835) (lf 112162400469046) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 9529573388) (lf 1827019) (lf 1827019)) (lf 3457297)) (node (node (lf 125905692565637) (lf 9298023783451228373008) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 123159664394326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 135249863294996) (lf 1892547) (lf 1892547)) (lf 3293511))) (node (node (node (lf 1105927) (lf 918841536031588368) (lf 1105927) (lf 1105927)) (node (lf 97318524477583) (lf 7822230229749414133804) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301381) (lf 15570526312) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598572) (lf 17181769832) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6420178585566483398790) (lf 13087703092) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 8265096203806836424750) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482325) (lf 81372987424776) (lf 16443482325) (lf 16443482325)) (node (lf 14020088513050675347548) (lf 1044942878038360132) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118208171532423) (lf 1135024762163740739) (lf 118208171532423) (lf 118208171532423)) (node (lf 499757) (lf 7822338327135587500096) (lf 499757) (lf 499757)) (node (lf 1024093) (lf 16509747212) (lf 1024093) (lf 1024093)) (lf 3522847)) (node (node (lf 1035927981531652258) (lf 7527046288075924013086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 47834058006599) (lf 1044920334828765192) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 7305649325995941199894) (lf 7852564517) (lf 7852564517)) (lf 3277139))) (node (node (node (lf 11208417415) (lf 918821190502998046) (lf 11208417415) (lf 11208417415)) (node (lf 1450033) (lf 9298059827641410191404) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 1107975678689460260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 891813892295540772) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398537) (lf 13087801408) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015777091751) (lf 105565196386356) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650899) (lf 828752500516749320) (lf 16577650899) (lf 16577650899)) (node (lf 17248936159) (lf 1153035866970128452) (lf 17248936159) (lf 17248936159))) (node (node (lf 6241296397) (lf 711647911196475408) (lf 6241296397) (lf 6241296397)) (node (lf 1564855) (lf 138551351017536) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 90169483231246) (lf 1843423) (lf 1843423)) (lf 3506479)) (node (node (lf 1400875) (lf 7822230222052832739358) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 127553751547916) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 108862791794726) (lf 7449927751) (lf 7449927751)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 9298059819944828796958) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012101) (lf 738675560972320788) (lf 15638012101) (lf 15638012101)) (node (lf 15638249672) (lf 15839199340) (lf 15638249672) (lf 15638249672))) (node (node (lf 13624270987) (lf 900814494413422636) (lf 13624270987) (lf 13624270987)) (node (lf 105564995960976) (lf 7527082325669036064814) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556881) (lf 114361558589520) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706483601589) (lf 936849888703545382) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161207443) (lf 13690830883) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897460) (lf 9298122882434240004148) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 8560172030501967134728) (lf 761931) (lf 761931)) (lf 3449251)) (node (node (lf 319523) (lf 7527082309176361648144) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 123158993305676) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 1044936278150021134) (lf 843877) (lf 843877)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810471) (lf 9298122870339612098590) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 1071941933532561430) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 130855172161606) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863553039) (lf 107214061289518) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950764785700) (lf 7527172397661583638574) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8929188018558074372242) (lf 1071971070926241872) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 1071957878195994672) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 963886874261880899) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 1135007169977630774) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 9932275724) (lf 1663131) (lf 1663131)) (lf 3424537)) (node (node (lf 1026915284114751620) (lf 918813494055895056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 108862054031430) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1153055654958497812) (lf 1925283) (lf 1925283)) (lf 3391821))) (node (node (node (lf 4764803079) (lf 954870333050617872) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 819749695416352812) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 16375832692) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413527748780) (lf 17181802604) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 783713206245908614) (lf 1008906383028650038) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1098977826827436180) (lf 9298122879135705120814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16443416725) (lf 96766150443016) (lf 16443416725) (lf 16443416725)) (node (lf 114852565098911132447113276) (lf 1044943977549987910) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963857191810515078) (lf 15033172035) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592311) (lf 9298077853035035983936) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 140749299908620) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 3288653861) (lf 7084333437505344225310) (lf 3288653861) (lf 3288653861)) (node (lf 98531217785703672605851654) (lf 140747891343368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 12349374500) (lf 15638241477) (lf 15638241477)) (lf 3539285))) (node (node (node (lf 1122313) (lf 963857187447791646) (lf 1122313) (lf 1122313)) (node (lf 4362477615) (lf 8265060173910305767468) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412365) (lf 891803996086911014) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 7305793448880598712356) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605750792) (lf 918844288233209928) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135802102669479) (lf 7896107282434980642868) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650887) (lf 828753600028393480) (lf 16577650887) (lf 16577650887)) (node (lf 140753999085758) (lf 1153035867104346182) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 156136825651212) (lf 7084324422609508073488) (lf 156136825651212) (lf 156136825651212)) (node (lf 1581121) (lf 963880277192065096) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 107761669537806) (lf 1826975) (lf 1826975)) (lf 3391797)) (node (node (lf 15772000427) (lf 7084369466302363254814) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 698139315632504846) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 135251071254566) (lf 16577798375) (lf 16577798375)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 96768634470564) (lf 8265060166213724373022) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027399305) (lf 891797948303196180) (lf 14027399305) (lf 14027399305)) (node (lf 16040960235) (lf 2097336) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020005387) (lf 107213927071788) (lf 3020005387) (lf 3020005387)) (node (lf 92487031301390908245950482) (lf 7527091332868290822190) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123159329734800) (lf 936856485035114564) (lf 123159329734800) (lf 123159329734800)) (node (lf 134705544077493) (lf 140749837746214) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 172037) (lf 1135019264605519939) (lf 172037) (lf 172037)) (node (lf 12886417588) (lf 7896071254737473241142) (lf 12886417588) (lf 12886417588)) (node (lf 1007711) (lf 1153030365385375752) (lf 1007711) (lf 1007711)) (lf 3383707)) (node (node (lf 1368227) (lf 9297969740255699828752) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1008923970718318670) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1153051256509267982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 878288798419763216) (lf 4630814725) (lf 4630814725)) (node (lf 91277957880799342247591950) (lf 7527055302971760164908) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947140) (lf 11812429872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 129756331606096) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81605370723237347941498886) (lf 11677491246) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973740181) (lf 7896125293534955274286) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879364) (lf 1062977065811017832) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805189939383) (lf 8560172052492199690288) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838725143) (lf 14228676692) (lf 5838725143) (lf 5838725143)) (node (lf 104465551409306) (lf 117659958689846) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510321741) (lf 11811553292) (lf 6510321741) (lf 6510321741)) (lf 3473693)) (node (node (lf 3691372583) (lf 1134986279256702992) (lf 3691372583) (lf 3691372583)) (node (lf 125908377247941) (lf 10402988040) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 12349259798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055))) (node (node (node (lf 4765048839) (lf 9664225296) (lf 4765048839) (lf 4765048839)) (node (lf 131404458746023) (lf 864785691690139692) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464516) (lf 747687708499165220) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1648378493627318350) (lf 17181884534) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 26939175854093) (lf 1135014320695902262) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437260579116744491030) (lf 7822239241346715402292) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 47834326425623) (lf 114358336749576) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609204256988) (lf 1098992670636671056) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1543675913) (lf 16913031292) (lf 1543675913) (lf 1543675913)) (node (lf 4228309023) (lf 12885540928) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 140750642249740) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 7046832167) (lf 8264925058224903012382) (lf 7046832167) (lf 7046832167)) (node (lf 963880284776317062) (lf 90170355646476) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 127554355527716) (lf 15906676901) (lf 15906676901)) (lf 3473751))) (node (node (node (lf 598025) (lf 10603487262) (lf 598025) (lf 598025)) (node (lf 3288702993) (lf 11543363628) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412305) (lf 1071947981182058534) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679253) (lf 8781541981979301953572) (lf 7852679253) (lf 7852679253))) (node (node (lf 114910844559497) (lf 13422362691) (lf 114910844559497) (lf 114910844559497)) (node (lf 135801968418967) (lf 7822338320538517733428) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 828759097586614280) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050849) (lf 9003074071839315427408) (lf 17249050849) (lf 17249050849))) (node (node (lf 1288081172555022350) (lf 7822194185559232315408) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1441187619047702576) (lf 117661166649416) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 193520556818524) (lf 130851414065166) (lf 193520556818524) (lf 193520556818524)) (lf 3408183)) (node (node (lf 1417261) (lf 8264961087021922041886) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 738675560569667598) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 108863462883376) (lf 16040911047) (lf 16040911047)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 7896071241543333707806) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 891797947900542990) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 134152230699056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900799099506311300) (lf 1134993975838007326) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318524526737) (lf 117659287601196) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396644407632502292552) (lf 891809493645049904) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8389566517) (lf 7231916401692590342182) (lf 8389566517) (lf 8389566517))) (node (node (lf 936845489248256136) (lf 112155421147203) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9076653869361651925158) (lf 12080234548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101239497) (lf 936849886690279432) (lf 15101239497) (lf 15101239497)) (node (lf 3162371) (lf 1153052362329145452) (lf 3162371) (lf 3162371))) (node (node (lf 122606218043535) (lf 783705505234534416) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197744817) (lf 963882476215320652) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821471) (lf 7305649321597894688782) (lf 17248821471) (lf 17248821471)) (lf 3391803))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1008893184392675358) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 738675561106538518) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 130855037943876) (lf 15772246187) (lf 15772246187))) (node (node (lf 3020005381) (lf 11543273516) (lf 3020005381) (lf 3020005381)) (node (lf 16308953267) (lf 100067235512366) (lf 16308953267) (lf 16308953267)) (node (lf 7718232147) (lf 140750642700356) (lf 7718232147) (lf 7718232147)) (node (lf 1135041811574325428) (lf 8707908129171172032550) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136283283) (lf 117660831105102) (lf 117110136283283) (lf 117110136283283)) (node (lf 516147) (lf 918834384776822838) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1153049057083326472) (lf 1810635) (lf 1810635)) (lf 3244303)) (node (node (lf 88255274414894044026257412) (lf 864770298527350800) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 117661971955796) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 114359142055956) (lf 1876131) (lf 1876131)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 878307490117713936) (lf 13221666949) (lf 13221666949)) (node (lf 97318524510351) (lf 7084360466799689891884) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082885) (lf 13288824902) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 129757942218856) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938927759) (lf 1008905283517022260) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 1008901980485697582) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416787) (lf 1044909887320064008) (lf 16443416787) (lf 16443416787)) (node (lf 25233899624) (lf 1153052358302613552) (lf 25233899624) (lf 25233899624))) (node (node (lf 118208171532435) (lf 14362632278) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 900825483825446976) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 15570108428) (lf 761941) (lf 761941)) (lf 3440927)) (node (node (lf 127005875364007) (lf 138548129792016) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 882790748243132424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 135249997512726) (lf 7315693637) (lf 7315693637)) (lf 3178833))) (node (node (node (lf 10134610055) (lf 878296495940796446) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 7527172396562072010796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 1044925283906158628) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 828759099465662500) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26939175837705) (lf 1008911880586788928) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957927) (lf 864790089736650804) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419007622332438) (lf 17180983304) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249001711) (lf 8560181070686570725444) (lf 17249001711) (lf 17249001711))) (node (node (lf 1302683) (lf 7084261372214724771856) (lf 1302683) (lf 1302683)) (node (lf 1581247) (lf 8265105220901695832128) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 140753326931980) (lf 6376054815) (lf 6376054815)) (lf 3506477)) (node (node (lf 7046832137) (lf 7379508364282998194206) (lf 7046832137) (lf 7046832137)) (node (lf 44535120453701) (lf 107762541953036) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 96768163708966) (lf 1892455) (lf 1892455)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421184014633310388236) (lf 900806792127774750) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027399365) (lf 140747891392526) (lf 14027399365) (lf 14027399365)) (node (lf 128108541542600) (lf 13289062470) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1006739467) (lf 878300894926897196) (lf 1006739467) (lf 1006739467)) (node (lf 105564995961004) (lf 138550008840236) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396644407632368042000) (lf 1071953478740197424) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 112434676543674628493180980) (lf 8781442903887011250214) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 963882476215304259) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 9298113875234985246772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034122440) (lf 140749837500424) (lf 15034122440) (lf 15034122440)) (lf 3326211)) (node (node (lf 999903581552459918) (lf 6715425569931664982032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922744) (lf 116561923440716) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345474257) (lf 828759097989267470) (lf 141302345474257) (lf 141302345474257)) (lf 3375425))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 61026184060967) (lf 116558836432926) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 882790749182656534) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 114362497499206) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 900815593925050414) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 7822284274044454305838) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 140750776918086) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 891813893100847152) (lf 7986667575) (lf 7986667575))) (node (node (lf 116560313360530) (lf 1597518) (lf 116560313360530) (lf 116560313360530)) (node (lf 11585104751533025017898) (lf 954863182198456374) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826971) (lf 936826793187459084) (lf 1826971) (lf 1826971)) (lf 3522833)) (node (node (lf 125906229436549) (lf 7822320286348798918672) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 138552827412566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 17181081620) (lf 1892515) (lf 1892515)) (lf 3375433))) (node (node (node (lf 1006706695) (lf 79170072240144) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221927) (lf 8264952087519248678956) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 15570264168) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 130857722298476) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 711647915559436422) (lf 954863182198366262) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 828761849185206420) (lf 116559910174766) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832803989) (lf 82472499068936) (lf 14832803989) (lf 14832803989)) (node (lf 14020088513050675347516) (lf 1062957276547874884) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782210711) (lf 1135024766928781398) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 7896125303430559924288) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 2097164) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 1035923583015338118) (lf 7895981169550786134046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 1062934733338279944) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 8560027923010472411158) (lf 6778560549) (lf 6778560549)) (lf 3375445))) (node (node (node (lf 13355901063) (lf 86866653634590) (lf 13355901063) (lf 13355901063)) (node (lf 3288719405) (lf 918828887218683948) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929432590) (lf 792724804284579878) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 1044936279626416164) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035244958226898321416) (lf 1135012667535679552) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 105015777091735) (lf 7527172400960118521908) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 8560027915313891016712) (lf 14430134423) (lf 14430134423)) (node (lf 17248936127) (lf 1153049061109858372) (lf 17248936127) (lf 17248936127))) (node (node (lf 156134677839884) (lf 7822131135164449013776) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819226783) (lf 918844280381472840) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 91268994875406) (lf 15101321375) (lf 15101321375)) (lf 3326257)) (node (node (lf 3154485291) (lf 7896017198347805163550) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 129752774836236) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 114360350015526) (lf 7986798663) (lf 7986798663)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3162487) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 918821190637289502) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495625) (lf 747682760227078164) (lf 13490495625) (lf 13490495625)) (node (lf 15638233288) (lf 15973417070) (lf 15638233288) (lf 15638233288))) (node (node (lf 13624500363) (lf 918828887084204067) (lf 13624500363) (lf 13624500363)) (node (lf 105564995944592) (lf 7896017207143898185774) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085524113) (lf 127555698122856) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664461525) (lf 1044936279760633894) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7748434236364146507923) (lf 13691543628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897460) (lf 123157382692916) (lf 105565532897460) (lf 105565532897460)) (node (lf 1007709) (lf 1153029265873731592) (lf 1007709) (lf 1007709)) (lf 3482023)) (node (node (lf 352291) (lf 810727102998806544) (lf 352291) (lf 352291)) (node (lf 565315) (lf 138552156323916) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1071957875914293262) (lf 876645) (lf 876645)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 123155906297886) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 1098963531296833558) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590604) (lf 135253218738246) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 43433863536647) (lf 1008901984982138926) (lf 43433863536647) (lf 43433863536647)) (node (lf 11363716799950764785684) (lf 109962840309806) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1744981) (lf 1098992668690514000) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 1107986675215024176) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 1008922877850550356) (lf 3691175955) (lf 3691175955)) (node (lf 1466539) (lf 8265096208204882935862) (lf 1466539) (lf 1466539)) (node (lf 999920077649821850) (lf 738672804676943884) (lf 999920077649821850) (lf 999920077649821850)) (lf 3375389)) (node (node (lf 1026919682161262724) (lf 112159850332176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 85221278056456) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 90170020102166) (lf 1990851) (lf 1990851)) (lf 3440973))) (node (node (node (lf 1543626759) (lf 963877532305375248) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971431) (lf 8264961094718503436332) (lf 131403384971431) (lf 131403384971431)) (node (lf 990906280989769924) (lf 16375570548) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 135255903092846) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 1008913531129298998) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098979476296204436) (lf 123156980039726) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134705007206597) (lf 12349145096) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224719085) (lf 1044949475108126800) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963870386419851410) (lf 15033983072) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592303) (lf 954868679756595264) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 107764488110092) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 2617548809) (lf 7527055295275178770462) (lf 2617548809) (lf 2617548809)) (node (lf 98531217821732469624815622) (lf 85221680726028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 107763145932836) (lf 15638241445) (lf 15638241445)) (lf 3359063))) (node (node (node (lf 73735) (lf 963877533244899358) (lf 73735) (lf 73735)) (node (lf 3288719377) (lf 112161729380396) (lf 3288719377) (lf 3288719377)) (node (lf 44535523155985) (lf 936839992360697894) (lf 44535523155985) (lf 44535523155985)) (node (lf 1108019665060905138) (lf 8560172045895129923620) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 97316511015049) (lf 109956397858883) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802102669463) (lf 109963242962996) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430036119) (lf 8560036922513145774088) (lf 14430036119) (lf 14430036119)) (node (lf 140753998954686) (lf 1153049061244076102) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1279072875734794252) (lf 7379472327789397770256) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1441187619047702576) (lf 13422411848) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 108861181181966) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 11745452171) (lf 7527091324072197799966) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 698140415144149006) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 17181229094) (lf 15638257863) (lf 15638257863)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907620) (lf 112160789856286) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035209) (lf 936833944576983060) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 108864805060676) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167489035) (lf 954870334929666092) (lf 5167489035) (lf 5167489035)) (node (lf 12282405043) (lf 819750794927980590) (lf 12282405043) (lf 12282405043)) (node (lf 123159329702032) (lf 1044942876092203076) (lf 123159329702032) (lf 123159329702032)) (node (lf 1135041812513980628) (lf 8560172046994641551398) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 434197) (lf 1135019269370642508) (lf 434197) (lf 434197)) (node (lf 516157) (lf 8265006136212335362102) (lf 516157) (lf 516157)) (node (lf 680011) (lf 8560226073697495678984) (lf 680011) (lf 680011)) (lf 3178765)) (node (node (lf 1400995) (lf 7084369458605781860368) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 14362001486) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1153052356020912142) (lf 1892581) (lf 1892581)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 774698305241579536) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 783720898397323308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 1507483) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 130855843250256) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87420906365067) (lf 13087653934) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025331) (lf 112161863598126) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544200348022960848916) (lf 1071984265065775208) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1112522164304265398) (lf 7674737344151785357360) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5838659591) (lf 1135023665269669972) (lf 5838659591) (lf 5838659591)) (node (lf 4362575925) (lf 9298122883533751631926) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 1507340) (lf 8389402717) (lf 8389402717)) (lf 3490077)) (node (node (lf 30239724199943) (lf 116557896908816) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747289221) (lf 738675560167014408) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 108861718052886) (lf 1876069) (lf 1876069)) (lf 3408207))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 7896071249239915102252) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472298815684) (lf 792723704772952100) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1648378493627318318) (lf 6494001601647080685604) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44531361898509) (lf 918841539252813888) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512784544503578662) (lf 7896026217641687826484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426780905495) (lf 127552476479496) (lf 65426780905495) (lf 65426780905495)) (node (lf 140754468897004) (lf 1062977067757174888) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 153933104447496) (lf 6346391609265000529936) (lf 153933104447496) (lf 153933104447496)) (node (lf 4228243487) (lf 1135012667535769664) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 1071971067906097164) (lf 6510338135) (lf 6510338135)) (lf 3375405)) (node (node (lf 7046750217) (lf 95668115193886) (lf 7046750217) (lf 7046750217)) (node (lf 1035937878814244998) (lf 91269867290636) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 129753378816036) (lf 16443547845) (lf 16443547845)) (lf 3490135))) (node (node (node (lf 110510650499207) (lf 10940039198) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416605713) (lf 1135001672419491884) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 1107976778201088038) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679221) (lf 8707908128071660404772) (lf 7852679221) (lf 7852679221))) (node (node (lf 96766755192968) (lf 13423370312) (lf 96766755192968) (lf 96766755192968)) (node (lf 105015642742935) (lf 7896125296833490157620) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 8560081958509419560968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050817) (lf 1153051260938453072) (lf 17249050817) (lf 17249050817))) (node (node (lf 1288081174635470870) (lf 94567664025616) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 175926223028272) (lf 9298122893429356281928) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 135249460641806) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424567)) (node (node (lf 24741897609229) (lf 100066161770526) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 747682759824424974) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 114361021104176) (lf 16040911015) (lf 16040911015)) (lf 3342691))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 8265006123018195828766) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012103) (lf 936833944174329870) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 135251742343216) (lf 1908841) (lf 1908841))) (node (node (lf 109960357789828) (lf 1135014319085289502) (lf 109960357789828) (lf 109960357789828)) (node (lf 106114751783057) (lf 9298122878036193493036) (lf 106114751783057) (lf 106114751783057)) (node (lf 101553310987325458780586000) (lf 936845489918836784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852564533) (lf 7305703377987562766374) (lf 7852564533) (lf 7852564533))) (node (node (lf 114361021636744) (lf 112163272900684) (lf 114361021636744) (lf 114361021636744)) (node (lf 9076653869361651925142) (lf 1135006070466002996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034138836) (lf 1044936277747367944) (lf 15034138836) (lf 15034138836)) (lf 3187075)) (node (node (lf 855771350710796430) (lf 7822203192758487072784) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197695665) (lf 13690847308) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 8781388847497343172622) (lf 141302345490641) (lf 141302345490641)) (lf 3440955))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 26941189349415) (lf 10603839518) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 747682760361295894) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458493610) (lf 134153572876356) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5167489029) (lf 13087637548) (lf 5167489029) (lf 5167489029)) (node (lf 8929043885775664726162) (lf 9297978763947629002798) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438002440724053245970) (lf 936857584546742342) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 1153049059096592422) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 123158389325902) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 7896125297933001785398) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 1153055654153191432) (lf 1810587) (lf 1810587)) (lf 3326223)) (node (node (lf 99517413499013) (lf 7822284257551779889168) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 123159530176596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 127553281785876) (lf 1925351) (lf 1925351)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 900827137522073616) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221931) (lf 7527082324569524437036) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323595) (lf 13288562758) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 130857453863016) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 12080021539) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 11677581358) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916693) (lf 78074452492296) (lf 14295916693) (lf 14295916693)) (node (lf 1024123) (lf 891820490707484740) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (node (lf 499765) (lf 109964048269376) (lf 499765) (lf 499765)) (node (lf 8389369933) (lf 15838576652) (lf 8389369933) (lf 8389369933)) (lf 3473695)) (node (node (lf 127005875298439) (lf 7084324430306089467934) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 891797947497889800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 17181098006) (lf 7315693605) (lf 7315693605)) (lf 3211601))) (node (node (node (lf 11208351879) (lf 878301993499017246) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 7896107278036934131756) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 1062939682415673380) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 8560081973902582349860) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 12886237248) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 7896071253637961613364) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248573974) (lf 6125057697579801018376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249001695) (lf 1153030369411907652) (lf 17249001695) (lf 17249001695))) (node (node (lf 1269907) (lf 7379409277394614468624) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 117660629778496) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 82472901722126) (lf 6375989279) (lf 6375989279)) (lf 3359023)) (node (node (lf 1333122666856742920) (lf 7527082316872943042590) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 57729259987013) (lf 108862053597196) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 12349390886) (lf 7449944167) (lf 7449944167)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 7822320294045380313118) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035269) (lf 698140415546802196) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638249700) (lf 13960151120) (lf 15638249700) (lf 15638249700))) (node (node (lf 5033271307) (lf 864785690750451747) (lf 5033271307) (lf 5033271307)) (node (lf 97318457409680) (lf 6715425586424339398702) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556937) (lf 107764488822852) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576213) (lf 1153018272770555942) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161191059) (lf 963882483530252364) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 8265105214304626065460) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 7305793433487435923464) (lf 778333) (lf 778333)) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 7084360451406527102992) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922736) (lf 117661435084876) (lf 140750441922736) (lf 140750441922736)) (node (lf 17248821457) (lf 1153018271159943182) (lf 17248821457) (lf 17248821457)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 8265105202209998159902) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 891797948437413910) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792429645) (lf 127556637229126) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 25840603766799) (lf 918829992434565166) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 8265006131814288850990) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1044949473161969744) (lf 16309215443) (lf 16309215443)) (node (lf 13798700558169410289718) (lf 936849889374634032) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 954862087049461892) (lf 138546787237955) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 1008906378532208694) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1098956382188716044) (lf 1728715) (lf 1728715)) (lf 3375385)) (node (node (lf 810742502000967812) (lf 109960827043856) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 138553498501216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 828759098391920660) (lf 1990891) (lf 1990891)) (lf 3408201))) (node (node (node (lf 1543577607) (lf 107212048023568) (lf 1543577607) (lf 1543577607)) (node (lf 131404458762415) (lf 98967589650476) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960662733) (lf 15838961772) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930401964) (lf 134156257230956) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 783705509597364358) (lf 963870381587324982) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1098979476296319140) (lf 9298113871936450363438) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16443416773) (lf 90169080578056) (lf 16443416773) (lf 16443416773)) (node (lf 14020088513050675216444) (lf 1098986073566904388) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782145159) (lf 15033172003) (lf 118209782145159) (lf 118209782145159)) (node (lf 1024061) (lf 8265060184905422045248) (lf 1024061) (lf 1024061)) (node (lf 15101305037) (lf 1062939679260966924) (lf 15101305037) (lf 15101305037)) (lf 3227941)) (node (node (lf 1035927981061849222) (lf 94568603549726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 47834057990151) (lf 1071941932593037320) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906709733) (lf 91270471270436) (lf 15906709733) (lf 15906709733)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 107212987547678) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 7822338316140471222316) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644899552838074382) (lf 101166211096614) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 1062950678135930916) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 1135014321366990912) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802505339063) (lf 900818886755680308) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967038151) (lf 8707601867903835865096) (lf 14967038151) (lf 14967038151)) (node (lf 16577847519) (lf 9003074065242245660740) (lf 16577847519) (lf 16577847519))) (node (node (lf 156136825323532) (lf 86871082516496) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564847) (lf 112163608428616) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 96766553096206) (lf 1827031) (lf 1827031)) (lf 3277107)) (node (node (lf 11745468587) (lf 98966650126366) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 130852286480396) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 127554489745446) (lf 6912794663) (lf 6912794663)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 7822338308443889827870) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 792718756500865044) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 16376070260) (lf 7449976939) (lf 7449976939))) (node (node (lf 909820593553129611) (lf 918828892922937388) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1466419) (lf 98967723868206) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 130854233006190) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461493) (lf 1062950678270148646) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 13690830915) (lf 1220629) (lf 1220629)) (node (lf 12416630964) (lf 138550545711156) (lf 12416630964) (lf 12416630964)) (node (lf 778323) (lf 7674737322161552801800) (lf 778323) (lf 778323)) (lf 3514795)) (node (node (lf 417827) (lf 7822230214356251344912) (lf 417827) (lf 417827)) (node (lf 581699) (lf 14227767374) (lf 581699) (lf 581699)) (node (lf 942181) (lf 8707800029585975410702) (lf 942181) (lf 942181)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 91276186993368266130636814) (lf 138549069316126) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 11007123492) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 17181491270) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 43433863667727) (lf 1008913530592428078) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950764670996) (lf 918829986730311726) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 46734814781461) (lf 1107999867945271376) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 7305793455477668479024) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 14228414548) (lf 5838659603) (lf 5838659603)) (node (lf 1466523) (lf 116560447045686) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 11006148620) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 8412526040113556504708) (lf 954842291477528592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 698136016694919176) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 91269531746326) (lf 1990819) (lf 1990819)) (lf 3457357))) (node (node (node (lf 4764852231) (lf 1008895936393117712) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 100067101294636) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062963875027697860) (lf 16510050422) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 61030076637231) (lf 17181818990) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 9298167915131978907694) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 107761266884616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719069) (lf 1062963873617641552) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 963870385950048390) (lf 16912769148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592287) (lf 963875879145553984) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 114361557975052) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 7046750245) (lf 7822203200455068467230) (lf 7046750245) (lf 7046750245)) (node (lf 127007083520135) (lf 85222083428364) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 108862657576996) (lf 16443613413) (lf 16443613413)) (lf 3408215))) (node (node (node (lf 139273) (lf 1008893184392585246) (lf 139273) (lf 139273)) (node (lf 35737416622097) (lf 954857684640317484) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412361) (lf 1044926383417786406) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 8707745998485074772004) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 954873077803057219) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 9298059832039456702516) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650839) (lf 8707610875103090622472) (lf 16577650839) (lf 16577650839)) (node (lf 140753462083774) (lf 1153049061915164752) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1302559) (lf 7527046280379342618640) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 116561655005256) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 114358739402766) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506485)) (node (node (lf 15772016811) (lf 819741998834958366) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 10403037198) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 12349472816) (lf 15638257831) (lf 15638257831)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 129754184655018) (lf 9298077834343338311710) (lf 129754184655018) (lf 129754184655018)) (node (lf 15638012041) (lf 1044920335634071572) (lf 15638012041) (lf 15638012041)) (node (lf 15906726059) (lf 114362363281476) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020038157) (lf 963877534184423468) (lf 3020038157) (lf 3020038157)) (node (lf 12148170899) (lf 7822239238048180518958) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229187940496) (lf 1062957274601717828) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1135041812513980596) (lf 8560181054193896308774) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 696341) (lf 116553870327875) (lf 696341) (lf 696341)) (node (lf 499763) (lf 105565330604086) (lf 499763) (lf 499763)) (node (lf 12765696389844770111562) (lf 1153035862943596552) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3195149)) (node (node (lf 1466531) (lf 819734302253563920) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1135024762163740750) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 82473304375316) (lf 1925349) (lf 1925349)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 878296495001272336) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122137102) (lf 7822203208151649861676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827885064449117683724) (lf 1507451) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 134154378182736) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387275) (lf 1135014320159031342) (lf 96216999387275) (lf 96216999387275)) (node (lf 99517816152213) (lf 9298077843139431333934) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879316) (lf 1071986464089030764) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913385) (lf 8560181059691454447664) (lf 7986913385) (lf 7986913385))) (node (node (lf 5838921751) (lf 1135023662652096579) (lf 5838921751) (lf 5838921751)) (node (lf 4362575917) (lf 123157516910646) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 13153894412) (lf 794717) (lf 794717)) (lf 3522845)) (node (node (lf 56628540203047) (lf 9298113855443775946768) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 747682759421771784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 114359276273686) (lf 7852597349) (lf 7852597349)) (lf 3440975))) (node (node (node (lf 10134560903) (lf 1134986279256612880) (lf 10134560903) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 8265006130714777223212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028331806791) (lf 101166076878884) (lf 61028331806791) (lf 61028331806791)) (node (lf 13503516619794991923246) (lf 828753601907441700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 26939175854089) (lf 107215269249088) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544503578646) (lf 8264961099116549947444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248672326) (lf 129751499767816) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140754468896988) (lf 1071984267011932264) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 18790662164) (lf 6420178585559972954128) (lf 18790662164) (lf 18790662164)) (node (lf 12953575607) (lf 7896161332227578953792) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 140751447654412) (lf 6510338127) (lf 6510338127)) (lf 3391789)) (node (node (lf 3288637449) (lf 9297942726354516951070) (lf 3288637449) (lf 3288637449)) (node (lf 8486466154191170060422) (lf 96767425511436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 130852890460196) (lf 16443547813) (lf 16443547813)) (lf 3539287))) (node (node (node (lf 110510650499205) (lf 10603749406) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362477585) (lf 7896161321232462676012) (lf 4362477585) (lf 4362477585)) (node (lf 44535388905489) (lf 101166882185264) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329415253) (lf 1153049058962374692) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114358941237384) (lf 1135017065582231619) (lf 114358941237384) (lf 114358941237384)) (node (lf 135802505322663) (lf 112162266251316) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101255893) (lf 1153018270757289992) (lf 15101255893) (lf 15101255893)) (node (lf 17248821441) (lf 1153055658985029712) (lf 17248821441) (lf 17248821441))) (node (node (lf 1288081174635470862) (lf 9297933711458680799248) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223011888) (lf 123158724870216) (lf 175926223011888) (lf 175926223011888)) (node (lf 193520556818512) (lf 17181032462) (lf 193520556818512) (lf 193520556818512)) (lf 3473719)) (node (node (lf 59926403964941) (lf 7527136360068471586846) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 792718756098211854) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 127555160834096) (lf 16577781959) (lf 16577781959)) (lf 3178861))))) (node (node (node (node (node (lf 90119) (lf 3162479) (lf 90119) (lf 90119)) (node (lf 90671650296583557193433100) (lf 105563719991326) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512009) (lf 1044920335231418382) (lf 13490512009) (lf 13490512009)) (node (lf 860263) (lf 17181311024) (lf 860263) (lf 860263))) (node (node (lf 109960827576454) (lf 783720904101576748) (lf 109960827576454) (lf 109960827576454)) (node (lf 106114751766673) (lf 123156845821996) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396576851988690042896) (lf 1044931880975925296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852433461) (lf 7674638259462424887334) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 954875276826345539) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 8265096207105371308084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14363033800) (lf 1062950676256882696) (lf 14363033800) (lf 14363033800)) (lf 3260675)) (node (node (lf 999886538786652302) (lf 95667175669776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624272048) (lf 1135019264605536332) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305041) (lf 1153011674090078222) (lf 15101305041) (lf 15101305041)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 1134993975838097438) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 792718756635082774) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 135253084520516) (lf 1941613) (lf 1941613))) (node (node (lf 5167751181) (lf 1135001672419401772) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 7527136368864564609070) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1044943975603830854) (lf 14430150867) (lf 14430150867)) (node (lf 7986896951) (lf 1153052357631524902) (lf 7986896951) (lf 7986896951))) (node (node (lf 98966046916740) (lf 1335374) (lf 98966046916740) (lf 98966046916740)) (node (lf 1007679) (lf 8265060179407863906358) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 1153056753664835592) (lf 1827027) (lf 1827027)) (lf 3408145)) (node (node (lf 125906229502117) (lf 105562780467216) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 138552693194836) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 134150351650836) (lf 1990887) (lf 1990887)) (lf 3227975))) (node (node (node (lf 882795696851320965) (lf 918813493921603600) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 105015240155303) (lf 810742496161595436) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886871749) (lf 13959913552) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 135255500439656) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96217938911367) (lf 12080144436) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 7896161322331974303790) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 828740405888663560) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 936856486981271620) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488007) (lf 14362894422) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 918839882334961728) (lf 8389107765) (lf 8389107765)) (node (lf 761933) (lf 15972810764) (lf 761933) (lf 761933)) (lf 3490079)) (node (node (lf 819750800901554310) (lf 7379472335485979164702) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 936833943771676680) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 7231862349700968775702) (lf 7852564549) (lf 7852564549)) (lf 3244369))) (node (node (node (lf 13355835527) (lf 918823944785068062) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 109962706092076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 1071946881670430756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986913395) (lf 1153018272636338212) (lf 7986913395) (lf 7986913395))) (node (node (lf 44533509398541) (lf 12885450816) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802102669491) (lf 8265006135112823734324) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134471) (lf 6493992579054663139336) (lf 14430134471) (lf 14430134471)) (node (lf 17249001663) (lf 8560226106682844512324) (lf 17249001663) (lf 17249001663))) (node (node (lf 1269899) (lf 7526983229984559317008) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 123158187999296) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 6051207674188580175886) (lf 15101321431) (lf 15101321431)) (lf 3457327)) (node (node (lf 1333122667527847944) (lf 810734799580200990) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 40136939708425) (lf 114359611817996) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 107763280150566) (lf 7047274567) (lf 7047274567)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307602444) (lf 109961766567966) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455598217) (lf 10403086356) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 15570763880) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476787339) (lf 878307491996762156) (lf 11476787339) (lf 11476787339)) (node (lf 864788446912544912) (lf 7379508373079091216430) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 108864000450630) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576181) (lf 891813892429758502) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 1008918479804039244) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 117659824472116) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 7674728314962298044424) (lf 761939) (lf 761939)) (lf 3416479)) (node (node (lf 303139) (lf 7379508356586416799760) (lf 303139) (lf 303139)) (node (lf 140750441873584) (lf 9298122895628379537484) (lf 140750441873584) (lf 140750441873584)) (node (lf 1153045214564942032) (lf 936849887092932622) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 25841409253391) (lf 117658348077086) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710733) (lf 1044920335768289302) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792429613) (lf 129755660517446) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 43432789811215) (lf 95668451000366) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363464594523139899412) (lf 105564793733166) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14430134419) (lf 1062963871671484496) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 1044936280431722544) (lf 16577880279) (lf 16577880279))) (node (node (lf 116560313360516) (lf 138551552344142) (lf 116560313360516) (lf 116560313360516)) (node (lf 1564843) (lf 12214452278) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 140747017928716) (lf 1728667) (lf 1728667)) (lf 3408153)) (node (node (lf 1026919682631049378) (lf 9298059812248247402512) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 85221278965768) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 140749837598740) (lf 1925315) (lf 1925315)) (lf 3457353))) (node (node (node (lf 2617319431) (lf 954842291477438480) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221903) (lf 9297969755648862617644) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 15973179502) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 135255768875116) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206245908618) (lf 963877534855512118) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1098979476296319124) (lf 117659421818926) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14295802005) (lf 91268592222216) (lf 14295802005) (lf 14295802005)) (node (lf 14020088513050138345532) (lf 936857586492899398) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 819742003734659206) (lf 15033720928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 112163071557696) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 936839987327189004) (lf 16980386013) (lf 16980386013)) (lf 3260709)) (node (node (lf 8486322024707295297670) (lf 9297933719155262193694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848834) (lf 1107970729612066824) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443580645) (lf 96768029491236) (lf 16443580645) (lf 16443580645)) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 954849988058832926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189365777) (lf 7896125292435443646508) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712209) (lf 882796796832153638) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 1071957877390688292) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389090457605750796) (lf 918844280247222339) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101717107859607) (lf 7822320306140008218676) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038103) (lf 6494001586253917896712) (lf 14967038103) (lf 14967038103)) (node (lf 140753999085790) (lf 8560226107782356140102) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 156136825651220) (lf 9297870661063897497616) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564831) (lf 954873077803106376) (lf 1564831) (lf 1564831)) (node (lf 14967038111) (lf 12349194254) (lf 14967038111) (lf 14967038111)) (lf 3309875)) (node (node (lf 11611234443) (lf 9297969747952281223198) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 134150821412876) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 130853024677926) (lf 16040927463) (lf 16040927463)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3309943) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 7896125284738862252062) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 101165472841748) (lf 15638077641) (lf 15638077641)) (node (lf 7315742763) (lf 16510287990) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140957195) (lf 918841537910636588) (lf 1140957195) (lf 1140957195)) (node (lf 3691421747) (lf 7379517380278345973806) (lf 3691421747) (lf 3691421747)) (node (lf 114912656949392) (lf 891820488761327684) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664330421) (lf 1071957877524906022) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 172051) (lf 13691805772) (lf 172051) (lf 172051)) (node (lf 12886417590) (lf 7527136373262611120182) (lf 12886417590) (lf 12886417590)) (node (lf 778315) (lf 8560181037701221892104) (lf 778315) (lf 778315)) (lf 3547567)) (node (node (lf 1351843) (lf 98965710602256) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1135023662652096590) (lf 614467) (lf 614467)) (node (lf 827427) (lf 1153035863346249742) (lf 827427) (lf 827427)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 112163272884259) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169894) (lf 6715398563727063498796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 11141341222) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 127557308317776) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81605370651179753903570950) (lf 11678277678) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101716973740197) (lf 7822338317239982850094) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 140751448268880) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 7674728336952530599984) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691241495) (lf 14227767363) (lf 3691241495) (lf 3691241495)) (node (lf 1400987) (lf 8265105215404137693238) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 11140382732) (lf 6510321749) (lf 6510321749)) (lf 3440925)) (node (node (lf 1368103) (lf 9664315408) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 698140414741495816) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 96767089967126) (lf 1597603) (lf 1597603)) (lf 3539277))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (node (lf 105015105872015) (lf 7527136367765052981292) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472298815690) (lf 2097307) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 61029808201775) (lf 135256305746036) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 9346855575561) (lf 1135007172595253302) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 138550143057966) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 108860778528776) (lf 1761367) (lf 1761367)) (node (lf 141304224653533) (lf 1071971072872398928) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870386419851398) (lf 16912449603) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309039) (lf 1008911876090347584) (lf 4228309039) (lf 4228309039)) (node (lf 1135030266232471756) (lf 129754720993292) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3309863)) (node (node (lf 3288653833) (lf 7895990176750040891422) (lf 3288653833) (lf 3288653833)) (node (lf 1035945575462789314) (lf 1269772) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 114360215797796) (lf 15906676933) (lf 15906676933)) (lf 3424599))) (node (node (node (lf 4899086345) (lf 1008913529518686238) (lf 4899086345) (lf 4899086345)) (node (lf 4362477613) (lf 963864884029276204) (lf 4362477613) (lf 4362477613)) (node (lf 44535523123217) (lf 1062940781927301158) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389566579) (lf 8560181053094384680996) (lf 8389566579) (lf 8389566579))) (node (node (lf 114910844559503) (lf 13422362659) (lf 114910844559503) (lf 114910844559503)) (node (lf 135801968418983) (lf 918833285265195060) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 1153012773199069192) (lf 135804653068487) (lf 135804653068487)) (node (lf 135255903944894) (lf 8781713142954398154832) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1288063580368977934) (lf 774698305979777040) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 175926223028284) (lf 9298113886230101524552) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 127552879132686) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359031)) (node (node (lf 8633859947400709554314) (lf 7896026205547059920926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101424440460528091144) (lf 9530466318) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577847527) (lf 107763951239216) (lf 16577847527) (lf 16577847527)) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 129753983303844) (lf 954849988058923038) (lf 129753983303844) (lf 129753983303844)) (node (lf 8560226109437932765320) (lf 1071941933398343700) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 127556503011396) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167521805) (lf 11543085091) (lf 5167521805) (lf 5167521805)) (node (lf 16308936883) (lf 7896026214343152943150) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1071964473856475204) (lf 1728595) (lf 1728595)) (node (lf 1135041812513849524) (lf 8560226090190170095654) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5704687637) (lf 116561319460942) (lf 5704687637) (lf 5704687637)) (node (lf 499755) (lf 900819986267308086) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 8707908112678497615880) (lf 1827037) (lf 1827037)) (lf 3244301)) (node (node (lf 1351717) (lf 100065222246416) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 15033172046) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 96766955749396) (lf 1990885) (lf 1990885)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 878300893047848976) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943849737030778894) (lf 8264925065921484406828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947084) (lf 13154607172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 135253889826896) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87420906365063) (lf 878307492533633076) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573477) (lf 954858784151945262) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509764628) (lf 1099008061853302892) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 25233899636) (lf 8560226095687728234544) (lf 25233899636) (lf 25233899636))) (node (node (lf 47832447049751) (lf 1135023667417153620) (lf 47832447049751) (lf 47832447049751)) (node (lf 532541) (lf 9298167919530025418806) (lf 532541) (lf 532541)) (node (lf 6241820749) (lf 13288128524) (lf 6241820749) (lf 6241820749)) (lf 3359007)) (node (node (lf 88859811120685952352403462) (lf 117657408552976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 792718755695558664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 127553416003606) (lf 7047258181) (lf 7047258181)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 1135014318145765392) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 105564659515436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 882795697320525860) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943791) (lf 8707610890496253411364) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898505) (lf 954868679756505152) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512780695877238806) (lf 100067638165556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12617996332616565440534) (lf 130851011411976) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140754468831452) (lf 140753059119208) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 18790662152) (lf 6641539514444890226704) (lf 18790662152) (lf 18790662152)) (node (lf 12953575599) (lf 8265096213702441074752) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 1062977062656868364) (lf 6510338079) (lf 6510338079)) (lf 3440941)) (node (node (lf 7046832165) (lf 6715425577628246376478) (lf 7046832165) (lf 7046832165)) (node (lf 1035945575395639430) (lf 96765278027788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 135250937036836) (lf 15369543845) (lf 15369543845)) (lf 3359067))) (node (node (node (lf 79174032212100) (lf 13087522846) (lf 79174032212100) (lf 79174032212100)) (node (lf 11215908654132681342992) (lf 8265096202707324796972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395921) (lf 101166881923120) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566565) (lf 1153052357497307172) (lf 8389566565) (lf 8389566565))) (node (node (lf 936845489248256136) (lf 1135017070347386952) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135801968320663) (lf 954862082686828596) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150857) (lf 882806691161735176) (lf 14430150857) (lf 14430150857)) (node (lf 141304224555201) (lf 1153056758496673872) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10551960982613777367054) (lf 6715398548333900709904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691389105) (lf 138551887888456) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556802128) (lf 6125057700878335901710) (lf 193520556802128) (lf 193520556802128)) (lf 3522871)) (node (node (lf 26941055082509) (lf 864777995108745246) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 101165472792590) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 129754184122416) (lf 16577781927) (lf 16577781927)) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p31518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd94180502f82120542798c1631e6214ca816c5ff039d11061af8440a05703340f7821ea0530e6c2a5854d0789409e1b1838c8ef7207c3bd5025895219ca811c19b03de009a659c6bd196540861af8386a03f006c2dc501d8bda0f42408c5fb0cc50f461ca83d08e9f0e5402c83d28d1717240d1868b0e9e202c408501b85360ce280cc2d10631405e0cc85fb0b71405608884eb0961404e20a860aa02317ec02f81caa01f403c4cc86811329403e3418687137940362608532a0171e8c3e1500983da0972803c1ed0cc5401625c882d0f9f207c3e74ffd8736104c01f83c28cdb16e43378532898f175436986470cda192426384cd0d461a6c2d38ffd042e198c1258fef200730d4800cc4903aa30da7fec33704320b1461d4fef8bde1832364c043025119b62ea86d30c8e192433a86270dd21b8c3758ff11fde084c7a483390cda1a6c34e84c905760a6c79785b90cc217bc2fd85f90d921bf41438ffd09fe383470b90010d562cf45978479133d40065d489bf1fff11e45cd4ffd9ffa3ffc5598b7316fa26b40dc84791bd53ffe3048ed11da60f8c7644ffd967a2c8459784750c1238da364c70109fa140c3644fef8baa1b4c3238ff10c923fbc0f682150cc617bc2fd8ff29ff3140c380482986a60dd2387c7e90af11b267fc870f10521b245bf8ba117562d041e486ab1c651b262a486c89ff31e3440d86bf1ff21aac58e8ff715453fee1a983769ff32b3c5b28ff786a63fd619f8376903b20b435f87118e2220721d5c39307550f3e1ca83ce8f47208c3d14ff39fe63fd46f681d11bb13fd60ef81d91b993fce6e78dfd03aa378a7f8c5250a62114a7f7c6eb0baa1b4c32482190baa0ce433682bf0d391b2e36286ca9fdb01740404feb82b236827f4c1591b851b2636286c89fcf17bc3054fe596f2283c09f8b209fc7303c5dc815918413f8615d83389fbf0e4c2df83ef075519ae7918662898f1b4c2ea8447089e1ba4299866b098e1a6a7eec66b0a653f6e0f6808f01913f667ec80e701b235d27eccd2901c235027ebc6970db93f5608481289fa70dbc0c44fd18ae20dbc37a4fc19f8215e27e7c5510762114a7e6c56d0d6e1bca7e5c359026e05ea7e4c35b016a05f27d0c3531f413f1e349868d0b713f161a586310d9d3f0e2bd8fc186f23efe3f787f10f2506260b181889f770d8c2b486fd0de617dc2a786df0c3204ba288c5691f7511060f6828104c510f621e851108813ef629b85749f771bf47dcc3630de93ede27087d70e853ed62aa86de825f1b7436f86690baa16e2095c12b002204ba044c197007a177416281b2810f022400680869f67010c1df4f778c3e10a21efc06b07bd359614083868e63207c39843df873a13e42fe83de87b30db437b40d18ba20ef2025c04d009e0144025804901c603446b98dbb1bf237a412481991c160bbc0e340d181c60354026804f009601241ce83d9184235946da8db70492180406883df1eee15bc1b3818887b30394027804907b237ac3008e0d1f63066417781cc9f5f0da437844d3898e134c2994fad8bea07327d5c1990bea072a7d4c5cf0c193e9e15183389f4b154422b4fa385360c0a7d0c34106f13e7e00f81509f3b04240aa43d980920e741ec4f9b87fe3e0a7ccc39b032e01140134f97894e14ca7cac1ed0431201e4118806981330242994f938bbe01141e0479f8fca1e7a7c8c6690d750f6627983ff07b11d4e2f98f82825b0104164812c8e1b1c343a9409582ce02527c7c24704820ce27c6c39d07b13e0e1ce83da9eff0e747c147178e9215ec38b87f28e7f3dfc39f4f8b8e261d127c4c5d90c953e1e0e785fb1f0b17fc37b4f838c020f6a7c0c199039d3dfe41a87e69efb0e741ef4f7b9ec215ea7bcc39d0c020f7a7bbc1990c02073a7bac54d091a114a7b9c4a709a93dc63ce871f902a1c7a7b7c6fb169d3db65c886fd169d3dae5c886f917251ee641a87b8900320544004f698cd21a6a7b3c54d08a53d962a786de8f3720943cd4f638c0207323e9c8350fa51efe39a87e88e271c4c3df475d90561d727b0cf110fd11f6e3f887da8faf1c443eb47bd8ef6207c3de4f5f8aaa11627aec773103e1cda7adc16302ce032a7acc683068e1b327abc6190c913d5622285329ea707b412f46138be2182a308c6110b36184a7a8c71510613d3e3138f469e9b01d46684f4b9e223cee1a28f3a9e93066c0ce83389e8f07b410e4f45935a09ec5334f43884e14ca7a0c6450dc13c5e3628f169e7f07546ef4f3d80c6032a38cc7190eee0b7279dc6c50a921a0c3664f3986a23c6279bcf1f06ed3cd63c6873590561cd2799c341067a29a2798c11103111dc641587709e5f0e7c1d085329e5b0a5c1594f2b894212f2794c4a109c13c9e15b8f229e4b0a6c791c1ed06713c862a4816e9e3f3c443c64f1d8e321f4c2704a9786a60d4454b4f1b84760ca416e4f19852e0b7278bc5490d993c562f787f58b9e182a3aac8230ea9033e067801701a11e5638b87948e0b1c143fa85988ecf203c3b34765906a1d92789c109004d062e0b1818a9e2320ac4144f0f80b6032a786c78b1e1720d439f47478fe21d1a39dc353067e09b41bc809d0f2605c438ac7150e753c2604e81711e0f03bc393c73510561c9a1bec55d0af50dee1be831b06f515fe29e833f02dd15f62bf850d0af93c1631283370a65) (ReplayFast.packedGroup 6 0x21c06a910f1baa014c87d87a70e4602dc41a813916e102de05b808b1a69443e7928db2a21b00fc2e883c0906b184441a510b88be3752884c5290b1d20d687e88351bad441e14d82cca20b0a8408951039cd639740ec8e628b2f1e742cb83aaa1c7417c1e94dcb8a5a114a6e4c571030d371e02f881e9a6734cc6e58dc91b8e179c22f80550066438c78451018f8e1e7287fc56b030d39e6230845f1cf143f60308f8ca1df0d9c0c24095884e025282bcc610a65414e21983aaa0770eac2c883d09e4b0174828801102a205541b38f2503153eee2f3845f1f753fe62f383d09f8b17e41ee4fbb87a23e1e80584889eb317343054f0988663f7a6c2c5d7078120d66ec83e91ba920ae1b388258ad6062a411c45f08ba361240fc24b102f17ec0e548158ae61422407c60107b9202e29e85788d1717547fc418f831e1a2a3fdc3491e111fe602b88168fe30d2c81d44c78c32131a3f7c1991f0d1f9602d90ee8fc70e6c82b47e1872a414a3efc6c51f891f267dd85108da31b1436841a3831e068a1d3c393074d0ea61c983a8875f0e4c1d741bf832206fa1e9c39507a51e5e3628f588d9b1b1436646cf8d8a1b3a3bfc7970efd1d263cb87488e7b1e5c39e472b8f2e1caa3e0c7f10fdd1e263f887c08e171e24385476b8f121daa392c7890e491c263f287088e431f9439047b5901e1ed23d7c80f0f5d1d6640787588e53203c3944773903e1dca3c1c82b0f051db6415876c8f6320ac3d84785906a1e123bbc8350eed129640584a48e0f202c38347c7902a1f1a38ec8250e391c0e41187028b331fec2cc47878ff2166228ec7e30a391e163ef851c8f071f8428e44a58f921292195c78506551dbe3c3832a8edb1e0c19542998ede0a62383c76d0531002e383800a8e071c0c00547098e12002a385c70b001543ee2f6805908be0f4287cc5f907ad42ce02a90b286130e741845047873a411a0e7c199039d40d60cb9034a023066480850158742405280ec05920393dde1cf8f769f9315947e44fb387363eca6b2c35f1ac903461cd80d08227059408941f7833607da0e5c199039507260cc81c888530e7c21441b5832e06d20d9c197036506be0cb81ae8363065c0d841c78332071a1dfc39b077d0f161cd83c487bb0e741ee42a5833a0a92258c3a1096106b60cb81ac830f058c0c3418d82c606320c2c16303093c5e1a68f1687830e6c1e043bd87360ef227cc5fd09f13ec60348fb0a11b066c846509580ca42527e6c3691f993e4e1cd8f929e8315547a04d7f80aa01646bf50f786660cbc18150f5804e16a40e5465d8176009a2c9c5930cb943ce30084071f0543c61fe8f82a1df03cc03f50ed81e6021a875c06121d317e47c14f7f880e01847bf50e7880e0e742788308a1cb186432350e3a0be0f42870c2911e460a4a792c56b0a1109661b28f24839b017c0cc90110bf6094c12c81cca1bf017c83d50dd884e115a0e6c1cd21b70b8c19c50d9807e104c82850d780fe435600780cca1a70bc418b50d183320bc42ff81c8a19f06640e681cb05c63e3a83dc19920f541162fe90448f9b20ac3e650cd9e6a0dca865c06d1ef1423630e908ca19317dc83c502d80d2066417f902c9ec706641778f62a18f019c7be507b8bfe41ea827c06b209d1316262853289f30e7403584f907b90f6e1ce806107b5431630a865c8fff20943ff4809902a2022861c2030b8610dc84c50c180760212835c5d120d542fe1f0860aa17b15a42c7506b899e41aa3c0c8350f020caa85dc5a50c1942e61c28290a10317c484050b788c6428c85950b58cc616b435d507f8b9a41fa859c5e908c60f42858c5ad0cc542be1ce85f308120f6a856c1991ec53eb60cc8faca15700ec03f50a98b9e3fba1e1c39b0785429e11990a587a2428e05c87230f4d4286306909f8b3a198a84ec41d0c21420684086baa13713d41798152a133185431a504f8be60e74202904ea12f12ac299509584923eaa849c5a90b56009a3d4c2e506711d5e3ab87a8a12313d40aa508f8ada1bd2846c2430426023c0fb42fd85ee0bf419c508b8be618323fbc8250fee166240bc5eb072a414c26d87a90d5a1f9440b4ff98da63fe434d50898b9a1832843c5f10c1942160cc81cc9027208c40950438be60fec821508388221842840c59f0c1941fe30c864aa0fb0db419c507b85e207321d6c393005a0eb283cc6190cc541ae1cd906aa0ef173483750758e6a1d02839c1f5067141c62f9839d080a0f6a835c04320d541be2fa860c9f6317d47d8506d86de15c4379506b88220f0a834c24b1f55419e1b790658ae20622831c00d003a176c26683c2a0c3133c094505f8f361e9282ec6bb0bee14423abc7e50ead416e294845089df13bc2758532a0b301b47bf50578cd2176c2dc50558bb613347fe50538bd6136c1e9505180ba0212184c5fd00c20f72183c307065a0c22391c8150e45413e27983dca09b0044006814ea09700340a843d7873a0f5a824c41d010d411e03383da9ec701b47b1504589e20f5a821c5d10c15410628f815786d21bca0a9c1570032054a351ccd31c1e07846e8469f8212049a328c6a30b3e1a7a326c6510b3a193281fc4190b1d40f6246854d08b540ee362854501423f14318820d207320bc3b0c80f0ec140de0f5823aa06b177c0da42ed85da40ce1738338839f0d9c1b581cea063)) (q (ReplayFast.packedGroup 6 0x474678f86cea39f108c21c51cd8df21b728dfc297068f0d1c8df51cb8bf607228e4c5f7025d3a260e98e88a38f1cf43e848218f2a20828e2cf110d99470e10e8219238317640d951bf85661dcc41686cca37b0d342a486270d9d46ee369821aa3730a043ba51b78cea0b3a8dac1b905b546ce2118468a317167c8c551b180b6034a3bec7670ef946be08081050432016c8cf51ad8a821e5a7c5cf8b08d1468e14b81b90ede1d9c11b519786d646b28c7c5fd07ad0e3e1c7917f850e46a2858c11b02dd414678887969fa74134828438f8dfa0e3a6afc5410d021b32661c6811e2d0e3e6618cbf071e34b628884fd06c615a43798d21a0ba17dc858438f8b0e0e3a1d2cacb074a2aca1c7c493071e141a650c36307150e3e249849119860e3c65f91971a4232842b38b7f16822b5c5d383a50a220d8c37986b309d2198c2ce861f03920ef429981b918dd32861c784930922465c690864d19422a0431880a70c22463c6af4ca1871e124c2488cbf232e159c69086810a220d8c37986b319420e3435784f50cc60e9407b8fd30b3a2dcc5338ab3141e1a6c05380b51a5932862b3851106c61bcc35986af09d2198c2ce861f0d360ef465085329a43159c65f849109262db45c98b8b0a220d8c37986b30d020e34357866301f21674308917f0d3601e469051978dba1b7c34a9196a333127c3c1438f89220e3c2a786ff0dba1b7c2ea91978c9616bc2d887c8a3031f3c25c4cbf850a1dd61af838c8987130c29946d187921392254c13d05b910f641786830da10e3e1c784910c9a330c249846f06c615a437e86f30eea2dcc5c2918116062e84318843d172a152c27e91970d0641742108669095232fc299443d874a46648d1843ca357468c21d5199868614fc053812102e51dd61b1838f198612448cc8b2915fa2e4c14b83490a921b1434191ab0eea1dcc38a882d0da2046c0b981fd06560d641ab8a1b157646b60618824a3570d2408d82b2a3330e3c23791ab08462c542a39198a357108c2888653071e124c2378343232e2dfc2a380a7023605cc39987390f721ed421d83a5174e13f45d583c90ac211928cbc6310a8a0d0c34191970da146a61b191858dfa0e323dec0c304c50e3e6618a550dfa293414b851106c615a437986530d4a1ef418a838e8f7b12445398a790846330c52a846f01ee0a144128a41139a0d6c0dc8565230a0b6c3de8468a34f1c44416415ba326056a661c35d198616341c651a5887e468e3da8738a3431824507519f807a02128cec3470f2e046c418871502dd466e2148532a33318c43ef9197814e465641787b5087d464e39a872ea32308640f88646a31f18245ba518d8baa1a748c5c5ad0c8d46261ae830d070d461e02081aca2fb029c4e64cc386ba124424980f701f20a1c412917d141e18444e68a1b014e182403c8cc2a2fb1bf48be517f8c122db28bec285050e03dc2488493230e35f48be917ea30f124c3085185948202d453c51838ba606ba8c0ca79014e2e128bfd181016a29e48bf8b84a3032aec520917f814e350a8bed17d016a18245b9517d8c122aca8bdc06b1f1945e63948744a2ef00f40d84f1380c63c4a085c10b054904b6268812ca2eb15bc0c451738ad21bca8b8c06721d1132e03284caa2df169c858516d882e182a8adc5df22b5455e0209156a2d715bc0c551698ba63fba8b3c5df008a44ea8b2c1cb04b24212164c0410bba0b240d951638bbe01141e251618422457e31081f6a2bb16b42ce86a0a2b701141e144ed89da139c2994fb3899e3eca8acc5f522a1455e2e99155858606ca8a9c5cb075510062f98400a0a7172c82951518ba61832206c40d0c1d453e2128624a29b0a6c182514b882e1842200c401208d4526867859b036606c415b82111f1e0ce417481c6a117174c84551478c02072a8a2c2110671450e02f8084a28317740d9513d807a017c89e513f8ba606c289ec5f50ba644ee84281cb036609640d851398bbe06ca89bc0f9010d44d607c91338832021a898c5df036144be02e807ea25b00f40d6512b807e0212894c05f00fd449e03090ae9ee310cc6b38f7101513e063bc82dc88b71c041c086f688ab1154291845a9ad317ec7c0465d8212197481744cb84b6205a262c4cb098902de05b8d68a24b0d741c45123806610cc81d51218af21e0c3f4503b890e1f143e1879b0f4640ea851c055216608b4851511f85360b2a887c5ff0395442e15190249bab07d42dc40b7a21e02dc6eb8dd51ba2107422f805507c2437c6ef85eb07a21e943cd910b1bb144762e7906ea0bf417c859511b8b4a191a88cc5ef20f1445e8808d66a22b170c0458033040602a47b883aaa22717347f7510f9ad202dc20e910ea22315cc282510f9baa37346ec80b707c2375c87d87a50f36442e2098dd31ace34d27efc4311fbd375605b84071ba943fe8808486a1df0da419c506984b20c5a792c385052539e602e902e9a670b940aa4b1f8bf23df241ac36f101f15c40c547238a9a114205bcd69016e017c41a8f25163e021c4078dd7020236cc8348e790e452c7e6eb8f25106a02dc699805f101e2c7c6ea4f098246044a6b3c0331e1134ce02f880f010a00fc6994b1f9bae117c391cb71027a04e458f90ef141502de05b8f251ace20d4391850921fe283a391c13916f102de87e8dd7221637346eb883521fa) (ReplayFast.packedGroup 6 0x3e6a3b5c43714e512d61e384b5086a078c65644b58a62149422b80e3040601c419b821d020a25d21e3c1dd078e01c4657916904fd0f1e13f85ef01c6080c8a883c6880310dc88a43c7899601c48a58337043a14c4292845701fe375c21a897484ff10340098015066e0874298852b0662149419a852f1e0a218c12f84b503ba078c200827f18ce32ec1e38c9488030cd42978bd917d22f841e3c5d30bea41ec608427f8a4a14c4206852b0a5e3c1419b833110c6097c25a81dd03c62ebc22c82630052004c00a821d01c60f1c624827f086e22642008c9684ff17d4101897504fe317c8458c9684ff080c0b189c90b86430c40188050e421e7c3b583af075609fc1f08f8317610f1e1e38c9b0b86430c21b83e70ccb200c3cf83aa878f17a41ca82030c2a17d41e38c5d191a174c2e190c3086e16e43fe88930cca1c121e3c5f5066a14bc7d8907b078e174c608c5b9245a19ca1e3c52b078e14bc27d8c5f184631a421b84db14dd2ebe0228c10896b0cdc198886304be149429585310a5e3c142068013002a0cd47c284b5074632f40ef8bc9178217d42e8907b0b7219cc20887f4896b3e145d98203175e0cdc10e840d0662218c1318c4f005214c4292816702c611645e185c3218610dc401880513921c843cf876b075e032c13fc5430156088c06a80a904fe29ac0468355067e15940be87410e6a1e0c25a816e9f0b0cdc10e840d0662218c13185310a4a00fc01e845917d63e1407a889914e53e160b38163066e0cc443180cb04c5292625b82ad149132f665e8045007e2eea65ecbc3007a317a63bc2ef209930460218c11111305940b1815918ba308c177814e90c7218c4448c3498cb157c18f4bbf8086304251ccbbb195e078c0e585f518c522264448863195e07740ef81cb0bea2f22444cbd70a4a14c4206803f08b20cdc10e8863189e2fac01f8bbf18be10dc51c822b111231625dfc03f03be07445df843719363eac6374bbf83a2171401d8615005218d4402870d1112068c08d8c1290c71494298816702ca3e6422c840d007a0cdc10e88631766075c5ed81cb0bea078c5f4486382ce058c1018863086e28e444480d31911222629583311f0a072a431cbc303ae31bc0e585f503c6326a206c337043a48d42068337043a05941988167177e48dc5f5886304be0664919486397d605940b3888910c632f41158c77033243d2431c88902ce058c069816502ce32240cc80270736218a5f5cc6524622faa91bcbbf081a0cdc10e853102ca0cc4292816708b20e6c013819904be2f2c644888918ca48dc5f54c6583fe080c6324c89991208b41148c78991314c429585250a5e2fec1158c089797059c0b180d2977f103419b821d0a620594198852502ce058c6448bdd1916316c5df820508b20e6c013819904be31ac444823301a62ff2206c337043a14c40b2852502ce2f2c6448bdd2472316c5df845708b20e6c013819918d616ac2d181d5081a321a5dfcc5b040a05940b38895086a10dc6428c810736009c0cc85a318d60f0420781d3177d48e619b821d246948de5ed8bd317b208a41008888a46b05940b3923697972f2c19b821d02ca059c91a820104062f6491bc1b1032e16840135235866e08740b28167114248ce4528026a45f0d541bb489582ca059c44a8897004d226644c843508622f8a44ccbe7086e3262431c1631132225c43180b5180210dc5e94cb9993a1054657ccaf03a207745de4caf98b2075c5dd4c9d993a077c0ec8c58993b318c0e88c74979705940b38beb1796009c0cb8c6503fe0cdc10e88a097970cdc10e8bcb18ee48bc0e88c64979714c40b2852502ce0664013839b0b4211649198beb179606c46324bcb873632742d085fb03fe225c2198caf03be32e40ee860f08362f2a919d23304022292919c5a12466080c452523383622f62444c16502ce22244438026a46308045ec522f8b4206c20bcc13902f13f5e2a98fd6a2cf18040369166a45b0b140d7522b814e05c2914c35105b20ddc913c77b0f1d489630f8532a44714f4858414982860524013522189f6129c28546a78d1e1a542dc46798d4e19e435f521f86ce15bc0a58188a43b169c2cd86a0a43714f477347138e261f6290cc53d1dce1efc2bc521788f2157490ac53d1dce484e3df857a9ef702bc23c817d1ddf1cfc2be472b8afa03bc39587f2863f05f4107c73f0af1082e107831f04153b9e1a4809d02e139ee24d84549a373b9c68d83e71ddd397e30d842899db33b473d81db1cbd09962b686f284c3099419782608fbf14e47bd87dea34b108c8d2521186d21aea907c36d0de948362a785690df2163a8fac54f23e9482e3b28234a41317fc0e452078a761e5a902c3630df60e323f8c1eb04de1fc2901c065038d4806053820ca3c3478441651ff8ee60ac28fec3630df60e2a8fdc6fb0db947e62b68fb8856b0d0c0d082b4a3ef17640d851b7822a46da8fac6ff0dbd47ce40e8f16a3e30e3c85ec6fd21791d1e3a3823aa3df01a40e351ed8bb206ba8f5c76d0ef20b623a3c7470ed147a619482b0a3cf15143ef443f884610fa8f2c5ad0c9513462688506a3c715a437b51e18f9e12f28efc7090f0d47764198cc2a3b7125408251c98a9e15a437c83690dbe1bcc37a863b2391476614d82cea3af14a422b51d588a6474e2eb83c2a34f150435f91a70d99))) (q (q (ReplayFast.packedGroup 6 0x2fe42f6845f011608a4852488982ca059c013889511122402431c331066e0974411816502ce00fc52280270b62218c3318c88911307fc22f8bf890c732e4455482382ca059c1f187c5007e291401385b10cc6322444388af03fe208a3e2cc5f180231bc0ff845f045228ea38ec04d18721c7464e84b5066e013410c802b0b9a218c83f90131fe11c7619b83311795164e5ed81d117b1164619b804d043212d42988525073616842d78a48880307fc62f404d988e059c0b28f990a6214942298197005600f4013804d18722f5c0b38165032e00f40138f99187e10cc1f188f1186e076420e8c48809b0e74621402b98720cdc198816702c648e444c802b178e32947c2804d1962100412f8c7301a608ac07f8c0508c6260a200cc392472428c44c8aeb0bea013419b833103963c54131404d896a30e485192391132444c575402b8b2200ac61c90a32472226457584b50b26100438e843317ca01341e3471d992e117422f8c9f180218642f7866304b6075c6374401805616442c98c39247210ac851889915d612d4298833702ca14ac292852f02ce3e6410c907f080211740ee8c66878f0f1c5f24593987248e42c88f85096a30e4851923911322bac2e68c17136d1646015842b1872428c91c889915d612d419b816502ce2ecc5e2843317863e6410c8bbb20fe07fc5e6845d14f100ae25a8c39214648e444c8aeb02ca059c0158bb30b222eec7cc8bc32226164a003c3e30066121c89187c5000e1c740544593978a0f8c01980e702ce058c5e6845d0bd23c1451c8bb50f8a1f0c069879b100e088c2c983aa8b2330e40158bb311322f14851923915d612d419b852b0a5e067c0ff8219195e2f047d8907b176e13ec5e784db222629dc22e8bcc805730e444c853102ca14ac292852f02ce00ac1f583f1192e3e64200c1dd20ad00ae61c9239096a428c44c8aeb0b9a00ac0eb906f17b50f1e22e8bec809b117c2008bd2805730e40ee804d187248e4851889915d614c419b81650a56149429781670056086482b8caf22a206647d8907b184613ec63484db113a29bc4448027177e3fc2015cc39247212d4851889915d6173401581d720de31c2015c531247214940b381651f32114c026802b18723e14851889915d616443d287a70f361c743e383c703ae306422e8911075212cc08e8cbb17e1244664f891118012fc660f8c1309962fc260cc16702ca065c0b184850a7a29ac50989050abe009c2bc81a5063e1fa457b831b0e6a42c22c8d239009a30e47c290a311322bac2c884b4982f03fc431860c9223132c63745918b22455c0eb907702ca058c6098159184a426c0a88c7b09ae17ac65e459180a2059c0b28f99005632340eb8c6d12221f142c8879d0e3e0f1c5ff84cb192a28e622e84868b23059c0b28f99191a058c1d583a90b2212cc65e8cbb09ae305c0a88159185124463cd871d07560f1c2c88bff07a2132c22e8c94809b30e491c90a311322bac4888051009e01346388c2d1f62323a488cc3903fe48e4851889915d6075c4888c7118c2323c7d89157185a056460c4911987207fc91c8f852146226457584b502ca059c1ca8a39090e1f0c3d183d10bd224447cc911318cd28e61ca8c3903ae07fc0b2816708ba117c4888f9918b2319c51c825b17f1244661c81ff03f2428c91c889915d612d4298852508a641fc64f8911183f319c64a9157183d24460158099023a045c1d4879912221c0a575c53102ca14940b3816317d22f246568ca707d63de457581ff18c6065c7cc8453083e23c40138041183a075c0ac8c7518ee324a575cbe9179232b46538f7907d614c40b2852502ce077463181971f32114c20f8a6311e2009c02081a5183a046c5754f7982ca059c2198c9b1f32224a44ccc39214622648388bc902ce05941ce8199004e07746318041183a3de4279923d82b230ba44cd071113148ee6398c6f18b210cc0ff8a629133428c61c8899179148e6851914b189148de83d86f698ef31dc6174f9b88163e6a919c5f10ded2f2e12f8bcaa463261c4d3916d84da25ea8a8c1dd18b9445604590a4a1170f8487490f507e60fb484550f5978a0f945e14c99a1ea0fcc1fa8c98a1eb2f1c1f78bc2a14730e40f18bb8a127034c07d508b900a325a7cdc4cd07793e1607480e317cd25ce13689729e2b04147ad4f058116036423190a2997b01441e94cbb82ca01040944c118c32405a5f7c1d518b52f562d2864a9763069410c4baf83c231f48aa8c5a94db175c205844b88960f02524c4530c9529160b28167212525d61198c6a90c70cdc198816702c617bc2fa825f01a51dae2e6916c896b09fc61c440d81ce10cc4ba427f84fe31321e3c08b01b202a213fc337043a103413f83c7177212d401f8c3f0a4a14c401f845904061daa3d0cc4307ca3122386c03d0e1a01f420e8975193a036407384cb18091c364318a63007a00a408d811d075e1e8438686090346318a431c03f007a00ec78a8525066a14bc16884d5148a048453644b5976600fc01e803b17d62f640ef8be90bde12d420e87f4896b2f545ec8be30a4a0cd42978bef05a2135452443c7878e2f5a200c16702c6034c12d81d717b50f1e13f840d078e12d4431840103c6301c5e5825b1133075c63a440183c6100464d804511270774631440181c60f9c2004863900a078c65348058bf2) (ReplayFast.packedGroup 6 0x14bc01482ad0b26016c02f806100ba09746128c2717e630b40ec81d1045230bc611911322ae02246188899181a30cc26a8463185612dc55f459380560ab6026802902ca058c610805d029e0bbc61a909d2001013601e8bca805301340068029007e00f401d802b0b2616742d2890103f218f431d8bd7186a30fc2e59135188e10cc15681a30ea21e7c8a98d6707c2183c62442ad981e0a9c156918d18a12406026800d005600ec01e803f226a14c429284530c9a0cd42978bd7186a30fc6078c470866315c36982d109aa2efc6284593809a164c298803f0a4a00ec006802b226a114c01e833517b20e1432683190da60b42443c5cd0c95164e026800d005600f42c9888712020e148dc81cb179d240604383e1001a00ac148822317ae101c20e8419188631247ad8c4700ae179c5fa845f01b64452443c593009a0034443802b070a315a443c59b010e0134006802b007e0a44443864708323fc2443c04d007600f4098852b0662149419a8319062e0b4434b81c30da60c2c81f86b90a09164e026800d005600ec01e803f0a6214ac29280f900fa0a1c22985930b36191c44386d30b1e0c647eb850a910f0cd480c4593809a00ec01e83350b26175480c4593866a191c80c8013002a1a9c18c404d8a6214945e6804d0fca164c042807f1202104c229840d0c960a0c0428407148a072c04283e120f2221a206c16502ce10325ecc5250c9a192c2ea86dc920305940b385af0b62009a443c901188d164e443805f0b262f3e8249002920324045eb80db17e9221e02f859300f61844801404d8b26013402f909d193a321c5f78c6a8b272f342ec81b3179606c4015805f0b26226444349b18bee198a44cc4150c21164e015805b00c20cc419b805f04ba103c16180890a4a14bc26a89b117b2444c5e78c8900f626144c188990b252f66015805f110d26c6298852508a600ac02d8061081e32145fe8bdd1902320c22f89b0979f0cdc8d78086979b44cc07c802b00f6017c30888869797085c8fb4891813a22425e3c5db1f352f161f383d0978705940b3819900da009a575c24915d52efe15684b715f126c621983e3136201ec5b54bb780d20bbc0e34bb5801a034a5d9cbeb040a316a575c16702c629ae03280d294c732b40ed8c72949315241a686ce9477322c0eb8c7894733c341bb4911820a033a44cc89908c2117c654490197ea2f5c6218c4f186e022c22e85e900aa429a478c06d228d22be2a486ce915b25dc05389b0915722ac45680d701b62f1a456cbb301be2f9a455cbb517a60394602489d866214ac37a48998a6214ac292852f180a302422e8c02912b0c2c18b488987d23eea443cc391892076461b486382ca4182411c82318d6078c63a482383ae076c6434591885a1e12225d0f51791103e0158c3917ae03640718bf500b62ee2206c5a10b46009a200c5d7007e103c225402b80560136026803d0802164461c404d809a1034015471d8f4230fa25ac5af0b42123c325440d88320212200cc49009a00ac1e3c41b0c21013625a83c7080201348898cac809b00ac0268401081a324483d8089196632d22c9c4b3023a32ec60d440d880230e40ef8dd6880300ac026819910c610042c9840d07d20fbc64b440d8b26100402683c70bf6072c1118c3917ae039c329802b0332218c0db840d192e2444386c5e700aa022c22f90a4881b059c0b2804d033210340138c39078e132c5eb80e70a621494015886308a610cc0808848881b164c61c8401096a0134015819910c60f1c88984cb17ae039c01e840d0866359c3ce87c7090e077c5fc845f18c1164e61c8401009a00ac0cc816502ce0e74013803d0b23077c61a440d807a208a200c4b5009a14c4292802b0332218c22983c72226132c61c8bd701ce0cdc0b28167193610cc200839d004e00f401d821918c630740ff85cb0e1910066038863193605940b38ca707c6117c4828b6b136201f401343c7988e30e4015804d0e3a10040cc8863066e0594198816702c60f1c01e8a45004e072c13180cb01aa0e742c943c7987200ac026871d080214c4292819910c6114c25a8337043216441e386011112208c206807d1f050f1e298852508a60f1c535882308662222411cc9b03be317a1e3c3c7104610cc206807d14c60f8c1f78ca69047325c22e8c9e8b2305940b380270b4216bc325440183f2164420088228b2300f491a44018332218c200859107de2fa40ff8c628b23066444390f30b21221e4318401110e22265ec81df17d1221e07381ff0866318c63391171471208e5f381ff1bad10062008be28f8b17d47ac471d809a17d484484b48b27311c5eb8c43189e30fc003c45d0866001a026c71d00991646298852b0a4a14bc5f281ff20ad013619b804d187212d4198825d0b22322488c8c9c8b2330e42c98331066e09742c8804d043200ac3e285ab110e07fc0538c61115a43c47f847c598721644026802b10c6208c1f08c9d0a6214ac292852f0ea61f12431c16502ce0e6c01f8026904730e42c983370b22013410c802b0a6214ac292852f08a6327441184090f8b1f146384823993a14c429585250a5e1d4c91d87c583a2415a2c9c04d0b2630e22c8c04d1872164c19883370e3a09742988591009a0864623802b18721494411886308a61f142198889112a07fc531807d081922560738c591afe)) (q (ReplayFast.packedGroup 6 0x315a88ac165053a3c8a809c0c720254436380906ca1eb1a048d34b57815e2d5a614c0ad06b630a2879cf511e2d43c63b087389447033c5118d6ea18b01a40e550bf86a63e840f5920b0f1542ee072815ea16f062c0478c88a1631a6c1674c8b99160ce2853c6750d7d42961aa8a39157d428e786817c985f15143188c2ea137008c065508b86a60d544ec507f8c32086a838c333057a0862830c42719111fbe3f78065101d415e3c590539e163f245cf50458b36427a81ac13d02b9407e19c81f10cc5407619983371ba9406619982cca0270314013500383123cc40aa4b37966e04e44fc50018d022e92339c29f0ce53f6616682cf008206c27ddc953129e16e27dbc4590816115a492c29d004d21de1b6865f0cc23e6c127818b18763e644928877015e35ba7cdc27d1be93e667918f49053e16e27c2c56d0a093dee6318b128e8f3f241ad87469ef33c2c0be4f278cea0b42618c6b518613c9612f8cb904c53c6e212842703ed3c561b686b50d6237567a48dd5067135fe1aa835113f134ce13a827b147d32f6055880f144532a61a98ca899771e347888a44997301948424cb59e6a0dea659c1b904e6378a658c1e9043d32be1398d6c995b3f6469c8dfb01b635b2654c3511541329e0728d38994b008c0664c9f8672327615b821899370a7c19c4c9992ea2e2264bc59f0b361aea64acc1705a1324e0678a231af9324619c8f4903e216e2511ca23158602bc4ec4a23815a02c45114c8f94723f2a646c1ef0199322e0f78c898312062c03180cc990f3c341b94c85856e4512641c01f02a9318e6318b66990326c48364c7d8932390263dc05b1b9131e66688de318ef017c0e34c7583da01bc793821898e70ca411b4c638e02318c635837b0f1a1cd4638cc1b150d31be04781f698db02bc2b2817c98d709ec5434c6384fa318c6134c69a0da26c47e84c67834a0882631c31718ae0962630c21b18bf0adc19c4c5d8ae20dbc37b4c5b8cc216e262cc2b7043d30ce13a8fa098631ac42dc4c2f814210fe239843e985b07c48a74c2b8f2a0dda614c56302f9309e1488e06984b02ac0c54c238cbe453a60fc3670671307609f856302f5306e2a48ee69833194c11b4c178666087a3fbc2bd043d19f633e87f6982b088410f81ed0521304e03a815e981b0f8c891488981c22222604c55d1ef5301e8458c98980b015485b4c0386c2298a600c27522d92f160288bc482f3158c0bc48ab915643d25ffc34521612ff6018905297f7043c69944a58732129214cc19505311c1e0ca870697f30d245f04a3b869a28ea5f9c03922a52fc62ee922c84ff09a413f4bef873a41123f0c0570fc12fae1b0882497d3118c2f4822d21892f0e1ce8bc297cf01148984415882a44325f2c04520692f8e8f4820697c3151c9154bdd8a8e43349154bdb8a7a2f661a285790f7e488a5e7c34d0a921cd4788816f236e3c5a5e6c541023a0d340b741578ad2055a5dfc5431dcd25d62a3897490171c047e847678ab6202a3a2c359026e05dc3a287430ece1dec78d4baf9f6e05ea575c17d22f203c255fc563027205ea531c287071929161a08d5e947715240b849838c8a3ed24bac09f02e124462b286f30dde0d3c3298f8b02f9113e5598b4504ea26b2170c447089e14ca16fc2e106460b7a32dc6150cb524060e78188915b2f5c06b8bf491570fb41f98c969133117480e4893a0c63e0a443c06301a51d462fa87509047007480f47518b9a42fa2c9c5bf075501be626859300de2afc44985d9005600343a881b30586208c034888703c648f460e488780de2afc411802b00d2221a449c893190e078462d489383c6224a443c06f184e321c0f08c5b0bb200ac0068baf02b230523a8cc9303c631f2037c06f00522ee4015806900d6018c8898a3b110e1d4464181d718e1221e5fe81d717f51d460158063066201a419b825d081e118c3a88c8912e91d4607d898280df00ac01483370662058c84485f30bea17bc037825f229624422c9cc4d066b00a42988525148a0cd43a885d91796085c0228453110e164c57588988b27164c5e04899948a1d445e58045001a085c19a8029103e32546488bff08c222ac298852508a62f8407e88ac8ea30cd40148bc100520cd444c90770ea122664808bc0866b2914014852b06620cd453188951131298e29885250bb22f2c10b922d008a114c79286dd0c990cd62958331066a22562e691130c1f421c37b4335866a00345e58a450052183c15644878f8e121a307c06501f90cd6522802902ca0cc4292833502ce183c5df82171f3248b47f888870c9619342d286190dba0e1407e8aeb14c63df427984f11129298e20f8bb914c62f3c5e68c4e979f329c0ed8c70979b0fac22e8b72910f42ec4434bbf8c1e2914014816702c62efc308860d082216947f8864b05062f2606980fc977f00a4156881f0a560cc491b48638086218a307c0290b9a176444c42ad8c1e0ab45e44bbd8d6e0c2a44cc899177129165de8abf148a176410b914b1892076c61b8c3b20f648b462a86bd18a129165228abe977b2afc0068bcb14892eee2fd824b20f12afe0148bb8948b452c44c490198da074c62e4899986a078462447519926078462e460f8c1e31d40e98c628c1f076c0f08c588b27324c0ed8c6c855b2ef40ea8bba8113329c1f38c9a805330ec19b83310a4a) (q (ReplayFast.packedGroup 6 0x2fca25fc11d097d39961b0818a9cb704749444cfb8ade052c0c64ce7a3fa339a64cc349177e3262673c67518f22ebe5d78bac98f300d45434bafa1e6306a5afd0f1040d2cb604e80ea958702745444aa195aa2a844ec915115860d6492449f9967e451c4fc8b2d0e660d6c2b28f7890ef334c6f281db1c1d204e1398279147d1d2e2b88f2e8c6f17bc91940ef816203ba1bfcf3506ed068e35584a10227158c5d7403586fe035401a81a30226189c31b8290822700d41bf81130e9607b418b82590a4a1b843a6c2c5043d1d2e93f81a28d5b464c0b045c98a8649f20d1c1a3006a0dfc2e486270c6f01bc83445e784fa2d9a2e4c1a303da00d41bf811304360d9418b41a3822618dc320837f1e5630e401a81f9054e03543a68e03062e0a6c1b48cef1b9e0b4469c85c90062068c3a5881310ee0b5447890d105de41bc6fc8e051b6e37f42f384db0cce1ab243bcdcf1bc63fcc0e9908719a20c2c01d912e8e9b044c31b837f1e561b4c703463786fe3cac08986370e9a3d0437085350aa60dec3c6873525291d3601a82c5044118de01a837f022617147a08b4d013e34e22e2c2c70d2e367c08e8b5e85830b047328e8919f50b0667381db03c2396a01ac113252630ec36381f9054e4a0463c842b13063d0432286951c220db479182bf058237446d085c5006a068c3a688010c6e185470986e910ed31e663c9293250230ec12c826924854a5619f927d19314a4e63c927f86fe49fa948c543067e49f608e816ea4f707546f24c7981aa49ec93e925d03da31e4947c05b00be0972940c37f16cd49f61b6927aa49b41b47e885710bee493293dc37f223b37d4795c27d04e62ab21c0cba50a8605848c9816c86ff044c1bf86fb2371086e630821b0a4a0b14370437fa4f60c341c0837f070a49dc93d8381061a44721c0c1130df60e041c64cef856e0612673cce703aa33ba68ac11d1e550e0693d83811a2a381a93dd1fd022546de00a802502513f6e1b0838a9e9f1a5432086da9e9b005c0e34f21813e05b268ac27315a531d61a68974984f078c0eb8e928227309c089836316cd0c0e1a68f208227309c5b3830302260a047a3862718e933f61f28d1499ef33dc67e81d91a453c9e1a68f4e98f32ec403f43039aca044e613830324fa044c5b388d3836e0c3463b81c700d248f4469827300ea31e2646c07702bd044e089927a98f7017463d4c8b869a3c9a45ac34d0a9246da0c2c2150671044e93e8303022622d41868ad304e6061402d8d6d015a32cc4fc48b581aa22d410c82211fb62b4c1398c9d22263fca469caa113b201d409b8cca916b03540d2807f030a2b4a089c1130a4f15c40ad418584e63d320adc18900c6062a089c30301aa044c0ad8185191a08620adc11302c6234c8d3830324fa0c3445a8bad0262149c4598ff300ea056c08a811d05a22b2434c8691215216e42f88c5c8a4f044c181927d061a149c1398de319a2074c6e7452781aa01fc008821902aa15bc85b411391a6058c181927d061a22d40d282c30672408c64581130a4e0622645cc8b101d32766f18d6d04663802645c18301aa234c0b18c8a91a70c0c93e8333193922d645a8cb311a5183e7f7860ea4fb309c181838716cd0c0e181927d24fe4344186838523961bc293ec30324fa0c3493f527d86060354148911d870a37cc56981b91679288e407906d144615c4031818894473f442fb9280860749fc1818a230536066406a838b24fa0c142ff86e30396007402f928f059a4474351528f8536069c10882171862189419c527d853601a417f8fab103e1bdc2958339042249f4351528d8bfe01940e54a23944648f4181528b8c1a3fbc2f886f086070c0c5115289869a3c848eec73d23b9445e826912e9f5312c429940eb94761c9c075430381aa058c944829b0602445c14d83030d6a0ce410882cd1f521a8a944cb3d25122b4a0adc34d02b63c82944c1b91bc94a1e15e8338a50b0a7419c52838eee1cca940d0792055435e02d90d6a4ff0354148511780ba445c03f527da252445e0d29116a4f7309c5b3527980ba055293bd1cb24121bc293ac26304ba17ec939c05f210935a602f8d68a4e300ec1694c2786e2309a928c36d24a149be1b58f22a4db04c40c6526b826e0b72934c545086a1b3a933c00d038d499623b80f0984f09f4613526386a20dda793cf211e2e0454793511780760b2a613cc27222e497a930c7011c0d497e18b925aa4bb01d4669525b8e0238623f7c57106de1fba92cc29d02120b2a613c70101aa309a92bc3410d9949560438ce2a4a71adc37b4c9381aa324a312c5310c49305e60b82caa4a3198432f8f98a49f11cc5cf524d9e5e04ba925c69705a1492683a8c6ca48f0db4330825f248b17fc62e426786da15c479785b9202619841335243867e2cf45c88351248343344ba523f851e37d291ec5710fdd48ee197821e944703545115239a2c6382291bc6530d4a317291ac35518d91486290852d08b148b639a827b22f148ae0cf82d2a417067449251e9886e3b1a8ebc36d0ae2202c127818aa36f1b3c7a88a3a9e9f3c442a48f4f0d9d46be28f91d6a34f07c419c4cbb868232ec1bc518d80b6020a8bcc78d06f145b6352906ca2a70dbc055880ea2a3306c51f51479836294a89acbcf22670a543c05131865208c416d512386b605f288bc2590e02) (ReplayFast.packedGroup 6 0x1d7e0d08a86856b04746d5420b950e0d1404e81a1056a2e445f087390e6e1d843b98be3041619d483442b5950e068404e85551f6a1b74313867504161d7c3b9811b05694ad61198e8ca5670cec15952b18f1630f2957c4250c914ab61a086ce844b089416c50618a524182955c1eb06861db2935c29724d50aae3ae876d0556082291ecbad247a2a1a954ccb517fd4a9e5198b9f254b0d5451c8c6ca44f498c91382dea4bb0d1492e52978aa2116494b8456a547086430c85d90c8d29761a28a5c9963067c6584a5d94ba3d72950c0210036032294fc6ab0d7d4a7631d8641186149361b781631e92493260fc329052a307c11a529b8236057294cc01f0032033294bc3b10935493636f863b24994a56313822094e30d1408d8a7117fd4a4e69d8e0d01ce37d2914c29724514a2624d8e40868f1a242a0811f068d490619f9240a5030dfc5ff527f884611cc2344a5d8242297293ec12b023a368293dd2531c0d47fe09c815c865747fc1954b5796ae2812936c0af02f1494e7e8824f10693f662a3843e99f7189c36f46859e923f6233dc36924a5166633d86850b310aa61b38cfa840f0aa4103526186b21ddc78582d902ee06dc055825c96bf2d7c39b525d9e961e341bb519d849e0a3a878c25521e1292e5d68a4b18361cf44198f3b24b9292e01a823d14952cb62ec803d03650c9613c8b2c847b15248ce4239847a0c9411c525d806a2c4a79cd0011e7144e62a48bfea0e717d465c5001a44e0dca7aec3450a8604840b741278076049a60ec35918393c562cd869c9c070ddc33a8f2a95431cd40b74a7f808a44e2538c7370ee60aba52ecf5d05651716008801900fd0e062a48346837b49ec7074035837a0e041b2829b154200d406a9001061a29741498c3914e2155470385c51c061b8431f8a7f1e2a381253fc6bd1bfa184430686372296104429484528b8b0c3434b86d3058a17146ff8dcf067e0dec3c6873514fe081469c4f158dca3cbc78a500181aa00d425f925d200129c601a80d514e241ca53fc5c914fd41ce24c90731a8132ce06f8cd087030e0401a8a5d01aa0c5c8004381954249741c086fb006a2a8425f86dd0aaa32ca1c0c03515421a5c1c0525da3fa2a82927c33d0411316e32f8c5a87032a1c04e8380a4930034094475b8eb61b82921cfd51f2d48fe1678041059941ce9278b90870301d45d2811d07012ebe34b85530dc12a865d68baf106a02ac01a8aa1150d318e41a836b18c60e32550c4bf154132ce5388cb298f3154422c852d09a9318e1278fd0975f2eb406a8baf18c62ebc01a8a5d01aa4002638c3e117e52ebe638830d037a0d9414d803501aa31e461d9243175e41cc91f925d010e0ec420c845498e32cf401a8c70a0030a4c6fa4c7198e228ca5d7d001175d490e5388d3aa47f40e43ad523d8c622e42699c35106e531c66998c7098d7174c2e782d294bb31ac13c8a5ca46704f409b8a2ca45716b42d286baa3bf1cc43a150398baa1922365d0390d95464e2b686f69f2f0b2c54481b09ef717643244d338e662e7c7858812828f051c0a0802695870a24469c06904b9204e1ac8c6c897f09e4543428984c609742fd9084837b2b0c01a81bd10260354469830d051230e414d8369067234e45388555097e1b8431c8c6f03ee35b4007801701ae01fc66844bf806a06f440980d511a60c341448ac3053630e41b483391a7229c478d8675058a1a5c2e28dcf1a660cfc1a983730f1a1f3470386d31bfe3d7c10283a3097e29fa561c035037a204c06a88d3061a0a241538f7b158634e2469c1bd062e234c01a80d5197b1bec1b1828d851a0e32469c035102603544698a53851e498251fc5511f2d27e6007808091a70d8c06a8035037a0a344098d3911a627e441a80ab147e027452949f9997a27e256accdb199e07546664a3f95aa28fc550c075165927e606a8aa1019e27e40dc8d6aa2bf00340664a71813a027c5385133801e01fa878c08f22bd32ce69c83851a95294e1b08a53247a32ca834c6270db53f662aa8fb50c7249327cdc0ab24d934ce51f8ac900ea04743568bbe99cf19dc3824c9998f60202254c6ab095130f619e8378983f06dc1804c19836e30625efc74316bf1cc40ae4b3f9e36115a544c2cb0bba0b3a3b7c29b183d1d8e78581788eb70b342ec8fd88e2b3c6c19c420d807604a20dec1bd19ce00d406a8a89167e30f41478c99069202740f5875b16be0a545ef86e10c4e08343b187610e2a3b9c289906906a61dba5efc1eb013a0d2461e85350e762f7c8344c9995123e6a61ec27504de297259fca89006a03546998aac951306f437d803515a606f46738fd70db61b743138555150e0d2404e826f03d63264878820c837b339c01a8ad304e606f45448ac3069207ac5af875b052a0a6c61e8b3e837b2b4c1398ce718f202740f5913305362d7a0ddc1bd0376477a88ec063029d30f61ab8c3d0f011d6e1a487330eb605ac88e820696bf0d2416682cf033e04545af515180ea05828a3c1eb040d44ce0f5809d069209cc3628c1b0e661ce43b08207033e2cf4166835722652d7e5af816aa23b045491550f380b601fa834c29505361e041ab8b1a8a3715843dc87d308d2146c2704d339a6648fa673cce7006a0354147911c9f37035401a828f1f3629727bccf1f06f13cae78f8f16897f150c25f4e898862))))) (q (q (q (ReplayFast.packedGroup 6 0x4d6e2c485831e5d4d5e3828503269316bc2d485a10b663eea487c6c70b4216cc259869b121d389639b87cf0975243e1cd86811c491c162a487050fd2396c9ab47059e2211bc1cd8704916b23ec2378549073622d472d9349121e4d5c3f48f110e0b2924313845526a51aa604c862b0e061c1409d83cd0d5213929abc57926ae157427f891ea69311bc281935b1211243e499890f0aa24d229abd3570af14d6e2a69348a6b310d471053578aba156c4915355869a1cd4788926914754d4e4958471122d22d6219843111694d4639a8f11060612dc78b534f8ad23cba9a6c58d18ae4d2e2c085871e5d4d261cf839b08a5436e1cd8e28875f12dc1d742e985d2436a9a3c6190c3a098a5eac59b17a94d1602f90c0a2ab170c8aa534383be3ab29a0c47b08ea2e1299fcdf503be383a98bc56909354b3e3048b7ca2cf153c98b4bc3808a2f0c8b34ce799ce1ff279bc34d1e6e2922201c40301f24b3a99ec05508be036c606533b80aa117c7fc515580664cea3ffc04122a919f63ff867d0c650eb62df83f307594cee21b83aaa67313cc8bd52cd80be4b3299bc73d18e924062c384ec857b0bbc480410b857a042a000c3e30862170c1e8800107554cd630a82050c694cce2a88dcb9b961352998c97b04ee269a6e6cad503c2076c6e6422f86aa0cec14b8373045e1e2a997c11d16be17227e1c3550abe3f0a964c36525914cb6057847924c14cae08e830326531efc3b353278ad60d840c4501f9e46407a27bc4f7231d1d3e2f6874e8ccb10dc019866521854c966e88de503a6334a991d1970cc54c8679a8302a63f154422c475f8ebe2c4a98eca810c622e2a98dd31b135a11ec4d9531b890211fc5b6524980324922909d21302d94c6609b8359041d4c5e37f86dc98b30ccc62c53158a9215d47b08f16a6270c0c83a817aa6231bfc1c6481d903a495a987c377261b3efc2be514f8c72453a985c63f0d261b82984c33b06ed3e2e05a8f8aa3c31bec7e64689a35a1a248f04f218a8e3c82444c0551111308e0fa8c22a4470d149115307866e01bc313821ca3470d5c8d1503b87c640ea32ec0630cb92f761a48bdca6070cfc9814e9f83be074474f43dd89e60f72366c34b0d994c161a48170a6070dfc0b85301815a48ca7a8cf5123cd4bfe1aa8abea5fb01a481752fb979e0ccc10e4ff586aa3fd2891c0ad22454be61fc850887bb01ac1ee473f8e7e15ea96fc55f0e661cd478587e902fa03842bd4cb399664b7c66280e91ae9325664a83bea5ef15f497acfbf06f54bce14f9024a5e310dc6a052ef821a04a2976c41f07360ecc2dc408f811e0ce2975c011053a048c7cb4f0989563c22974c07902bd37f66688dfd03b6378a96dc29f25b51dbe0b1876ea5832f3c3f44c27984e4b0296ec33f02e127164e2827d25b94b9e2e785d305994b9608e815c992b011464a52c38d4e1b82653d2c3194d309e61392e503b233c2972cc271a094b8e1ad820ea05b17fc81689008ec71d8c3f34f09853a3c22970c5d922ed4b6686892d9062d4b7e65980dd01c2336296ec95b04ee271296dc691204906f60de8dd08993003c00680c88987132426144f998ba0dbc27c8188a3d347a476a4ab7948a2ada85fc26d217d4b661b486f6a5af1b143c152d58bae0ef2969c03b05a14b4601585329a5334a49688d4101ae3362968c0db01be3302967c061259b00f4041473f8e7e05ea694cd751a5203946624cb39ada32cc6fd420f8abe083c0bd52cb86aa428a964cc310ded43be14d90eea58f156c2bc4e6b9cd64b1c0ea81e119e14b1e67481db1cb939ae7358e9303a63412962c4f5031132560218c94a5874b0c6a080e319b14b0e07380e91981329e6fd8ca719a14b067408cf903b63aba95fc5d304414af63cd83ac96a314ec29c8b50a5773c2c7e549259e92249419c52b980c2040a95bc22d045237ba953c5a70b361a6a7bcc3411ef2495a4aec95d04fa4a9a4aec95d04e2258a953c27313a14a5652283411e6d49862af835524a715ec39f817c938b271413c8962a4670d6c63249cf86a63e8461e89ce863f157c1aa831ea36b0b3c33490b1951242c28afc7c10af9320e00b8c82a26716cc2d486ba845f0d6c117511d8b661684350468586de1a12531c36314c5307e13581eb046d05fe0bf8131183d33ee2928cfb00dd22be1a68f11252a22ba52ec68714b940ce09c8bdf157d0e063418380845f3c2c3bb878102ee08bc16c4b3786720b8c12e42f785ee3e3a34ed233166d17762ee869c90474a8441185b885f30be419c4f39a4c2447217cc2f92369288e1a88f388bcf0bcc18a4239837208e43be82de8417082c51185e71c0d324e02d913301952d5e007915e9447082c8134671801e003406543118b8a49e2173c03d00fd082e06a82e71c320a44929803506220db410581ed18ae40cc378824f1afa2d5c19f92a685cf082c511821105020b9c6498363006a315c19c8671054a00440d9859b0b3a1aec4d8908e85cf082c51182111c320a041b18c5706720b9c649d06d1925498600f8019019119b6797866c9447082c51182811925427e2f7909e94470a041b180d51445208e411802301912c1e08e8b0694970a9419c468582c61a1225fc56d241d082e01a8b13149612fc10551b5821e41a633882a498e706e463991b497c704dc9304be1862238623b9c1db1d19) (ReplayFast.packedGroup 6 0x3f0c43f41b5887e06d472084b50d5223ea0dac43f127e1d2c00e802318ae390479793171a9610640658ce31afa035c42d4089887e16bc2d081b512b202244248d5d0c921b7488e836323fa32fc15d8cfb2715357642489590dbe22aa424c43f109224fe2d785a1272a192a424c525011225640da8363115647f465f86db27160aec88e4089836a10fc2d785a1073e0e6c49f88490ad247d47ad864b1eea0222424c1b512b20d8c4248f850de521264ac843f036a24fc42486ed0b5e1684728864b0aaa4d7a44bd091031121264ac843f036a24fc3138fb512a60e6c2be87e90e6a212444b84991ab9212690d8bf9109124fe8af8953127e15f43f4873510b6012c84d515f8b5e1684324856922be15342c3934f8c9e38e28afc5af0b4219241cf839b1e5e11643278c4c9df7193c77d509b977e22a20dac1b512b31bec455c04b12b1193e8af8958836b06d43278cfb26cd022600e8015272e020404488ad2135193e21f85af0b5216841ce801d002a0e6c3249393263e193c4a9854b0a0623ec9a780810c1622ac624531f873e0e6c98f53938b5e16a49c941b58ad2254c2d786e90ada147c1b1843f0b42007400a8509273e4e843248fd7071a06d49cb914b103e10649a653a1873e0e6c22c539f8b5e168432586df0c9d4e762b68508a72732fc331534d9b9a3922978c2831e8d301e37d8982887f16bc2d4839112a614f4603885b00962564331892b0aba15dc3f487350f6210fc2aa89830e961bec43f932d11d110fe0f6885b122e027c4ba843f067e189c9c988e8980f0e444a9853d0ca616bc2d4839b0cc6301c025857d1c82387462389590fd21ba437d8f5f0e6a3cbc9b388e9122e1b5436b8939067e38f49a68e38980f254c495855d0506012c2be89590fce3d7c3dc8917092a108c20c8469015603ea460ce1d25e238e2406c5af0b42192c5d788c0889720340e68d6481130f842d485a1073a00741cd85551e5e182c603808908954d9e1cf839b074213142619366a737047479053998692080c0b853978b5e16841cf839b08a611549cac5550c914e4e140821ca723030c41a538f8a7a4dea9c6c1391b89252e09c894a919f20dc1ce839b1c3a38ac1f28e3690e70cfc997486590e6233c09c8864a71716bc011838d06720a1c0fb4a4b83ee292a7e1c53d067e3f0a354c39b0d5238a29c4cc431f9222f602588bca70f012c4a553858096217a687c3ed1a1d1ab62e4811d0d594e0e1f0850aa7030d549bfcfbf06ed4df6238857a8e97058c3a55343a6863b4a460c8c117f2222a828d0510fd11fee29e87faa26715b4899537b8aee4de63df9222a6ef0c341c54885809622129bac3630671471e7ae91c709791d1e0f580b50e8d4dce37d8fd6a6e33c7c9175125861a44929b7c56d09f54db63318c5ca123009400e82f321214dae2b88532a6d30e6c1d0869726cf154c26a536587ce336a7afc39f073619147af4f3586de32226b1cf3502dd357677484371ab9356614d830d059d22d61a0926286030a6c186835d0601193e025891b0b5e16841cd864f1152029c5fc8d591ac61cd421888b48d530e7471a86a907ca39229b1c025002a04a46d59361823a24e225bc4b71271242608e8908a6bf315c797493f809624fa9aecce303a637ca93fd27f0f721cca9abc85b08f224aa909c11d24254d460988159031a02ac076534d886e12dc0b95349819a20d2871c54f073e0e8487151ab819611027adc54f269d22b67ad88ad177145ae1408f46a1c7058c871515f922e18c4452509b891a1244422500986c245aa406c35f20111c9600e909a8173022c40687250171438e2b58532a1b7118c4954873826e04f44394f518ada14ca726c55f06b21cfa6cec1391b3933f62aa89589887012c4974933a1c6164a486c6811c9923261b5818a8e0b0e74464870518860f8c1c84705a6b61c12482c5890a651c16382839091930e6c9ae404b91920e6c1ce8e1b00961aa470f83ed19aa0f8448248c980961aa41f088c907ce0f9466d8905803a005404248c980961aa41f0839d003a005471683f3010a335a41bc39d073620dc70d83e91c3d20de1f183ef1c591c161ce839b1c520f8c71a46a987c216a42d0860a8b8f0fcc67e444d9ea22fe2025c04b26921c141c8d34d188e4d6c7204097850a4622046c29b061a2f3a025c7050afa0234025844d07361fa439a8f1126a20c0c78b8a49022a19d43138c7912710236226808d0fd21cd47888a3b086e2922046c7050af9012e382857d106e113438288fb07221f9c3f487eb0f721f4c39a8f1126a21cc41818a3b1e2e2924484803722aa171c3cc879d09fe200438f8677121a045c2ad804b120a1aa4054808b011a4264234404b8606045c51d88370722025c381804b0276057a2c2c09f23551136382839b1c3a1c142c2934911f60d342a486c7004a007486d844d22be24cc247870106c6245c05388a512560a1c2ae8f470af622ec3f387e91e163c447e48d5f0f2e21fc49c88c90ae206248c484ff02a9457e38285852692243c51d49339266216a226c7050a921b1c2d785a10c4e29243238831089a1f042bd85590abe1574797816310d924ce47d839b083201d466a490f8e6a22d63f4857c8b17457c4184585916a436c1cd85850b1630fc79748b587363872382c8fb116a1c141cd890f26ae24cc9aece29187e)) (q (ReplayFast.packedGroup 6 0x11ee13b8a72873f00542ec8c108723004482541b5a6822db20a7c47b08e22dca044cdfd0112336c0eb8dec8113078c0ec8cce809709f41bd402584f630f2011c33f24c500763e787b2802b00544a98391009600544a9814f036a0074011846f004a140c28088ab21c6032c1cf404b802a254c0a781b50e0a210a012c8fb08ee24aa00ac14f096e009400a81b5009614f43f487351dce022444788ed244622fc9b48baf022a191479088da81131fcc3ca80150ae60cfc044922f10fd12de9ab857c804b00540da814f0ae6210c19f808910724d5c9c0857c802b4d8400a853d0afe1cd43f485790aba24aa00ac573004a005409481b5029e012c4708843023a303c282856d1e5e33f446d809f1a6110fe0f6828304c502260da80891fa21d2c2a9870087430dac3de439d8ade09fa1cdc5690ddd053e0a783a112a60e6c025839111fe11bc906439b8742254c2d4814f0b42182c1ce839b119e1c749a543a18b52053c2d0860b0ae60e849c18509036a0e741cd86a90e3a1c042b693668743053c47d439f90da10fa0a7c5af029e06d44a9839f0e0210641f085b701120e7471d8e2b074203cc86d8d74874316a42d0860d1c6e311c00e80151bf60e840ec86d30dae37ac71e8f2f0d7a077c89d86e51bbd0e86044839b1c7638746fd8e390b8619946a0439f829e02241ce8e551c6a10644118e40829f16bc1cf814f1c3206d4012801507361b943808e0918763cbc2a986d50252385425b8da0829f16bc1cf83e1029e0b54044839d004a00741cd8c5d06d21bdc2b681511c2e38247058cd31b721f843fc85050f4a165425992bc829f0224012801d074231740a743a1873e022462e83a110ca36e21d0c39d07424dba2dbd3531ebe4e5a2d7c493241a1404281936326b6009400e816302a2012c442894b18410e7e1ce839b0b521684306841f091e124c1cf801d002a315c6718e4903c2078c0ed8de11c0e45246f9439f836a254c237831701121c041b4857d0fd21cd41cf851f0aa61bdc35b8504873f06d418b8369107a1c042d485a10c1a0c6414d82a70112009400e839f0dee14ac2b681510a0a0c2c8b2880c873f06d42db85af0b5216841cf90d30dca19b461b8c4903b62ee241ec08906de225a411c45d125516ce055883c836b24244588953104602240da85590abe23a444241b5904616cc37d88850b661bec42688b112a615ec3f38f0b06c6022498c81b5015622ec2b686f70d6e012c46c41b5836a02242209388917705e49c345b3836a298c2d9485b89b637e2426c1b51162254c9a98f5f1155208e1b081b50b660a1c1c38089112d1c962b888e88b67216c2d98835011216cc0b18c5d0e4a00746524725836a02242d4801d03da214417e90848b6706d4044801d004646ac458872512a6022445d85b3104623a448d888490471b9446e45b38b5216bc2d985a1104602241ce8e331af6213472947259162254c04486a50e4a232437886fb110a22f448dcc4306b6302248bc35d127d2326352808918b922a61868fa28e4b1a940448c5d011206d439284409117363495a8ec290a30d7c1408f52907f37c472982331af520f695b8c9c896b04dc72642f7861a47f20dac8b112a612d4454853d036a1fa439a922305ee20fc41e834902de172408a936910a10bde4588953096a14f40da87e90e6a488c4548089004a0074773888b122e14ac37d85710ada232437888dd02a24494186829b05ee40c248bc8a9011223a20dac8b112a622a40da846f011215ec2ac88e98df63ee2454c4b51162254c02593851152485c49744b59162254c47481b508de245c2a981b51162022437d86df1f7212d49ce49178b5e1684324804b1152243c5fc931f123523a647488b10a1523a64588953036a24e429e8089091e12d448b804b11521bec47449179162254c0da846f1256245c2ae894692b30d242e44947814e484a49fc30d2299225e2b8889718b9248e9ae8de0923f2fec19c4909916214f44a94845a20621140ef81d11d2523762d485af0b6616844118089073a395471a884d1af9232604483630dea44cc378c3630de106d69cb81b490db0224436845d0c97117c6bc41b58b5e168432581b50112232446e88e98dbe147c7dc48dd8b5e16843258efa919316bc2d0864b036a1bec9a741b5836a22c60448510914b0fa41fa8d0c90db02241ce8e2b1ae61184718484d88c621b445880ad1099226e1b3818889a3134436e485f83ba07440ef8cf290a7397473181d719d1211674081d51d5d02060408d288e0b0cfc025870510be21148718501107242944294849990e4bfa41bce7d03b23982327c90f244509fe06188c8811309fc4a980890c9e4d4a374c43308623512327c08908de0e7c1cd84530aaa22aa21fc923123e21b446e813910e509fe044827f0b52168421f88fb0c1620da21fc87f004a00742818501236e24e40a88947023a367213fc5af0b521d2c991854b0a9a46dc48b893910b6027c08e8d30836b4d4c4a94089811206d421f827f1eca457a13fc1b5087e254c45288ab109215549d04089836a022421f86e904fe16244a987010aa615542be87e90e6a193c44d8bf9121215fa44dc89b023a15fa424c57d0fd21cd45fc89168c9f223c5fc88da84ff00743a58f2f189a4e84327827f0df221244a941b5887e189c49f81b50dd201bc797484991d2) (ReplayFast.packedGroup 6 0x201c32c4d9b80be00f48a444498892110c8064d89858a45026b5c011001a05526a8c03d228533ee2c684170a1132769949222992b0d549844c73a686375a49fc36503da4c1c7d3893e85470d9419982a304c5020e23c8082917f15c445f41a386b2068a61ac33b214906d60a781b482db150c0b64c2d82c649ba1d7c037075d171e1f785c691530d744544c05883a4d125fbc3e926752fd62aa930a977b0cfc4ba480d865e203259bc63d1859099e0b1826685570d0c15541bb832206ea536c15b2005288e1b28b3692870d5c639493ba5aa3252484c33b1445238e19d922891a30d5c89844f98ae213e2461c35924d522ce30885e0915b15b41ec8c4317bd22462b68bdf0de5219e1b1885490c30d8c2b688558df63014474402586aa00923b1c479015e1d8c2be4015a0ca005441a4853a6fe15e241fc6f912112016322821c8ff709a46c48d9b04523a9a0cec19b033a4dd23d0c55f0af11dae09f8dc48dd716cc64e8d79045635aa16bc1d103be3a92064c85303a2077467840138026215a010cf3f1be1004e0cd801300420dac0ce81630671008601086eb019205c443d40c980421bac06a82d70336065c04f809d01921b9e19f83550abe3f0c1bc80db2145008619888e480270cc447288b706a61bac37380130662035416b88b7004214f40cd81972482251c064c86701922182010c0d52542066c0ce80ad17ea35b46be833900420a3a375c0130b5616d42d185b11f751b9e06a8e6086630d8c37d8cfb1e91020e13780b10ff5006e13d8d508027020c2b486f91b9a48342a785ab0b46004c2da86df0dba29b43b586a1003613f490840838ad21be46e6920d01aa153c2d58013033616d436f8a6d0ed6006c19888ab0a0213a47aa8496803715a400d80d50b6216ac009819b033a0ce472886f5115a30fc5eb8663100a40fc3d0808311210b5e0cd819704d20b5c10c8efa85af066c0cb821918690326322821e804324ec375838304d2066400d802106da1b9c1b480c910f6250c47188b311a2215441f80ad006a2fdc6b588c305ae08ba4a1c85712863f0c472494388f2249a49dc36f05060e0c1a7826911ca0cfc1bc878b1e1622dc43d8fc9124d24d619f854702dd235e1c28df29103220449a89429103250c27e888106fe24ea440c35506a222045de88d6926b13f472d8934925f152419f8379125e3de24a1cf5f12851c1622f870492870cfc4a190a510f524be33a878d125e0b4a7dfc56b03113a4e2a08681103939761a093710f2d37fe2ae8fc09a7337fc6a282019cba34d41008d38868f3a4c19183469f5f14ec92b4f2b9e560dda7afc1631ebd068e09f81a2977b0d9c0cc819d02962ef27ccc55d0af13e2e2af8f878a7615e27c2c137265d3d7e1b78f489eb70ddc410c8210d853bee4728efb10ad3c7e2af91229b13194c445822d0456362261ac3631869244e48988a0986b228478f819b033a0ce40cb8c35040230e2489c9550c62244a79ac5ab0b461832797c1d919d53c7e0378f489e27214c67c81d31d013b0e2d585a30332065c3068ff29bb30d847a44dcd8b6216ac3798ec30ddd2b566e68ad51bda074c6ec4efb84f62282761c36d0cc53a4e8d68f1f261124ae2b181391255398e1a292809cc3006c010934892a7254c1bd40d781ae338a6ffce5d1bb607fc6ff4e5d840a080c6e74e51803600ac7a44e4d8ff23eba71ec6b70ada409442683d89bfb26b46eac48108ea26da5d9c06f0c4e2eca131c2630fc209726cec4791449363623889b69abb2d7c1814d3186c215ac0ad932717d6058c8fa86ff26220e2c846891e9a1b04fc35583591e3128e651c817a99fb151c04f930299e71b142a08782999f15ac45d4c8786aa09d46439122994b0dac4124c91a4fe25d262dc56108ee11ae1e4846a988707d48a74c3186a630c261ec4810af930de09c820e81df09d40774c31a7222a8a610c5711e6930467868fc8981f09b44144c05825e1bca00ac0bb00292f7e35986af0b71254e7df857892970d048e88378928f0cfc04e922d26090e7e0f6839e927f07b421f8283073f09747a3839f043124e62b486fd06c61bca497c1150e6a0c0a495c355124b2f7c0bd491b86824292484c5690a9e1bcc09786f491ff3e2c7e4437f867e0dfc2e441218a8604848e348fb85de31da476c3e90906402c7fc48e197ce4b8422a48dd97ce31e246dc27b196a3b9a097c5f70dbe186409748d980ce3e32467c45517ca375a464c5370af122fe1b78f30917b0d046af8f1f116922ee2a684910b1d1cfe2af873e916317ec12582e9039122ae87786ba802b00547894897802a4b22447c0151921221600a92c290ff0054905486d802a2492432c0152539051e00a8146909b005462d4843802a404a41ec01524a120e600a8f98904700546ea480d802a40723fcc01518611f8600a8c10829300540a446a7802a1a9a3e4c0152391197600a865c8f7b005481147b3802a405a3a5c0151f8d1c7600a87c8825f005409745b9802a16e2013c015004d1c161f48f8726751b9622f8b728d13150434446a9807e0efa336d10f060a071a041c2830105199658a8a4d0c622bf2305c5cd0c91170e2fa92728b6f15745ed437d88f20df20b8c355067e14f40b8873525be45e20b6c11d02d916be1b191928b530ccc16545a19e8e2f9a2cac08b180912de6dc8feb19a5))) (q (q (ReplayFast.packedGroup 6 0x37620ccc199032e375c10a82051a56356c1198d4e842b3bdc75082331b2906761988107820e168c2da85ab0b6208540ce8fba842b249c472826904ae08541aa883510f5085629e833f1bfd041e0838214855b30447d04257802606640cb80f304ad067637c860d0339095e79a8ad4842b16ac2d1860d0e0206720ffc6e91a79073646086e926b107260cc81971e6a0ab20cec199032e06720e3c5ab0b46065c0cc860d269906766f0819b9c9207546f940e58a4a3d2206fc53b06f9004e0098955069a004c06f894f01ca041e44088e481bf037c47280e58336065c072821f0c4e01bc0ce40e590ae228404e8bd71e920e0c6a540df8026255429d885704d2037c1bc87930f820df449340df86e215cc1a98355116e475c43d40db849e329206bcd7d01ae352a036d1cb24121bba010c1a510fd001e17d82f50671001608380530e0500062ef8e27000e391c00083e107ca0fbc1f98e331c7e33840028e0520b2100c0104005800e391c2ef8e2700020fcc67083e51c6601841f081fe80030004727806d000a3382036c06d1be2001c7238c5503c607847028e1701ca377a002c0011c9e01b46f880df000a394c0038e470bbe389c06d8ddf03be381470b8407083238cc71f845d1a922ff499e87991af61e8c1248ff911f6015c6e140db8002393c0368df100be00147298c55009a176401e92e11c0a35240d9913b042a180470b8e3319de0ba47828c7704ae35ea036c0071c8e076c0ea81d919c2377c0268e04800b001c72380051c0a01b46f881db03aa33840268dde80db001470280071c8e315470b80e51b8e377c0f08ce0800b001c7238c5503c607646708df1039a385a000c0071c8e001470281e303b233846f88e1701be31540e68e530002101c719400181be000420c8e3e8003001c72385df0002389a002c0df0bbe389c0038e47000a37c40ed81d519c2377c01e840708321f947198e3f1af64cf46a4400581be177c71380071c8e00146ef81e119c2371c20384191ca638cc0008e3e800b385c2ef8e27000e391c2df8c5500da207c72985e50c2a366c6708d4922aa10dc3cc879d0f3e1e8c40090990c6607e40028e33075e2f12036c5df1c4e315400b800d00ca01b46bd8e331c2e071c1088d491162036c8aa41c7835a06c415b859b0b3a3e3c0e481f705d103962ec8217179606bc007800d056e433c7c785a503ee0ba40e340df874e001c72380df19c2177c71380e50f360eb42598e590b1a142a1d3c0df19c2177c71380071c8e00b4072879b0b2638fc2198d4881cb037c67080071c8e177c7138c550f4a039470281db03c2181c70b8df11bbe41647198bc5075e394c40383a7002e472c8b082e8875f3154859845d1af638fc12480f700ca43548a443a7800e391c12581db1be1039606f8ce1000e19f206fc0e51c66001c72385df1c4e037c6ef81df1c0a35248769137074d037e06f85a0874f35ec99e8e3e83ff077c042803d1bbd03961d380df81be377c01e80e51c66018404240e58bbe389c06f8ddf000e391c0ec8e05009a393c6a491550f321e8c04390ed01f2100206fc00703aa391a06dd05f1ca5001e003909d19c1001e0038df117ee036c6e18e1722ae196206dd04f1c66036c6ef85d3000e37c402785df1c4e452c6a48e3f01ca3fbc3728e5281b7001c0e98df0811f018c0478f38800f001c67080df1b52056470b8fb11b85001e2ef8e2701be36a401b8c55227a017c6ef8fab044635240038d7b01160f1c71f843301b607fc7028dc71ca60ebc05482051c9e1f141f084090b2a38ca1d7c4330b961c8438f88030f3a4cd45fe87511c9d07fe13481012091001e6a485df1c4e315489e8ddf0b96017c2fa80df1b5242542658e051ca6001c71f841b1eb2393c21b90c310061e7c3fa83af1cad001e0ff85df1c4e039c00390af1c65037e60280df1bbe455c70b40dfa29638fc0388e1703ba381484a8d7b01be396407e90b8980b301467046e588ba303206fc0df0bbe389c1f8824b1ca6118437290771c9d1b9621890ff1d11177e0668dcd0dca177c2098ce08bbf03342ef8dcda0d6391a2efc1e10bbe377a5fbc1d31bbd177e06685df0ffe385a5e1c043099e3f52403c1e3103e3812372c0cd1c2e1b946ef81e103aa33849a28df08dcb177c3ff45a19aa237c2066ce17019a38146d48c550b4237c43728ce11786377c022880722912f0e2d08df10dca338484181e11c8d201e0348fe88dcb00fc20991428b43420c7238f3f019a38148418e471b5201142d083e10dca33841f68e3326723fa2372c3e1010a44dc0308e3f07d238ca2d0c045019a38148418e4703b6338420990ed010a44dc6bd80611c7e1b9471944019c7e2fdc6bd43a7a0b237c2066c3a71bbe168420984011af6016c0228084811f03340c0808e8b43201c67044018802377c1d3d083074d10062ef8045015609a462a880719c2373402f8bc3227638cc2fd8e5308c608b420083e11e0a3522200d2cd020210042d08ac49b9b420c72381d91be1201e841867d83c6391a32cc1591b510e9e0ef8e468323016c0424005800a36a40c88e5717e2385a0c8c5e50b7e0e4c33b87871c2e06446f88f631b8605647bf8ce0800b461c1618e16800310c430a85e507de16fc1c9845d0cb200047ef8bf3074e1e9400280371bbe19f46d482c91cad196622e86150f32) (ReplayFast.packedGroup 6 0x1ebc479846f07ee0e3c42544f98a3a141c00ec5450a7e007408e84fd09f11b361439188803b13f400e84f990de13f42a2839512721bf47e684f509e2232c09b8dba803b13e42a38393073212ec3e8873d0a8a00745e689590d9a45fc45346cd8392151200ec4f90a8e007427e843907260e64427811d09761f4439e8bcd0fc6217227cc01d0a8a13f41c9839909f2211c4278543023a12ec3e8873d179a256442e883b0dfe260a29fd32709ea24e227cc4fd0a8a159c27c88bb120e150c1c98399023a12ec3e8873d179a072448c443b8a9a42f200ec4fd0e921b3400e843b120e0fdc3d687cd0dc910ee00e86cd07ee1eb43d88393072e027c2a3843a803b1b343a484fd0a3a23bc47a801d100223f200ec53f0a8a0e4c1cc839723ea459c313867500391b3628e87490e961b34477474b8e9211f423b89028e9313f449b88010dca255c3e8873d0a8a1bfc4c1895911451b3623988f28a8b10e447344f988721d2a25cc393072a1d2221cc4b90872245226fc83522e213e225cc7ab0a3a0e4c1ca87b712ae151427e89450d9a21f483388350262018c25c88d50282137c42c80bb22f6009c1dd8e1a89bf15a406a84df12511ede90686f9130612444518859013a352a3d5c51d11f11c7691b846488db1c4c23644df8e3a216426f89448e3b11dc42c45858d2e3d0226fc56106de0e641ca839707ee1eac3dc87d308ce3e6c26f44398872483423787b6887310e44a2858512ae1b3443e8fd120da17dc38e47b78a8e0e4c1cb87e511aa0bd445180a708761edc39e92dc8fcb14742a384390b0a25143558351027a19742838fd7118d1c76366887d047a113446388a30e3a235409e84b88e3b058c877825903e222e4991835319fa21622c2c56908721be44a28957067e1b3411e887d089a231c0b1836f20ce056c45181311aba045425c88d521de0a6c12c81410f7a22e40d283531c060b4225cc399072a1aac45a858509c50fde1c9839500ee0fda21cc4fd0e3a24da00ec439003a12e23edc33f219a2ffa3a4cc41188a410c625465986da10222c2c7db0f2515162a289568a3b196428e846f0e9212342c289148fab04f448447cb8d0e048238ec3930732150c08e8e252521196632c920d12ad1966281851d0a8b1c7449b451d8faa14743fa87cb0a8a21742818801109d15163f284930a8a1524362851d0faa140c993813107320e5448e89390a021a9449884e30ac219623f2c4931002151640187d48a3b15143f288830a06140443788710a3a158443547e583921f563e5884109261f5490688ea8fab140c40088de8f971f94473880312721a942a290bd0a06153428087cb0262419c4378869100e4cdc3e847cb87320e543e58807120e24c427187d5107f1cd463a47cb87320e543e587d10fa61cf42718c751215201e2a4839307321a0425c480392721a940e4854507260e641ca8883264e42f428181310a6a24f4280894909c604743ea87cd097520062a483930732330c34090048cb319643ea47f98fa61f2a3fac5011a611f9647386fd07260e5420583ff1dc91f8e0e488408b0b0e4c1cb8bbd0a8e16123ebc283127d1f26134837a8d9b158c97f87430fae1b323cfc341245d1d461cc83970ac61e0c3ea86cc8e971bf4473474989262162390c6811ef11c761c983990d0215048028a448a3b150428e45458a06140438e87cd0e4215142b186cd0fba1d24204834f157d151628085030e3a1f3439085630d9a1f743a492ff0e9614d43cf893d11be15143a889068f3f14d41cc839719e614fc47589190ea3123485e474b8ac61b343ee87490cb20c9c55f472192621b962a186e48e3b140c28087410faa1c8428686cd1262150438e47218a06140439085650ac62482390c7d50e821b34498851d0e3b25247e588cd0ddf0da420446e587260e6408e84ba8a3b0e4c1cc83970d8a1a048c0851c8d9b0e641ca813909bd1a9e0b1856b264e14cc28190148d131a2405880ad14491a2656280af13b519f633a86cc8ccf0d5c0dc8273046919765ff92831e3119661cb83990f0518ce8d68689106214543e088c883ff153c37041cd839a07fa30ac56b0c0f051c0c445f5921e2f322f2c7011c81004e1b185550025177e62e836923260e422e5c36d05063d4a2dfc11b023a2bba2dcc5d50c36071a009c01310a916d600988668b63004c43045ab802622422d1c0131159005600980148b43004c71e459580263932230c01317bd04be009812e8813004c41f44038026225a200c01311090f1e00992ec875f004c43241478026051a1d6c01310990e9e00988428663004c3fc42678026099a0a4c01302910bee00986a685eb004c3e4425780261972119c0130fc50856009874a8393004c38e41c7802616e2013c013004d06760c281b0831f199c0c7401380263b0a0ccc54b0a0d065e0798834820f33b4072c0e51d46074c68f40e583c2075467a4013802603940e4823281cb071c009c013020e0a1c2d185b1033a19244508285116e249c2d58663032e03e40798199042a039412b84611e06081473f40e5802603e408382870b4616c40ce8649070608cc072853100de115c48942579b3208146c342338466041a10ac01301e6041c10a8d2f17a608ce1c18f48842b16c42d58013020e0a1433188b7050e22842d1819d0c9203e40798199124e02d4230887b17da)) (q (ReplayFast.packedGroup 6 0x99c43b40f181e21ca43d64673813e0274537443b8abe1c5c78f42678ba6183a06dc0db175503b60438e6a81b7036c07689bf1506039e073878d0e6a306a073c27b06f5036e23480ed08761c9c4df827d137e036c07387a910e2197c0f6834106f21e347888f170cea21a487782670a5e0cc433983ac8f5315a459b840304cf190c1b880cd10d1039e07383410f520dda06dc9bf04fa036c1a88b3903da058c13340db81b60d041bc8f270f19036e0b181ed01b6099e877886881b715241b8831701b6252c3138c2302c60db42a681ed18ba325c43488391936445449785ff034a099a393c0ed0e4e26fc1a08b9b254a28ba438c355145d1ea63c58f0b0f0d039e1aa80e68f0f2e6c6368a2e8e4f10ec07689bf04fa058c0f6854925521c9c1a8837b0f1a1cd45de8afb21de2c92393d241171910ee567872701da11a44df827518661e343c887350e522e6c05887870a921cec21d850314c91e1e03b92648e4f03b456789bf0e4e09d45cd82ad145d1c9e56789bf0a9209d41a9894b0c4e0dc4148821d03de3082385c2910439007662c901e800b00740024599803a16620ddc01d0375002e00e800a8e1300743854703803a1c0a2f3c01d0f0d137600e870881db03b45b2443b98362f3453e40ed88d2179c26e80ed091a10ea076c6fd0e4e26fc5bc8a2f00ee2e6c057847723722a0c0768c1a8e4f15342b586fd0b1e12344df8b7900ee4952353c35f03da1ea46b240ed813a03b226ec5e708d21a9c37e89bf145e213c26e46a78a9a058c2b5836117d64c9c644809119061bf42c7848d0a0e153428889390d6a14cc26284c320f2130463c41cd839a23022f3c9bf08d2179c3938a2f0a22194c3538b8c8e4f058c5f59327018e2e341af844d10d221bc54146a7869a2e6c2b280af1921179e4df8acf08d2144437e89390bce0d8c51780ad019e26c460586212456406c43445e7927214442b5836117d6179c64489b1092e02442d685870d4d179e5f5932700c60d842b58163127214442fb86fd137e163c2a585e71a96396c04e8a7c8bcf409c1c582f31f222fec2f38f9d190a0b42076c72701d9219e7838a3a909f02b40578ac08e1f1634714446988d21c3c3f189be8dcf0d4454f4469975626fc37381630ae20dbc833815b08d2213c433886fa22a09640aa486b86623172387cba9175611a4435828117361574387486b937e213e5cd855d109d11a62348baa90d308f458748679736037c42cc7e9109b1cd44264469937e2e6c06f87e90e6a3c445e6830318ea3c5c52481150cea189c2348ac710c22ae2234c01d137e037c3f48f111e2e29242e086270e6a31d45e6885903f211a432a86571282339c84c4469937e02c406f87e70f7211e42ae846908422e8c94b8b8c90cb1cd478883031e2e292408a86750c4e218663c885d8762142242cc9bf1736020c5414857993622aa42ac47f171921369118b0e8dcf26fc42686e716c628b401a8b0d06aa4c243c58f0b18da2e62373c9bf175614ec51786e7265a2e6a373c84d16c905c62ae8a2081cf0d444fb40d982e21b9c06c80e724c121365d4884d145e26fc2af88550502215c387c53b1e4e1c3a42bc55f0a7a4c645ed8b3b23122c4242ac55f109f4864541484d937e2eac5178acf0a764c02425cbff15b5211e056835b00ea09cc57548438a7641447c548418f2e2a4a112c7410e861db43bd8224856314643c08cb1056112e631386d309711eee18c83068f57357c7b088c88e2701a40aa46e58bee26c480f829b2455151614d830d258113e60d382cc89bb033c6be44b985a2067c92743998bee42d21cbc5fd1081007600e84dd0a7a24a42ae8544803b007447343958e661f9c4138a3b24d215ea066c1a71829007600e895709ba14f41cc83970d8a44842ae8928803b137429e8399072e0074421853f0ab2448200ec0cd0df6137429e801d07320e541cb91210e26212c65540cd89ba1574066857d0fd21f34372891c819b156400980cd097213e443444b98ab2004c26e855d0ab61bec48187510f750e4e35b8916819b211c42684dd0a7a1eac190855f0af21fa439a816f022a0e4c1ca84b91882311426684f118a61af4066484d89ba14f400e8393072a1eac6208c4510970fe4285484789ba14f43d5801d07260e5462092f91889210e2a983930df647ec2668ca28db3154c10a86d890833df41ef883b80ce3722403c7490315200e2a986dc90030da435886f6895b12b433947af98ba129c2b887af1b911f9608d8f2c8fc71c0410547d98ade05240c647d18dc604ba00ac36f00291eee23889208f6f15b4253836f029231740c687af89f613fc8b847ad8fda15f23a8c75120cd1eae1cc83970abe44823c2c56d00251d4627a906c8e9720d43a4c0bf0176009a2a2c399072e15e42a287e706421e12389c39307320e5c65191208b6b19d47a0454587320e5c4298327224114fe2a985b48a3b15c400944f9803a21d4238886a89bb00744a844398262419a1fbc1b905bd007621c88e709f2152c00e8399072a0e5c2b48511039224e437e86530d4a163c23783f70a3a159426e846512921eec2a492d68a3b1bf42a585690b1e0fdc0e4801d125a1b1449085490ea10fde00e894508de24e435285110ca60fdc26ec399072a0e5c2b084650e2613721fbc9390d4a21ac28e8399072a4c9c09884e30fb2) (q (ReplayFast.packedGroup 6 0x21f42b984990e0215b411184d7175e38e428583e11172015e1ec8e3b09ea13c46de8e2b00ae17a41e987a71012196a45cc36d03da311c64d83ad034e07b410f4891829a0514448431f81b214f418f88f9130624a427f8751117123e606c853d0ae60484380831f0c8a2ebc38589090af21fcc3ca8f410d2a0ac4347856d0aaa142c48c867b06d223e43d984251f6d23e614d830b026223e449049198a7a24242bc87e71e162462385c1630e1524a62b98dfd25110c7e06c88c10ae6048406c853d0e0215b449484a7175e154c27f863b093a4c6c623857d0a661fcc3ca842903de0244877883500460c7a494c12101b215cc2b6849910fa311c2be87e71e161c2c97b891905361adc33d8369234e407c47585ef1bd6076471b4919921214f448c831f1f9624a2385c56d0e020dbc41a906702b6322494c8b5709d61ef404885330dae1c2a494c37f12d5023e2b6921f011e20d248cc35106a625fa481d04d1fa9239606c88c18ae6126443e8e408f6f0ef42ed893a85631b8c15840d981b204843db858509fe24a23dbc0d902421edc4608697175e18ec320856d08c20f6425683ac8f6f15cc3db80cf1156126447247b78ade058c06c84a7024220d44818baf0aa618ec3208b570a66118404887b6920715cc380906d1fa21acc148890281b3251448c853d01b204844a48d9d0afa1fa478888691281252648c853d01b225243f48735177a15fc08e8a14929314f406c8a1b08fe15f24a2c53d01b2246413e833f128a20a443d89d4928b246429e80d90f261f046ce857c928328ac5228a349233246429e837d128204840f68163106a23ec06380c50042086413492f492830cfc29e891906fa1fcc3ca8829243e498c551408f86de058c833815b1282023a48cd21f067e24649318b2e92331e3439a891892830afc8154919867e17245ca48699e821a54347893e8803155420042b1966e1182090c1210562269a2f2c55d084611c423342b19232048415885e510d21fa439a8f5d137521a62ae88c9137517960908996856326d44c98f5d0e6a1e3443493088243179427f89410562048429e894482432d4c29b8f5d0e6a1fa42bc86870a2a04824a0cae905631794158894109fe11e44a487350f1a4c241918a5d172925267ae8b94905309d441449418562243e23c8b0285631794158894109fe14f406c890f128b4de41be490f921e287a4a0c53d01b20cfc4f3837d0fd21cd427f85c913d124fe1d685a285630ac448cc4ff0bc90ac629e82b106fa1fa439a92230a7a0ac41be87e90e6a1fcc3ca833f0046487c2e48ad88563179427f8919127e487c1588b2b121f243c7ae42b1867e14f41a88839052e008c67e878b0f1a1e4c5c087710f8219147a0857b0cea0ac248cc5730e02246249fc5e509fe0cfc57f857d0fd21cd42e448e786a2398a2f2c5e50a7a239c4d0898d134611d42ae937a91cf17946fe88e7127b14f42af835512630cfc42948e78c9e17944af857d0fe61e54011921f1315179647385e508f212045a189311415179649e855f0a7a15ec3f4873517fe24f42af8573123a24fc2f2853d0af61fa439a8ae318120c6c4ba8ae10c8a3d042668e7a927f24c449ec8e7126f193c4f649318a7a0362497c3e51c6924b60568aa891cf15cc24d892711cd23be27888ee91cf487c4734929924e17962b9849b0bc9249e23c8dd516e524864ae837a923b15cc2854919a43e2f8248ac12b120e36aa489c03f1b09085610a86e09217242c1f29364921738b41f98cd6920f047408d8994917324242bc87e70fd21fcc7858f110f2a22e4483879f13723f244c449098abe15744b4490793023f244d14903936241e447ec1f1043923ee0f6907c91f3083c1aa835b130123d66818e9103ae3ab218fc99d133625fc4b080b5063d19ae357866b054a469c230466b8b36167c2ce82a50cd523ce2af925291df31748b88dc891d71bdc19c85fb200d239e1898e0c91cb1a246ba48df812210a246ac9b10de923360a68145004d232e7e68be0918315cc45588c0918f132c45b48c18e0231f245cc96b12c629144b746339372264c31989b48fef0ccc3fb48b785360c2a31ec6430c7a071a448c891004d22c629d8537137922b615f8338897b1a0425e48ab88f211fc5c248a78832102c02348a39a36171c6878ee091430c5c1694633823e18ca44bd225166d22463de8094910b007c257919a831715bc1b5818b0312050c1d3488388f211fc5a342d983720b62440d1cb241216ba43ecd8d13651e1e2ae84711f791c5e3d680ef237221f42b987ad137e036c4c1878709321c5a43ec0db0f5a15cc92685530a0921562d491bb05a5213e2cf91e48f5b03bc37d80da8e2f26fc38b80cf1b2d1e1e42a8ba881df213c06d89bf01de2d9443e8a2f06aa1e1c785878b067e22043d6837891031be44c1487d81de036c42786f90d0921ee65a929081df213c06d89bf16ca2e345cd8473013e2ef439c872901de1964567486986462972339c6731a95081e3ae833b06a607ac10392aa909f26fc4278ba9137e3ffc43448758c8218ec0e3469d8d3a36e2438c687023e4aca434d2f716c91eb63d68a82909f09f45b24839852e29723d6c27b16c9148631385208f5315745cd4727876a1152373c3530dcd0b6e0dd82da82e3157c0b845e789ba179a38bc84f13ae02c45104267a64a) (ReplayFast.packedGroup 6 0x184e09985bd8aba14e411b410b894e058c2a98f51249a1fbc1b7856f175e1a5c313861b0c82103c27f91cf08c207bc24a83a318ba12b419c84d522320ae40858612846f0d4c498413396b204cc5a740b3837608d411b80b30cae179a099c13316a216f2183c56f0cf60aa432983068b7b15742b987011fa24df432987fa82672d3c0998aae85b71a5436d413396b20dbc29c856f02c615749be87e90e6a2f6c5fc8ae914be04cc0a586b70ede0a6c45b81f111d504ce29c855d26fa1fa439a8bf914be2f6c57487eb0e221cc43f38777163a0d5c45886530caa317435286b30d5e1afc36188750b7a2ebc5b0811d2426172433c815d014a026c18e813305b522c62ae853926fa1fee3f387b922a6112a319c1490311110619e8c0e860f02ac22541b3955e09bc52f418b980209ec52040e398d6183202bc0e319a5007602b81b32372062c02b81b3050240841af801d060e4c1c220430783da15cc24c887d188e327a0c5c6330316015c0d982810ae615b498384ff060d1a9e0a586b70f5d18ce02b86a70365062e02b86fb003a062c02b81b30c660a04810830d1162207a220c35f0502408418681ed18c21104321883d0b5d062e02b81b3050218cc0f68bb1031518ce00e80570df622c4319855d0af21fa478887fa91cb3c444724869a40621a2460c92f01110766706838503b106ce48381b3003a015c2b683630dea099430f8c57147e2302483c1b3003a015c4848906922b0d749bb49098ada3f340364907923a315c48a890706c6409c642838a920f3784491841d0335222e67782c50db5207e4cf931912d90b8e40f8dd6836706cc478801d00ae15cc2b686fb110219ec35b85fb218a488448b84ff0ca20b8a0d9c88b036613fc483488b80ae1bec00e88b1125a435c80489090af21f9c785888a83b338dc6f581d91bf524b60d989070ada015c1b1801d070602244888637082221f484484548367007402b83630ada0e1449682670366104c20e81bd1c1a085c22a887c925b18440438876920f1844043808891cb46f497d486985523d34472473f8ada220433d86b70bf643140e5873f0cc6245c0068868911726dc4c38fc912d91fee4cb879713850b8e483812b05c51cfe39f866285c7403c6d3401d80ae0b8c8dc801c8cd7078c0eb8ea48c331fec445401d80ae0b8c00e91f8889715748d9401d8896015c06783610ade058c94c82e304ca3f3437986b30c3219ac1b08163003a0e2a40fce9f103d0e26630838891731af477e481f9d0e075475f473f83e241fa385c573244204c439f444b80ae0b8c804870a84cb26c4132440f8dae18ec8cd42e380ae0b8c140840f00ae0b8c140881f0ada19ec1af81ed0895207e02b82e30502103c140835f1aca07b464f86a7862a3592225cfa707a60eb2220c35f0dc61acc792441b850211042258cb2860f359414081ed05da1a9c51182e9244245c442842e3860e015c40f835d070e24b445c856d0cf61adc1c188f105c60bbc2fd84fb0836198a497c2e71fe5207e02b892d060e22e4297c8810705106e29791a68707106420b8088860f24b445c805703670e0c1c2892f0ada1adc33d8307103e371c2fd800d029a198c8a6859d082e06ca183c6b70ada099c183814d083524be1c28881125d24ce35b88a8836706cc351441b88360b9c0de492f8832105c43b492d80ae24b4067856f06c2435c90f8ca724060e14133492d80ae24b4497900908f224ca49dc51f20b524ce3448caf158924be02b9009070a1a246b7492d995a24a61c28e0c916741e445949218c8a3d041648220923315b433d491199b237ec0eb8dea917315cc24d80871172329a47ec361243e23e618a838691cb0aa493387d881bb363c75680dd1a0522e602b8573070a126c4938e0c916723f433148838832142a434c59d0365202600f801125321f623dbce8d1d820754733470b8d1235f2323cedf1a16076c74c46139bae3b4c0ea8e90897f292451a449d8b36446a240c35f03da45ac1e993470c8d102e8c8822087ff01d4160885f1e5e33921e9c21d0bb20862090cfa70c79036629d85391579033621180b5122102064978e4880af03644d380cd00ae04840408c570ada202490740cd81b2269c02b80d90ea2033c18f8d7c8103015c2b980d9110631f202bc0d9134e015c04080d9024215cc3808869175e220c32d84ff093a311a02bc0d9134e15b4040822301b2048426b85730e0221a4441849907a60f84623865b1c72033441e805687a715cc06c83d309361c042b6808102421edc6238e1d0cb60ffc41e83d90c2613c471b8e2b07ca2d121ffc1a70d2a22ca047c8c90f7e2f32040c0d9134e15cc2b6870101b2048404784a70d2e2ebc2a98f410c76220c27f849d188e14cc214800f002e0244040408f8ae61c0406c812109ae12fc21586451e821a5404780cf063e0ac4000850b07fe12046ba43ff87c210641ff840b082e33146b98d711aee01442f5802d126512fe06c8573110615f43f387e91e161cd438584bf1e3e2aac9cd8aa6897f28049cd89fc890311e45ac431f863e24b44ff43d389022d1218fc0af0162274206cc0d9063e12fc18f80d90242315c1e98809907a07b40d38643043d0f4e47280d9863e04842b9870110d215cc090831f0e02036424c887d188e0f4c32dc56d0c76190441e846107b10f4e06c8121063e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x179e11e844d0a723e2c98c87e9149a023452a458b861a359229bc0d90b160a1429b87e70fd23c2c39a8f11240e1b1c51d8a4922fa19942af8fcb23121ef22c5c2850a6e3c9c3f445378a7215e47c58940876f0d8c2b686fb23fa23a453186f3219243c418a8fe10db50e261ab81b9183d06d651589ed107227ea0a7c56d06c61bcc35986af0b6214947dc8287121221d40f88388826706e44fd40d982662aec09980d9003a2e144d9808314e503660998abb026603640a785350a7616c45c9414f81b204cc0a781b5076e15bc1b0837117263dbc18343b7826603644b58a1c836b2e1450d83b7036a396c27f8b8a876f15742bc87eb0e6215cc80483610ade0624098815f11de01c472d8b8b076e03dc49443b789fe476a0a7c35b02ea053c2f38b870ada478429f83b6829f0d6c2f38f8b2632083c3f48b2302623c4435b814e88772ffc54843b794262e0459185372631053e48b920715ed04ce4b7814f026611c42268ba0829f04cc23f8471029e00744bb414f826611c4562813312de0364238846f0a72053c53c8ba1050e15b41b183b7144a40240c480bb04de05221dbd2e31f164c6409887e9165e3c4435b920713d10c1e96286f284df01f4082413392de09bc1db830701422b5c29c8132860f0edc137830712de162c4c443b784de0c1c00e8a4084df03644b7830710d220fc050826f0a7210ec39580ab016240241db483f90d20074545857d107e1fa2434c8691386162e2c591e690d300744bd47f19386479c4bd470b813e352a1dbc7f1144d0e0e3f3865310d10c1e38580d912de0c1c1c189db06c215bc0c490090176058c2b9891087070edc1c14557946a479c4e643b792de0364143864d060e1c2c2b989d702c60d842b790090176062407b8149039a0edc2ab48698f72112a1c1c8690e160e0c06c491189fe155e2ab84f509de3ddc2d7438386c60e34440838312220762434c3070e1625bc29c80d9243e24642be87e70fd246243dc8f1110d2194c22580ab13ee2882297d22315290c1e18385390abe15ec3f48f1112de03642978287131626548f39319146d262e06c830712321adc50589d08a5f0c1c29788f29223107448848f38a72262a297c3071232194c29c855f0af61f9c3dc870b158a112c05580fb08320402183c96f01b20c1c143855f0a7215ec3f38f0b1f92285453c43078a720d6c479870b01b2287c2978dfb045a0c1a297c52f143f14e41ad88f3143e2464510c0ab1bf6040c11490111bd5287e29c835b11e602ac4fb4a158fd23c448f38ba093ef106407d49e9922e2c0a4f0d22313cd26f65d091e714f1265698c8aa4860f02ac1838dfa90d3279c3cb8a268e171c2c4de473f932a10a2385c0d90ae60d8c48e86110e161a9c43489e08e170364385838513ee3832385c9e90c2203644fb870b11020762385c6e30c22282c4e881d90ada14e439f88f10e16275a505c363061a24cc8a689ff8bf643124fbc573092927a62b980d91232220430889e1892a0762183c229060d275e2be89d58fd21cd44d049d399a2367c0ac8db693a3193c54a49bd8ae6125472047bd97f229520d4c875043a08840f887bd0352071a385c35b0e15268e5fc897a93432fe44e6499d8c9e2c0a477c36111dd26563118338932715740d9498ba6322a8a4bfc6fb14c525be06c896b8ada1bec1b186f30d5e16c42928fb90bee14fc13290790b3a188436d86a106720aec8fe49278df621d485386da91df39041c680f7201106762ec819c836714e49be418b836603540c5444b88e2112a455c9271bf91f9627988ee868b0d143f2487d915621f24b4c35d203518561b386148e2f007438b49619aca07b41af8281260e327a4afc33f1e5525761aa8a3892af0d4c1aa89d292ab0d4c1aa89da84630d4461840d981b208c40da495186aa18b629d862c929f28944a5d319165d252619e8852925f14f430d462d8682214a30dc55d126108c631682310c362ad41a9837f09fe2e0230dc2310aba186a458c53d126118b606c823108e22b141a9837f09fe2e52314c11b2625179e05a8c64846303645a7847116b10296118876c813728ec52480a5013618a431685e681b322c406c83550cf1036606c8a1b01b224bc4ed494586a61fee3fd8a34925f22c406c892f12831574512492f8a7215ec3f987951fed24b60f781f10851248e7e58b16916322c455749098dc63d3c23048b181b222c45a389fd1dde3f22458c0d90a72145c458857a920f2ffc4f048b18fce3c2c503867b9f922d6228bc55d0abe27fa183c1031c7635a46f541338fbe479c31885172329042e5fc8bff14850366183810b026619ec55e80d9156a15742bd87e90fe63c443ca88b515321a9c55b467b860e042c09983530ff62e4a183c133060e19ea3fdc341261d16f69868ffa860f14e42ae937d0fce1ee418387f30f2a16f40118aa28f7f23243df92908217042c099867b958a0d4c33cc57d0fe60cfc615410b82161574099861b957608de29e82368c2741b435786b31fa20dbc0b1924d10ea1b6c13285530c4245748d382bf043d042e29c855d26fa1f9c3dc83070fe61e543f487350266042c3098bf9004628da085c5390aba4df43f387b9060e1fcc3ca87e90e6a04cc309810b067e2ffc9318a8c821714e42ae937d0fce1ee418387f30f2a1fa43d887350ae6042c01192911539) (ReplayFast.packedGroup 6 0xd8c47c48f3a4462c52395c53901e223ca1cac9bf12fe21343f4872b0aba2c0411e8b9c86bf157c1ca432186420d7c2c589a710b30964141930690170094888435f90b20c8414d8539004a2d942ad85790fce1fa439a87cd06be26040b680f1134a258c3b788e720ce07bc4b8814713520494925435f8a72156c2bc87e90f9a1cd43f3880b06be1dbc47381ef126605b45b0493385361a5c49982d086bf202c29c855b0af21fac39887e90f9a1cd43f3836902da262434b829b12ee0d7c1684977975e085c4bb4989940203c45554977975e25be983818490170a6c1b4857312de058c8d3880b0e0232024b8cf110e6a322a4b7c539155e25ae0788a06926704940918147120f1d246e448e78ede07bc1b4829b02c6469c0d381a50662051c62e88c71b912166190830d10b21b348fe830d0a72156c2bc87e905362f3c4e148598642009436689be86430c8429c802510b2193c2ad85790fd21cd449985390ab615e43f487350fce3c2c47380ab018605e448348e783f2239a4a4c735029e2d5242cc321004a21644a493911245252614092050a72156c2bc87e71e160a044a4848182f202ac240494f854223ea4a4c83f126d21664df840b0ab209fc0b8440b90b21caa1afc11523fe281a190c02506be102c190892292672ffc4c649298a7e1412491c5390ab615e43f487352446265a48bd22315d10c861af85390ab615e43f58731122e248c574416d894217240b6811d0641248e29c855b17b1245e2b88369050e419c1c3813105de0bcc0af8c5d00e222cc31b8088881726fc205864f95ca1684327440b8ae2058c1b48c03050e1bec41a9067070e02ec17282ef05e6051c8d38c5d0cc6166c31b840b007a02221afc9170a72156c2bc87e90e6a248c1af8936924f2ffc4f649238a72156c2bc80f10fd21cd42974917922e05c439549178fce1fa47858735122e488c4f549178a72245c2388910922f157c29c887d1f9224465ff8b009213156c1a98852859f0ccc16741b383662e6a2c8cfd70a0912ee09e8c12864312ec190859090a3070c4284673937e1eb438b867289c304f435584e0896b280c25a8b1891cf1f5c52f48d391a621ba1cacb391f963c2c1ca8baa90fb4e3c54947a197561134541478796b6479c52c45a188e22d521afc47113c103c61ad8c3681b301d413c80f0804b00941af88e701b106ae118837681b30364012800710fa06ac50d80250abe168429e87a08b431f9c7858fcb165106ae2b98787143614f43d087e90fe61cd43ca8ff514ae0d244ac8bff02de2d2457081150d2e2ebc14d82d10b4206ac8fb487d800e00942b9853d0e023f3443e87a1143521f600380250fe61e5443e87f30f2a1f9c7858007004a157c7fa892290fb27f401189f2800f03640038025073a0d7e00e8b850aba21f2003c0251436001c1af487d93664864539435f804a21f41af400781b20a140128a1b0a7a4c6459480251436157c06c8bdb000e2bf21afc55f0a7a15ec3f387e91e163f2c594835f23c20c3414d88ef979e2e4a1afc64f15f90b765ff89e4804b0094477887c804b15cc06c802511de007416e84990ade0dac41a8d410312487c05580a70afa1f9c3f984f50f721e541ec835f12111fc6392824f24090b762b980d9004a23bc24c921f003a15bc49380ab05ba35040538383813e25dc4b8857d07061c9216ec7f1122e0dac53c855d03661f9c3f487ed0f721ddc39a872908962444329897d07b2027c4ba8f210d4a0c6c18e935105b9249e41a8024922f15f43f4873517f1244663a897a8fe329543f8855d0fbe2d02484c02314a123be01288e78ade09fc06c47f1889a2cc20a7c7e9132501a64e68631146900960a7802500d2007423f89d6829f0094034896c804b01a400e87f111de14e42af847f0af61fcc3ca87e70f72053c48c865311ce29e40128b5891df1fc4034801d0a72157c23f857b0fce1ee40a7891923c2194c4738a790fbe2e82473c0af08951fc6034887d0a7201a400e87f10abe25ec47389a68fe3157c29c857b003a1fa4788814f23c21fc2474c3652035239e1aa89489197029c4ad483f88e2289241cc0bd0182009a3deca07004627ea034c7bd00d227544a0872a80d31ef4034855f0e561fcc3ca87e90e6a2fe47fa8a5e8f7b01a42b9853901b21ef441f88390e02196c465872b0aba145c4f388e713e9232e3f487f30e6a1e54483833f17fe498c4ef4869862e386241fc5730a72157c41c87010cb620fc2bc465b85064c1c141865b1e8d20fe2af87e71e163f2c3f98795163a325456f48398ada0a0c0f68c571196483c1e9883c8f7b036403485730f0f0d9414181ed1f9a246438086610fae030498388fb1f4e0a840d44537863238620dacbff17f2293a0a7c7e70fd23c2c39a8fcb0f7901a629b80691072053c51a853913421cd42b6853f0fd228ac3c3894e829f20e451a856d0df614fc0a781b49073478451a435f8ca6112a034c55f0a6e0364142853906be01a498c85790fd21cd43de4069a3c2157c29c883f0af21fa439a8bf9149e001e48c8393126601a4129802b000d0d7e2af80d90a7220e42bc87eb0e220d7c2b686fb11d21bcc33086a50d5e249a41cc0d9107214e498c8b409073162c8f08838907f157c5ed48398abe14e42bc87e90e6a2ffc58a472b8a7215e21cac34d0a720e5236dc44d139a)) (q (ReplayFast.packedGroup 6 0x272a0a7c5530c4e1b4c0da91ce8217009405081b30216053c29c855b0af21fcc3ca87e90f9a1cd43f382ff0706058c19f8bbd02da24d493181150836136412c899e88372b2c5518697079b0a6c47382d0870714e42ad85790fd21cd429787f30f2a1fa439a833f177a2ffc9318997079a2b7a17fc10b0a72156c2bc87e71e164bfc3f987950fd21cd41b8883f13b624dc5de87bd10b225b20a7c3530705042e085853905fe126420d814e89b30dbc0b181ed222a0a0c06182591b921c4c12e441b82c60dc40778acf08360964118449986a6106e30d8b9a85ff0dc4077867906a60d441aa82ff0afa1fa439a89111096157443e83cd81861f5a17fc17117b627aa0d9c025014206cc29c855b0af21f9c78592ff0fe61e541b885730e020bfc20d816306de3f4483685f7093207b442b83cc893302841b885730e0200940d985390ab615e43f487f30f2a1f9c78592ff05fe106c8368fd10bee058c39a916f13621aec0f890ef11e5106e1b885730e0220fc49b8c57128a008c4ee825913f50bfe1b885730e0206cc29c855b0af21f9c78592ff0fe61e543f48735116a12640b1836f1fa241b432985f705fe13640f688570a72156c2bc87e91e224ab47d787350fce1ee49aa857f25ba2ffc4ce8117085e231420d846489b326c42978aa303e21dba24cc3710ae61c0429c883f0ff6249c4fd8c5704b2255223fc3532611106e33b809a870714e42ad893085ff14e41a089088367036c1b88573029e0dbc380906d0d4a06cc0f682830186372412e8131036e0bfc59c833f244d06ce0a7810b0a7206cc13492f6836706cc2ae8b9d15820d042de41b38af61fa44988f1106a61b9c568884111ce22ba0a7c93d145d038e49e8a308143009426c80e301aa03bc20d814f08fe15cc41a80ab036612646a080a1070513660a78571004a15cc494841b01c614e40a7857109b211fc2ad85770fd21cd490a8c75151516864d886630bf622a22abc57106de42da26cc0d5004a15cc49480da89473224240c1ef21de320a20dc14f01c614e406a871708fe156c2bb87eb0e621fb439487e90e6a15c41b7809f1e424d44609440b861a447a1e6c7e90e6a23ca1e5c8e7061a441a0a7c0e301aa053c1e58a070a7211fc2ad85770fce3c2c9368b58829f053c37d870a87970094339414f829e14e406a802501b611fc2ad85770fd23c442ab853908fe156c2bb87e91e221f9c785926d1379053e0a780d508fe15cc24c8c47079635d420d868887972584067414f81aa14e438b847f0ab615dc3f48735126e30dc18d8974821711c45cd40e381c60094085814f0a72156c2bc87e90e6a2fe452f41b5874613520d9c5390ab615e43f4873517f214e42ad85790fd23c4439a87e70fa61ee44468a610d8a29241818a3b26aa10bc08b91210f0e128c0d9809b0e3a139204dc3cd0796026a0d9c13109b2372405585e4829f296c4a48bf88217042c0718025029e0e540d9855b004a06d429c85790fd21cd44d141b58ae2058c1b19391106a419c0ad80bb036a35ac4368c6f06bf43c424041b5906a02ec3269067272215c40b1829b061a1dbc8c4814718de43c407b923f0bbe167431181cd09a63da20d9c025072a1e820a7c10b01c600940a781b30ae616820d9c1b30db628d20d9c5390ab615e43f4873517f2179c545414f8216038c0a786fb1fae202a0a7c02502e206cc3f48735029e2fe42f38a84829f2fe44e5410b81c614e4012835f021614e40128395029e156c2bc87e90e6a3c440da43958ae20dbc0ad9067106a058c39291fd21e2247a0a7c84d029e0c82085cb650ab615e43f4873502150d7e071802506be14e42ad85790fd21cd45fc8bff149906d60da8bff0cca29221afc17108150c8653b844d17390b661ab82d881c70c841ca835f0a720094071899b2632258c0b1836f0ae2419c0ad8c8310de3222225c2110b51038e225857106de14e401280e305061fbc18b8b650ab615e43f58b1d0e6204f40af807104cd038e225836f02c6009407181ed0186234c6e440e3804a112c2b8836f0fde2d9429c855b0af21fac3988317163a04f40af815d00e2045407144b59f223172225c02502a612d418b864f027a112a327c9f1027236e2225c3171b710d7e1b1835f103e058c22581ed0502327c6b244958dca41b2225c02506be207c29c89bf0ab615e43f587110e621f9c3bb899f027a112c83686a5082f0b7c20b815e88971fbc2b8836308960e14833831104cd112e3f7844a890348ac62e40e3984e18dc071444b8ae20d8c225815b1181112e31b9089257e183220bc1db0d850d7e1b18539004a0a1c1af855b0af21fac398841702c615c49c887ef20ce0e1c0ad813117f6057c8d38071011215c431b908126d9105e1af8287004a054c22592050a72156c2bc87eb0e6215cc240813d2632105a240c5390ab615e43f38f0b090227ea225c35f0a72156c2bc872b13f604f401281530fd61cc41438573082f20fc0af8dbd1b6e078c24a84171b7d0d7e143802508964e44902835e88970a1c012864f089623e64c98b9a8897419c09887ef0fce1fac3dc873102be01c45cd88350156112c3298c5d21020222327c0250ae60d7c2d0c6fb0b210d7e1af8a2e872b00941ca864e896b14e42d084b48c9f14e4327855b0af21fa439a8916903f14e440f4395804a0c841ca8923050e) (ReplayFast.packedGroup 6 0x2ab212ecd6b0d3d06a6051897f0b9e09745a6854715ce06a458d829701460a0c0f6860c84bb173c0d483231626173c1b680a3050607b42ef80c31b92097409881b711c5177e14b83510b9e0db4051828303da4c242f38be30f150c8e051828303da2b7459385470bbe0c8c306ca71033e08620d4c1a9014511ee96a847a8be324b429945e78bbe28622e7cb6717222b4c58983530bbd1666514835306fd144e1bf8b8883f704ac0fd8b071b4112d633184b4898b0ec422a43b797ca11520fdc12b023636820aec11b02ba07ec0b842f7816a2e7a051ca8701462d9c1a486fb076e3f5c5d282f714664cbc09b8139167a47845d443b781462d9c90280a316ce0a1456982690df62e7c5898363150e0bdc08d8a330e8e0d6c3299033211e2ea21cac30d05364b9c306906f0be222a218ec041007639aa17bc16327220e5441a921f076d08d637192f3075907ee17b872c826b0c7438c40a381462a1c19e8135167a08d40fd4305867a498c3c7873125350a8e1a8833d06e618cc3c64235973e15941a88c8e826b028c09a81fba72228ca09aca8704ee04d209dc513100618e431f868d075a165209ac3550bce2e440518a87067a0dcc3c58f0b157e2ea415586b7060a2c4a051c0a3167a2a1c56981eb0b9e0d4c19e85e7172204d451981630ae211043c5878d0f1e1ddc39a875d0c661cc44ac8b13174a2ebc7eb8bf50c72193c5d48a3f08c2109c22287af0ce6052209ad0570881028e33c8a3315a6173c54385e7172215c422080a305661312051c4410f1a1cd44ac8ba50d4e2ea43c787110e621e2c3b2857103d60d4c19e894d1626046c103929b173e07ec0b080a3013204c409d8135052a3724151870901561a9481b823503b6195432b85990d8119e65438ad30b9e0d4c958905315a519ce2aa8697024a0eec6e5464fa06a12a408a8295097110062aa86e108021a543308402898b15542b8816321de3c6c2999067029605042588baf03d21a1414d878d0eba131425c463382360a5c0fd430586aa0dcc3c58f0b0f1a0d941b8811b0fb607ec286829502f604c418c83048c372f948f684588b4704bc36f87e11f450bee1b6869505f5144e61188030db21a4c3308594895b18e40fb42b3a2de2002157c45508ae0eec2138026840f1cd4982816b0a26081a155c2ab0c7218fc49f84610d1e12b2155c5550dc2308c20086950cc2168a0fdc7710e6a05bc0b582af0566144c10281fb05550bee347861b075a3e8c62181c305f5188e3088e0e8c3715543e88c430661184e31c863f0661179e5438bf90e6a1e3413b837a8bcb1f4437945df8a8e398a2e7c26d150d0cb6196826386660a7c13141b383663f2227cc29b0d6a0cc417d84f88b971df41fb41a986da0a0c0f687d701824c1c4a78fa70352070c33085ca814b029474045bd86d23e8c8a689ff0ded128616986d3182d10ee31b843b0c19065625087ca8327064c0ca87808b53152c85e457b8a9e1bfc2c744bd894212f22bbc221034a009a29fc70700150dd613b837489d31bd4379916f0bee26c435d84e924490ca62b78632847f0ca411f45398ce24632297c36f1fa241b40b18f4f107a184c37244d986621bda24cc29b05a111ee8b1821e887719042e786e088473e0c82392b888370c64474831687071944486435f82a61daa190c27120020fda0b8c17117fd0bde2878f1c85b7085c450417986be07da050c0a1004a2e3416d9067026202840bc8b290a7a4b1c3f587110e621f9c3bb82f685b714f401280a102f22e3496387eb0e221cc43f3877705b62ca417bc6ab082d0b760ed815e85b704f409c89f285470da437b8c19061505e60508025064205e4193853d171a156c151833f12a6214c1a9829b157630b423d42a3969e1dbc37d8725061a41b431086b506620bec16d85d9203105e6190817905ee028401282a308361d9a0bcc0a1004a14f40bc82a3258e1f9c3f48f0b0e6a2ffc1c142a3969624f450b41798a7a0c841b480a1004a1bec21192c70fce1fa4785873505ba2ffc61b80f102f20c6c21d80ab0b922be457b853f0aa649b429591fb0dbe264434686930fae0a141518bd51045108e50b855f17b62bea190c53d004a02841908b8d258e156c211832717261fa47888735149211945a78953273229ca238c2f320cd119614d88e712e10c9e29e802501420c9c5c644238a7a00940508321171a4b1c20dc7e71e16286c97f8b4e87072b8497f82dc86430094050832107060c3414d853d258e23bc3f443838a7a00940508321064f4b1c3f487350a7a2ffc57e43218a7a2e3c5c1823d0aba15e42a28afa85ff2ebc34b861d059a06147c441b58aa61a5c3ad411386b21aac089418b83161cca0d9cf0d0881062e3e98f2882e3046c5af416d827a04e44f8414f84d6451a085c2751385038e0c592308143028408580e3004a05b42ad87670fd21cd449a8115252214e45ff8bf90f620cfc53c8a81149a214c21184711fae2ebc1939199029d05b65418bf90e6a1fa447c40e38142042c01280e30f4214e42ad85790fd21cd449a811702da1cd45fc847126aa29ea0b6c5390ab615e43f487351e221f9c3dc857106de2fe42ad83710ae61c04545889f14f21bd47d786770846194c04d846481c7042c0508539004a038c2ad85790fce1fa4785873525fe2682071c32101c605c423887df12a2))) (q (q (ReplayFast.packedGroup 6 0x156c31642cd9802042c1a0853d06a60de43c987c10e420dc429e92c701de15bc0b1802506de20d46448091147e26d42ae8f86821714f41a989b9067e15740858fc084670dbc2b882298946419a113c33f0a7a09d41a983790f1a1e3c39a873125ba419c09890bb25ed089629e833f0e7620a43c987c106fa291a0bbc137044a05dc114822723d5082601d80fa82f3058c5fd8179067106b61aa8848831f0a5c1ab92ab1f0105fe2a487da81cb2c4c119828501ca0a1c1348031150e2eb43af8ad3068607ac0bf81a9031e1a0c0d68627076e37420bfc03104662eb40728549050a0a1c51982cd01ee03cc0558ad306b61b1454381eb06861d7c1b18269173e159410483850d061e5c1958827052e3c2c3b2817f16790826569875f150e0d8c1048627076e46bc7dc86f3099626c49a6859d210d0b361198a3301ca0a14569828704d200c416d848f173e0b3405a83850c224b3c6c842db84660a1456982f704660a1c3af80fd225a361c1c28d80859b11bc5438bad14662b4c5cf8b7d068607ac362835b016a15941668653234640dc59e87691f9a1e242358ba8859b2df45cf875f0de247e47dc84f71752147c29483c90c36360a164d0790b363d5a104c1eb068608243b0843c846708cc5b34257a13e3f9a119cb13046600c45d6423384d20dec7a5878c835f0d9c30341ad8d9608220d4c0f71069063e833836f02c60e1441a906d1fa243c417c40e5806206a414382850c9a48f4072818f225a03cc07c81af035a10543af923d0c9a35346eb8e7508662e420d7d12d1b8e31dc48c875f016d06b676d8e6d03aa3a520c7c1a9050e063c0729183006248f4326875f1cd9063e072803103520a1c91e864d050a08cc0d781ad0b3600340e5818e846739b468381e11db5039601881a9050e48f4326875f01ca460c6ed40e5806206a41438285070a1d7c91e864d01ca44b407980f9016e3f3418a40e5989a0d8c0728233020e06bc0d6859b0b3a003c33181f705da1bc2119d0d105d21bc4310881081cb313493b80e519da06bc0d6859f0b3a003c0088a4a838b018c7cf8886835300c43808536831f3b6c68381db1d290616007800d179105160078bb4814701f403d80268063028c0188c070146063c018864525e23d040e2822103522ebc47382c5030a05143f78e80838b063c1b780a30062058c3228f4120ce07145d7883501ee1154084821b062e052c282421b982e112c456410982121b220e2c0a30062063c32292f10aaa3d0441a80f708aa115c2668425243a198c1198c5c831f028c018864525e23d040d48185031e319c1108d891be9063e05180310c8a06a49788baf038a0c5c0a2818f1bca123c0fdd20318ee03f20e2c0a3006219140d48f410d2a1a3c5d7829b06d2071416382c5043e0cdc0f8888f066207ec45b85fb123214120fdc0a30062191410f81ef25e2221c282889103f60ed428541fb88aa03e402341c5a5e207142258c3b21dd07161b482c9043e07c427c85bd229a43dc2b692fc83530c6405180310c8a07ec0c7848f0989063e96786228063028c0d4803102c6063c0f682830742030c1b58c9b073d063e01880a3031e1bec601418f831e086c0d4418f806206a40c2825705b60c5c3f78e81028a1a5c0c282db062e095c018836f01461fbc74081450352071414e82cd034a1d2a0a2c18f03720512166c2db04ae0c5c05181a910aa41c416642db814606a401888e704ae088405181a90062239c3b781ef126615c40b19067243e0acc20781410961095e01880a30352095c18e8697175e0b6c0928014863b00c412b87ef062e419c2b8836f0146058c0d483af0daa10ec18e821111590c76250831d1fa90ebe018906706de058c0d480a3075e06941088339053a1d2a1d7c0310ae20dbc05181a924b20b3416981290fee1b5c21d831c84af00c483380a303521dbc473814b03de24cc282421b814614bc018418f955a2b24654837e828b2c6c6548256806300c44bf80a2806306a40a280310146196c18b83ae8063051418b8e19028a0c5c1d781a9054e028c0fc86c7030a37d410d84b30d2e2ebc70a863b0c82085c2308dd11a760004018818e8437051410d8a05145235fc1bf43af82a61a7210dc145062e06146fa81a90146086c70883af0a2634ec250843724710ebe4818b671b7235fc09b825786fe2cca10dc1450352028c36982170436095c1694323867e1ab212bc9031b71086e0a28137167905160d480a310b21b340a241c58d2e2ebc4b782cc830b2d9c1388ad2828b06a414d80a306d205147a7814d0672469c2ca833122de407c3d990410bde168c36f888b04263fca0a6c5250a56179444e414586d206a414d80a30b9e086c19b81ef028a1a5c5d783af030a442c1688875024a048c01381c5116e053473c825701f505160a28599140905160d483690146173c10d833703de07c414d85df064615b435b88eb116e05340a2857686470c8c08e8ba48bbf028c49681ef066e06a40c286d70da614141688f5125de003401d909284370da405190ef00de189c10d8c3a8b3316644ec45cf814609a40d485cf04262ebc5d2887b16cd173e05181a906d243bc292852b187610ec62485cf0d2e2ebc62883af0d7a00022e7d0ef0a560da4292843b1892141435b80010d7a3144369874c8a272d344ab851286472ea4495903306b6) (ReplayFast.packedGroup 6 0x1c44114825d154a0a6c1e591a70d321684435425d8aa2138481a929f093e045433a828d0a6508a656683431a2a40d433a83cb154908964c3857308d2156c56b853b258e4cac90c87e910ca28f210dc01d130e08942be87e90e6a486c52041ab800e042c55740e3930a12ec54e408385ee0ed444a841e800f001c19380070452020c41a9067026215c4009821b050e0afc05d8573162a2c3c0d587671aba154412e87e9022a0acc0a38f11115e0eec07185dd09a90afe14388fc843708a42b880130106001c10d82be84bb1544833857106de097453682b1084a12d42d38f14857f14f42b98b15161e4b1c0d587e9087a123c284421b800e020c11485710026419c098883501760dbc194853d16062c54526855d0af2357410d87e9022a154425383bb1e2219f426a42b18ae20dbc2a8828d14d9020e041800704521c5c0508c070ece1fa47888735162a028400e85730606292478b81150c4e19d4430821a8107001c4cb8007010508a6003810b15d106ae0d58b1481072c0c0418a4c844f0e5c58f8c5c808f1aac1be40078ae20dbc0858163000e419c0ad80470076089c1439189070e2fec8d3822884cb15c41b79081073e3172114d06706de15c40ad815502223e746b587ef050e058c2b980a122221544299828d096a362431b8ff2844f011c01d857307421c040bcc0a102133d0434b8504807720d405d857106de058c012875102120ca40098287034a319c10c864306660ac462e916f007628fc0928445098e0b4201dc5730d360b4401d8105011f123c2854047906a02ec833857106de058c02380a1011e004c00a829b061a25a48c481470e2a48fc2de81f7035242342ce8fa51ed1005641a80bb06de15c40ad90671ad605e400a887f1f2d023e02380a1106a02ec833857106de058c1138229011e2ebc25690ee8453028483388350ae61c047e882650592050417b8814844f011c05088350176419c2b8836f02c60b6c2aa808f05360acc0a087151f51023e2aa815b02c635ac5368f1b10d9011e41a80bb06de15c40b180250652089c0478551147e129c09283bb0e2a135415f82bb008e065c1c3408f804a15c4009836f05521fbc1db855d075e0b84047822885c32cd413581b91bca235c6f14227855200942b982e1044e1c0413242e186de14f42258a5905c22d4a084c573004a042417642658ae20dbc0b18fd120da09941cc444b94be15742bc87e90e6a25645b042db85b62da221ec5510e6a3c441818f171492045433a862708ae0a36296828c887705246e48f090e910b6e5ac82db16c108a61d782e1174d038e2908a48800f038c2b8836f02c6001c00e8228851b154442e84d4800f15c41b78163197a20d48338557191225a40488c83000e28fc146843b06de058c2ab896920ce112c21e838518be34e416484f518b90a361b7828c889725e472d897c887b14f44bd899f138626dc0f5834b06ae1b142ae85790fce44d43f4443b875e10ec0418ba0887710541d785f501062e5220ac479076f2e5472d8ba0875f2a2c72d8a80873f18dc85042cd93862f344dd40e38ae20dbc0b18573106a419c0ad855719124a641cf809101c6294c87782cd02a90e861b78163092a3f421cfc01d09010df63bb876504e6250c4688666863b157423a857485c30d244ac932f0e6a04c43f481890ab223220f7cd5914d9042e0858a95021607bc581421b96060b6c58441ab961e4cac584410b8216086c050833f05c20df419587e90fe61cd43ca857f022a0e7c0d58645063a239c3e48220835715542b8816303560acc87790671e3605047d4439f86de058c34b8baf1e8218e40d5829b21de0b440fb800f03390df617083710ae61c041be832b0fd21cd4788857f06862914565437d9fa241b42fb857102c615444d890790c3e489426084588687047456642e185520d0c1138acb05c21cd4948434385520dbc2b7837102c615cc3808fd104ca0d0c72d8aca86872b34552835106fd0c761a187670fd21fcc39a8795063a15fa1a1c6e706fe2b1a195c53d0af21d9c2ae8ac0863b04740118a9c85c314f43c687e91f32008c54d421b8436042a113c57106de058c5d78bf5147e0b8427f8639084e04943f28461044d0be614d901e85db1c043a8421b8142086c1a982f91161086e10d86850aaa0cfc2b8836f06a60dc40b18109116214642ae83770f161e343c987350eba1f042bf857d022a11bc17082ed04da07ac3c08295067212e459f42ed86fe29d2170c55505c1086e1b885730e020cfc29e835304363f3417c885284370dc42b9870120da3f442fb90b506e215cc3808fd10ae20dbc1a9816304ca086c0f792951729086e1a982ed0aba0dfc5cb41ef86a624ba084cf410d2e042434a86850ae20dbc15482b1062e07bc62e41098c8a248483381a9021211520f7c6451e82058c60b821b034a201445981ef0bf2089a170c697175e129c1708f7284cb28fc212826485f3156c3d442f7891e1c9c3a442ed8f7e2e9a154c36f0552246435b814b118d0b6e2ae808e844f1f640a484fb095e1d22085c10b152a089c0858986844f042c113837101c64bdc112c4791589042e085899702160cfc11288290e2e1e4c3e087668217042c0b1836f0ae2155c833883519121dbc0488c83059b13bc2aa8024846715cc2c84227803a058c119410b844e042c1a982cd0e2e)) (q (ReplayFast.packedGroup 6 0x9418b81b504c6044c032906f029219c40d886a2818709743d68037004a0a9c00a937303ea0e14975825f072a099461d80c284cb05440e0805d10ed097e134815301e204ce09c813283eb009412e918902a60a9c00a9021006e4dcc3d68133027236dc0fa82c31b66077c0ee81d11b7e332c2e18db483eb009401b825d26e646242b9850907620a9c00a902106da15440fa84192666114c22a8699255d07d63d685730a120ec40a989d303ea097c89f81330272332c0ee8db28267156c29e81330af1097e04490ad083e11bc2be81330272332c0f18dbe82671fac39887e90e6a28d44fd81330976256a0fac5730a120ec42a8800d0ce20a240fa825f210233ec305893b08a2116c854828c84bf15cc044907b210a17ec2cd845b0c9214a422c425d854e005401b857305561c0412e838509fe15cc24d88ab1c19097601b84ff0c22021c2b9849b115638dc66c81e31bf509561c8938c841f13fc1074229875a16ba01bc42b054e00541b6822904aa4444107908f0ada0f84122824b0cbe1bcc6f985ab0b760ecc71484d718ae13c471a874f0f4a1e6c5f983ab1bc200dc62f92871b5d08a612a82930df60e142b982290afa1fa439a82cd00ea38344418cd284ab0a9c00a8573048215cc114857d0fd21fac39a8731059a304c03a81610262045412a8dfb1106274a12ac279075d09061558504846f1edc41b82d70f6d08ce55087e88463090462f4225901a3c92107c573093622ac720420384620dfa0ecc03d25a5067e67b866b0ee63b020a4c07f05ce49c2061c29b1f1e0c02012c2a7002a030c41a802509ae0dac0b181491fa1060e20d82c504a237840e88df2829341b412a866110ad030e0508573018615c4380802509ae058c1538015106a052418b841b03ea0954200863f0805052683380c7018a0dac0b1886f030635ac0aa92eb0291060e2aa829b05f61d6a0a4c87f2485044e199829f075a097a061d067004a135c153801506d6058c0618835018a031c121814881870a9c00a88350186044a0a4c86d12d235aa089c2a7002a20d40638183004a135c1b5857323123e74188811304360ac434c860f0111044e0cf8024816715c47324025854e00549c885730166009406d87ad0b2102ce059811301b502ce38b80b3054e00541018149041e089427f88ab1c8213fc154861104360762112c0ab045215f43f48735044a0b32114c4151386396c4dd414981660524107422581b20eba0a4c2a7002a15cc24d814920cd086e12d924519710526062836b02c6052427a8c5d04aa093c19c838705720adc453420fa01202ca101c51d016507de1d88fcf08aa3df4212859b0c9106ae14181ed1761042e0358226816702cc1539391002902ce153801501de15cc05987010ade0dac18340b3854e00541558024802b02cc00a803b000e05b4085853b258e151426b81530a764b1c3f587110e6227ec0d5813d0d5607960af81e30d8506ae09e80f08267306c4b6410b833e4dcc51a40f19b8a36e41c28db6802b02cc01d8007002a03c449e83530a7a4b1c0d58a3481e314f44b5401581e202cc26b801481e302cc01d8007026614f4078810b258e1fcc3ca89cf140d04ce059803b02da04ca0cfc4d7222105b629e80f08267001c059803b021604cc14583690536135c2b985051872154c5d790ef0c3a31bc0fb8d6d002e007c0a8816d0fa2184c2d982f105fd05b66db8001116e136c4788df8826700ec003810b0166135c0a98133051636da099c55b046e05b2059c007007602cc517853d06b6319405a8b9a82271eb411940b3822602cc099803a82df41d45e6413382660d6c0b780b50a76083c0988393129505be29d9232826714f4012856d00260d6c1078c65263204c405a8393166102ce089803b000e086c112853d0166273451a8e5b050e28ac27f8a25141e182418e80790fd21fb447288af0eb20c340cf813303c902ce1128a351cb628ac27f8a0f10f207ac29e8a250aba11d418e93150fce1fa433f86770eca1cd47888303260a12fc08b802f0132080c315816f13f60d5c05942258f0a009210dc01d043627344b68a351cb6486c515873509fe1fa461e8a0e8437007465e41ab86824dfa0c8c105032204020bcc10123620412089c179127a05e401d853d06b6044a0bcc007145e001c2b981790e02281c51a8fcd13f6008c3c987c112823e1a0bcc007007600940bc8585140e0d4c1bf8a2a82f3042c503837b0f261f0409f84ff0afa283c23a8a24827f21ec515411398ca02d45ac410b940e09b44e6408d827e044a01dca95000e00ec4ed808d014215cc0858ad682df0c342b686b70b79042e2aa86fb0b621642046c53b1f164c643f4808d1545038e33683008077001c557893d13b500562b98178800f001c08580e3152a0284557906702620054143803b231209943f7832b0fd61cc40af807101110056520853d002a1cd43f48f991589005628e83490a7a20d41b0816312b205bc56581150aa206ac00a829b21de462438a908d0352115a0d5c551106a02ec2b8836102c628fc21d84250e2a0eec7b99039057611540d4838681c7001c54a81ab000e02842b885730026086c2348225045214ec96387e90fd61cd47888731265611941818a491e2e0454313867510c2038a114c55b0ae2004c1b081630ae614f43b387e70fd21fac3e987cd0e62) (q (ReplayFast.packedGroup 6 0x140c0988b0304662bca035c06b00ba107a129c41f0a06458a107cce302b236aa105c509033315a40cc858e840b08f44cb414783da4a8c7a340838176042c1b78141028e028c04141f7867e433494841b186da45ca02bcdf500ae34ea070c067163d037606e80e101d2331a0c1c007041505b600387e2829b001c5434125800e2eb2090c0071465044e0038b1281bf213c25840d9800e2cf2061c007138102862b18c868077001c5694025800e2d9a00ac1ed185a008410c4013867620a2003c025002600ec00a8007272227b2003c0131606157400380a112a22c52050c007002a004c01d80a104aa2c0c2ae853d0306254a01dc013007603644cb403b800e004c38b89970ece1fcc3ca804a800f004c0038ae8802b004c00a82528027004c83381310a7a05c2009c013127a25045ed401d81860492009c0070a2e2f6a003c007003a02849c8803b0182004c06f853d13da4c6456f40df8076028460382aa80270d8c009866110a100ee00e8007050a4814012801d01420aac0039391007627b45268b150696157c237857316063e2c3d584750fd22c2457984ff087900ee155853d0076009400e80a1000e4e44142857313da29341a6855f1f1606c42fa93150fd2045458486750e6a3c442a893050d9e189c1028c79119e2f941d884c108862ecc7a8850880770aac0fb401d81be0074003803b02c623ec2b8836320ce056c5fd8d648077037c0038281004a481401d811301be007406d857d0fd2001c0a68121051905361408f27133104861408f2681bf00ec06c80250076265a06cc0251606485c526403b800e00ec10782aa80770a9c050803b01b2327438b40d98242053406c847901be2e820a6c0df1469036606f8a8b174202bc06c41218552270a01dc6fb000e053418a91fc802707b4140916b260e0482003c2af0572001c01d80a1002a004c2b689ed02da2c3a15cc2af0142004c2ac8bda855f00541558253800e00ec29e89ed06b6094a155c23d0b6e2e8206fd20710621f047c580df14490aa6421896c851b2c143b189ee8513477c609424580ba05420a6c363029a15547da813b0c7e18e48fd86a10b2a3e9c122920484ef0cec699426586c245d2131d0fd1f1a097e03380fa84bb22fc25842558c8a4bc2129cc65016a2c0a123cae900462b7a120c28306da06ac88a8f471072189c320832d00de3c8a11ac551055d08ce2b086d084630d541b942298a8212f2112c56511fd086e10d9202843b150c68a420f8fe220d200ac2a7002905960b2888483ef009458a41f38d0e2e9a0d8c55f046615e20cdc67b155d060e13b8a4c82470da41854113921e265a084c33d06e9030e2988714817b027c04e89c8804b009415380150142030400e8573017a09642c58c5702121c02060c36d222a0a0c061930711f502f62b980bd0182497a061c1ed050602540d5821d07a6044c01340c1804a0a9c4b08014817b00941538015014215cc2c28240811f0d940e088b6806f070c45b4025814200940478037054e005405e86111c920a1462b80c119c603e44708e191bc20c5c0cd829b1f1d030662b81db03c238646f98de1048e08c205ec2a7002a00940478775017a2052047c08f004a00dc2478e4107c20354153801504460304079841d080e352c6be8e490e1a38d2060c025011e00dc2478e4107c210ac153801519c6048c2598fd7076213fc714802d07521e643d180c30182092412781f71be6395444c8e348247009401b82a7002a023c8888285017b3f34434408f804a381c01b848f011e107472481df11c23782047c2a7002a00dc2478103004a025410787751c0e315c2b988691f9a14142a883b10956048c26a81831c31009601b8025054e00542b9808f017a0d9414d80970e022ebc34b8bf5055618e4309823525b60f640e38529038622dc1c881b105a240bc0358603024a184205ec08f054e005401b80250ae602f438082ab02a63c242848095091e07cc0608673004d07ce04a80a30187123c07e40bd811e0a9c00a8037012a00942b982850186054c784820f0a1102560f980bd0129083e24781f581460412092c48f1f9d044e06082628187023c2538551006e0a9c00a857305561c041429021018613fc34c83b90c223dcc092812305861784313806f1ea2109c222802701820402061c0c302264b6c114408f8ae6023c282413386da0eb41228c9a811f15cc2858037011e04cc1d981f50b9a11520fac133006e0a9c00a82ab0ae61c0414291890186023c2ce859f06da07d42d78f25041e094411288e11fe5089627883c683eb04cc01b82a7002a0aac2b98701050a023c1b6810500fa01ec20681f5017a43c443641f58ae61c041428100811f15cc0474133854e00542b982ab0e02030c01b8285231215b41b6860f022616bc48e848f03ea04ca107c10324e609820fac25b04a649d408141339fe645dc044411386da1b8c35782248187198435985ae806f030c01b8fd7041e04cc14982a7002a0db40129377022506d66e28149827a04e44fd4133854e00543ba8e071fae036c01289c504aa044c70c938d225e0bbc67181d71be5044e06d815302663712061c0c3052615cc0618701006e2ebc31c862717ea1a5c153801506da009403781130c2643bc96d823503e6071c0e188b71e7a0982089c57301861c0401b8bf50d2e2ebc153801506da) (ReplayFast.packedGroup 6 0x465c8338abb02620d4c1bb82350f1d08ce259823325221cf4419833f057229145c982e104aa3f3450d8f851651091e8528a1a846708145c641f18ad20cbc0f681f111aa45ca10ec1211cb628ac27e8503145e289450784d70792283c304861100f238b487e8cda840b0ad4102821d145621cc948811d02921cdc1b487cf081208a451a421d89ae465c10e8acb067e0d4c1959067174e04c492e895f1aba3cdc0758675022a08cc59a86ab064108ce1e683272639087621c8872840b00c4157833f024a047e6af8681105a1f3c10e40c380620492046c11f138602344b68255018504ce061808d12da15ac27e89bf026604c409e889b133d04ce061808d12da047c4e18133133e0d9c20441a382ba14340b84133818602344b6811f138613f469889a70a9e1be49268fd712f60c14075411f8346047c4dd8133134e0d04046896d22da43d208fc0c3011a25b427e8503137e26b426f811f1c69068e09989a70346267c1a8837d011a25b40999067134e068c4cf81310186140c4d689b700461e2c3e984fd137e1aac11941a3811a25b409990670262269c06181a30cea1a0c34080eb137615246ae8115079a25ec22689b30a0626b41028627255a20b411ac73125d10816046896d20ce0504046896d20ce20d403180c30b1a08d20d1c133134e02344b681631e2e08144af883306a61e544c3837b04b24cc2099c0c30dfa04cc0758683023615240d191bf133d068e046896d06c2030c993893905e60e2a08fc3c9136d0236046811f1386068c4df8139048e0b744d34247834626fc09c8563011a030c49c86a502b9068e0d1899f026e0d641a389a7023e270c04680c30a92091c32e41a38346030a1c3c6fd1f990d1e061811f138602341a38392870704dc16ec68305b9047e0468387134e0d5419d80c3073226ec08f86590dde0e0c4c3899f124a08bc14b851902ed0e661cc89bf09fa030a1ccc387134e023406192ff0e861dec68686ef133d0e1e0e480c285bb0d043cf895d05ba1e321c1c355018604dc09c899f137e1bbc27e89c306fb4a544dd408d818602341be8137133e068e7e686f903450df60468399018615a40758383133e0df44d386fd03923ee449c8387138619a44c3834d075a3e1434c89ba86fb030c439839283470df44e1408d873219d407589bf02720e0c4cf86ab0346023409989bb0a1e269c34b881d13850e0e1c180ea873303ac1cc8133134d0e66061839f0732270a1cfc54f23990e661aa80c30682429494a8393137d0e0e06183690812270c09989a706820e0c4ae4387873225b406189390d4a04dc1c387430ef60fda099c39912da030c0e489c3069a24e435285690dfa3ee48d48915133e04dc1c3932f0e821d0c4dd87350ef6152c27e850306060fdc85e8153192e44dc08a89871fc604ca1ccc0c312721a942b486fd1f72194c9938beb18c604c48d489150156261c1348239133d0e4e27e89ba870f3f2c1c1c565136d0df606186fd134e0df43c68ff486fb030c37e89a7069a3c4466189bb09fa42944df4375817620d21a5c0f510690ca641a80bb06de0ca41438c6711f90d0e2888d2112710cce1b08beb0ad64c4407b857a865748342498506864f0d9c412856b0312487c24880830a0d09de2a786f909d104d687a8135103108be09b8277045e1e2c28c92ba863b058c1219285074d049e6d08cd30b8a049a183ca410c622aea034c06914350b7628691c4855737bc0ed8cde85530a440188700851b00ec7e482ba822707740e98e011bde42548378d790b9a17443088e4b1c4610142188e891c621e7422f8486806f0d9435c803681d703ac4f6811302b62c5412ac36f0811056e363811302b62ba412a8b090ca204ac340811d0dfa36c212ac28d01d627b412a8113051a1f4c40c86c30c120aaa146c113048f1a9449c415b869a0a34587837102b62b7c1238351027a1aac3c792271eb61cc416e415b9cb62c2407589ed051a2c3c1b78549022615ac4629067106a056c09881410156357408b82a90f161e343c787b90e6a3c4439892dd14923c5c3138677060e265c5818561063a2bf49aa842f0136119a18ec49104690c1e0898c8d0557140c57942a981d627b41a6811306ee0d4c54a91970096265a146c113051a12cc15486c70256047432886811b610aa607589ed02261bf457482a91612487c45e8ade855313f408940eb81d60aa40758ae905562c3c15ac33f21490aae08984fd161204ac15a40eb85560c1c075899702260e3c2b481c9217a22ec58a854b0c9a19941c18b08860f044c075917f132d001e003908a81cb001c0724031800e00c2180c00711d90bfe003870485f7001c96742f7800e48f201ac00700690bc6003888885db001c7b642e1800e3daa16dc00709090b5e003894c859b001c24542c9800e1222162c00717510afe00384828577001c5cf42b9800e2e42157c007174903ae0038b130a22194c0e48b1512721bf42b482af149a46a48dc8269152a02b4075854d0b1e2c0c2378565108d03ae0038b1303922c5457e809f00ea03aa157cb03000e152477387390f6a1ccc3dc8f0b162615a40578813185e2b7c57e86b70a9a2c3c2c78c5b091a2bca155c0070dfa2c4a154c00715d22c4c19f82ab05522c22155c00716261be472d8b148553429427e8b0e851b13f45844255800e2c4c27e8b0f264e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc4109821706fa06f20c3c455003503de0228287187e388c07b8cd51b8e379c0ea8dd3038a382207bc045050603da05ac045050602d47118e1d208a03e42498fe719aa387c07bcc3f03c2076c6e98e09048e379a05ac0450506061c82280b5241a072c1f080f71fde38da0e5c283208a072c7f38e36839703dc1f983e519b243ac71540f7850641140fc80d51a820cdc0198deb01ee164c3ce871f0152022c6ba80f303b6336207bc42b21ca073205ac4910036061c248849303520a0c822916f01f23f9c07b81cb056602d40f081db044a34d45eb8d371a76091e10882e923950896249842d141e2acc1128b72816b0a0c8228fe701ee03e46608cc5016a10dc1238cdc85670fcc4858bb921f217e4480861f038d072e7f38cdb1a8635dc15981cb12150ace7f380b5086e390c123c21717762b520e5d0f921d24ce427e92490649061e1418e3b01f203dc24884930352337c6a38d79030e0fcc3088e44830f02d421b8e4b042e37740e981e11bde1f1472240b595622dac05a8a088227044c0f08e44830b10cc6a340d181e603e406a8e3b1a8e35e406880330866022c6e080a900a61c6c38f85970e05034606a80f300ba351c6bc80330866022c054871b0e3e1e8c3ce8d671c8a449c7d58def1c620f8c87d4045850e061c0c28503082601140958319096d01160c284130a06061c0688045039612dc141824683970614209850301a2011414181cb048f1b24924801f1791072e1438185062e140c06882830396176c906856905661a6a0e5c185050e0c5c20981871fc612640e2c21106f906160688045050e061401f9055228607142a584fd099e072c18b83190932085c1088f9308ae14c41be41cb8c22133c01f808500c241540e591d91c1a0be47078e0b07d23f920e5ca7f0c2206f20e2c185007e450c141828722b63ff482285d10a0e246418b81bc830b061c068804505060a1c0e281850a9a03f40a283c323a6411486e80d32492141c48c81ca838b061c14384cf099a07147c984b7043f0c5c24c8318838b130426780d109fa152c0c3804505060a1c1dc80fd03323f8c2c18533112e109c53581c503970c5c25b41c586d20cc445b87ba830f0344022828321b2072c0c38589043e13f40e2421f830a03f40a2888723a643720e5d0d901a201141418501038b071407e4187a1b203440228283030e091c0c2c185077d061e27e819881a316042498491178e161c7c980f9008a0a0c1438187077a0efc068859b001a072c56a41879f663e4c26081870bae0ccc16982d105360c5a0c3c2cf043d01162b5804501ee12442498825030e3e4c197923b06ce11ec6c284fd1ad501161c38327008a15ac0b1828706ea0c5c18c861506ce0a6c02191a705a210a42ed920d068e407c26992a686b715ac0b1859f0b3a4054214890518d10c9e2b5835b01fa02ec1438387064e0c5a1c3c56b06b6420c0228387066e39aa1c3c56b06b603f405f9083008a0a0c62e902d1cd501162b581630422011453f835b01fa02ec05f836f10d90bfe7078e0b05fe35ba1bec31721de0c62193c61507760c9a1adc0f321b2061a1a3c36909b10cde2658dc701f90cce18c83330a06140409583c5072212da199c3191f660ef41e084b709fa0e42176c2ed1146171c45243259b7e05646d243219cb62da2182cecb1daa10cc6ab42f99b723f4c43b40218042451217ac205174507fe2ed81fe848f124466780fd028a091a176c8a305da0fc41f18d1685db34441f58ee285c308145bc42dd97de43e41cd42cf866e17c215cc5232211091e2a688bb235e14a48ea4239839606f211ac1cd003508ce27e8b6083470e3c2d4415d8ad615ec19987f5092d006e00d815d01d502b63fc8f288037006c5a782b9015a2fac0559327026224e4352856905da3ee43298363071a24546318269165208e455d415d80362d3c15c80ad264e04c40e48b930a9205c2056c2b900362d3c49c86a503922e4c50d80ad01d644e4399877711862ca41c38b8d0ac604e40ae40ad8572006c5a78a1b03922e4c1a682ed015a02341c790bd122a152c5948f85171502b600d8b4f0572286c0e48b9305da02b455d8b85015e01d419291b914e502b650d8273015a0ae400d8b4f12721a942b482ed1f72194c0d187451651068e15c801b169e0d6c1c38b8d157e04e4144401b83462e4c00d833f05720b847e68b2909fa2e2c7c282551435068e00d82b91cb613f45c5401b971a0ae415a8a1b06de068c836801b0d4a2e2c74984091725068e5c682b514360dbc15c8569067e08cc04682e1047a152407588db14e6068c37b86a523e619d411a8b2924c604f43c78731182508d60b1833f0466023412c83cd15760454990882883472e34119808d05c2152446d8a73047a03ac15a8a1b06de058c15c85690dc6068c098813d031a2ca412c88b700ca205a0d1cb8d04660234170854911b629cc11e80eb056a286c0b18d5d022a00043558b29079a096433a8abb06a6257a00dcb8d056a286c1b78163046602341b88fd120da17dc352801b034603ac7eb8b930a9235748f988db022a19d453983cd10ae0c5c167401b856a286c8368fd10bee0ae41b781630ad204c409e818d1652006c17a8b93047a0be4075401b846602341b88a73233a027400d423385720cfc1198b8b09fa2e3412382b904662e2c2818b6d067e) (ReplayFast.packedGroup 6 0xec0c18025011a300c0a6403b806a004c08d801d01b20a5c37d838102490096009801d01b200d40c1906d011a1a94061809b27221b140c7803a8027004c01d80a5011a4e44052808d018600d4012801d01b20e0c09040a5804a00d400e80d9014a053413d82a2814b05b40128035003a03641a893090f1a1dc41a88cfd068a16d400d4013804a02940098120814b00d419d801d01b20d4414b822f04ea05dc04686c50185004e012801304ea0234061801d01b20d4492e80348027007406c802506a200d4009808d02fe030a009c025014a02fc15d836f02c6088c00e80d9006a0a5c15380d5030602c440480130f161e343b2877101ca317438086b30d5e41a44388875055e469c2a9821481cb088c00e80d906a200d4153865322de08ec15281e9067102fe01a801d01b20b1435587d4814b00940a684410f161d943c68025003a036401a814d04da08bc090836f0ae20cec1a88297054e02946129036814b088c3f786531fa20c4c3808031051e31fc052403581d600d405f40d186c615b48fc86f30ca61a942e58388806b00d404dc01d01b204c409b813d024209941624035806a023400e80d901360b14068812106c209942b79009073a050c901803b0e9206e46f288d71bc609ac0a68329034a22547f940d1806a0234061809b058a15b41b180f301e21a943798e5b055e152401880d10e6a3c4407280f906063c5c3678385029a045433a862705ee237410040d1803a034406c40f9806a023400183630ada030c00e80d91e2222bc7938f17034e00ec44086bd0c1e06e46f640f3806a02341a680c281a31d0406840f1806a023406190f5055e152401891f31aba19d408a80f10e6a3c4451d86cf0c4e039407982d101f2237417b40f986c6000c98391a7034e118400040f38c4e007406c8359006a023406186c5052a31643b681fd0299039601a808d0186152478886cf0e6a28ec00e80d906b21b145e782950eda07f4072814c81e3007406c872f0ef2206c20b409b803a036426b86ab013604840a98359157e03c43a187310e22079204dc01d01b21aac26b8035011a030c16b82bb00020d3499791f31aba0e5c9c8906723de0abc33a8677022a045c01d82b107ee06e400d87791bd21cd4788809a817f03ac01a808d006202fc92d40e580062392068c0e51f9502fe18b801d81e603ac0688121003a009405f808d057648d4785878b1929034600e80d1007603cc075802506a603e492e80c281fb0cec07e40d18ae2034413f808c81f3034404640f3806a023405fc031017d034601a80eb023603540688075024d03460688025003b03cc0468031003903ce0c186fb00390346068808d006a03ac19d80f302420d54917878b1e1603e2079c0f320cd03f604e820681f331b415d40f385ca04c4068808d006a03ac19d80f9029603cc09040f9811a0dc401a80eb067604c40778c350242046c94d872f0e621cd43c7816b08fe027401d8c2d029903ce4ae80e58aca0aea068c0e50242030c1a0803106e21c0406840e5a0ce00c41b882f3221902fe092801d004a0d043808e19017e0484068d0a51f9a0b1205fc47120d90076092835d017e056c01a918905360c340468003011605341ca8e0f05f6396c22682af003a006a05fc23d024902d637e8cbe81170a148d4808a81531a0c0f9408b8062022c09240978a9e00c2045c097047a056a041c4331ace4404166406d823603aa022cb21168a2dd41a881f68067161c27740218a8e05c2004c33f1ac620a2003c61f08ad000e0038163000603941418287106a0dbc05d80bf00420022003c00305060a1c13480250186001c1a083730f163c2c14681208013065c0d482a91fa2411419b8fef2699000e001806d00120a1c14182690c22140c906803316d2281c0cd816f16c100ce4aa833f06e61e2c3c68f0b0e6a4a445158acb1f922e52001c033010601ec036920d050e0a0c0228003046a084c10b8029093a0df411c4083800600cc079806d241a0a1c02280d50105000e019856900da0a0c02280030ca62cdc22a81cb0c860d1c63b4083803607341098029093a0df41ed82ff1c1900ce001865300da15a41418287006607ec07e8369251a1bda036c2870506000c32980f9092618442b4803300da4b64351406d8ad200cc1088083187601b41b482fd0ded01b62b4858d00d9020e18c8bb706fa0b0c7f1403395aa21dc10b821106320c5c1be81a70c4a0d1a004c1a90ad6058c1438283008a000c329883506de065c8338c5d00c640b4004861115aa099c1088c5f063100268338c5d106a02ec1b7856b0a0600243078501192e020c1ad4009832e419c62e83df083d000e2b4804505060a1c06a80b5000603440f080331c8a061404585d31bba2fcc089879d19be00243e380f30c960b6a045cc4f0c1e0cbc1be8e12806711bc9068283050e07e406a90451fde31240ed90e51c8610c419b8d43006645543ce871f0152022c6bb80f315aa071443b41e19c46387c07bd0451fdd03461f080d11c46095c70f40d187c20fc41f18009208a03447f38cda81a33f9c8758e2c8013391466f91271c61000e05a828303f203dc0f0822507de03540688d47000600247b84225989e0fbc237828301aa337c15581131bba384c10882e903f5078623786050506411490681db21ca1ba400d41db866e072e022828708aa)) (q (ReplayFast.packedGroup 6 0xa2c001829081cb1cfc299407780ee002206ec64d01ca01a46a240d18a9a004a04bc0dd1be900c613e803080bb375c68181dd1d5900c61398aae803300c40908493003201741ed859b0b4e43f40308003260e124404b858d09da13f436e892d0d422ec4042405d80620484248801909260174249909d0b1a020202ec03f01a1010602e927910560542019c83904c100660198019006204842488097000616342c086df0dba189c31d806f024a14cc2618fdd202a12c408684b68067006401881210922025c00185670b1a13f436f86dd0c4e18ec0378165024a00cc25b812d0252010410c832f1f7d0106001804102260822092c429012203ea00cc031024216340f880970dbe189c037897f06f900460088019010904869068030822b0244080411380063e540a240218036008407540fd940e04e45b240f985ea2d82078ca0716ca0c6c81940e3886a47a2068cd8503fe0f02066c54f0025020600480811c5102fe1e4800880f301e400440a5860a354c2188d54813b107c1768008809f139428a84e2808b062c2e4400980122d1400980a509fa004c052854b009e2fac993856b06c20114066809d0606045405f80d101c6418406c918481c70d840b184c303dd0346075804522720272066c013009e02a45bf80a5008a02fc0998c7516d902fe00981a3014b011404e8bcd16e90276009804f01522dfa027c01303920114027913916fd013e04e8045002602942a5804f23e2263a027c09d008a004c05284fd15e22bb40278139051249b2058c0c10025027600986fd013a004c48a8b21009e04dc05f917f016102fe65f83428163027448a8b21197e2acc0688a66813b004c0e4809d009e01145bf8303022a004c0588b2105360c348da8938816301145bf8bcd026e26ac05882891f9502c62b28b6e813b0274050c02312290276009809d0dfa0724590804f09fa0d7c06d409d8dfa32fc696404f808a004c0238a1122722f344f18a0d0dfa013c65f89151a59013e0098045008e284489c89e3060604545e68a0d127214442fb836314760d344b28975013a28244e3804f05360c343588a89111e021c03a8bc0809f24e437e85690a96013c34886af0cde06640a984d5235244dc7f18448809f13f482e4045808a011e0e48012808b004c37e8047141e013c3998f0b0142011465f80db24da0232022c7331e1615947e58b211f92011448a8a8e814301143998f0b15da2dc460e89151641013e00984fd008e011439b873101422bd448a804f164102868ee8b74809f28445bb813725c9011e022873300264c9c49c804709ea1bf40cc838f092d011e288865312721a9437e8beb01564c9c098854d018242f427a846f01b6146c5768915017d011602387370e62004c02281c900262dec94d813102724c9c508404780261bf415380f3025616fc6d540458e7a20cc79d402f813e3f62011c6fd002500260228b7f009e0d4c00484d7005e008c0098371089e32ec078400980462acc017837101de0d4c022833f005e008c1b8844f135a044c5bf8549186602844a38f7900121e2c5078a670cea04541e68b73164202c40234045805e008c0098371008a03bc027844f135a03343a08c2904aa283a022c0231566011400986f9130600bc07180130df23f340118a97067e00bc1b9878d135a033602280130df2260c533873501fa2efc0758fd716e9011601780450119013e0118ab2808b006c5de87350f1a012a01ac6ef002500be009802f0df2013c1708fcd006a0dc4022404f805e00d401180130ad21be47eb804f08de1244559825501d6283c00d8b73067606b411780cd02422de2027c013241a00be07c8f33006a008c0928b7f06f21e343c78731156623dc533802f141e0ab45b9402f802607ac78887350d8a0dbc7df8825026202ac6ae929b02be28ec5248f17217e00bc08b876d013218ac3178677009e06ec29f412580460d4c55940f980260cfc001803500462acc5bf83531976044c1bc878d01e222bc4728371062e246c4738a0e806b008c1388ab28047004c011865916fd008e07c846f0026008c2a48035011a124400d8b730c622fe405391a4806b03e42378035004609ec04e8867015e2dca090c6b7164103e6009920d006a008c19e90a516fe004c01a8355252a03c2073d20d002500d650780350026008c8cb808d01ce2dfa01ac013004607e48cb8f4501f1008e01a802300260db42048a0f16fe1e7c3c58f0b246a2dca089cb7f24ba2bca079c4fd002500d61b68013081200d43c680231fea283a01ac02300261cd407989af14d2284401a8af51eba2ddc61a84fd16f503ce0118549011a299c50780351cba2bca011c1630446299c08980f31642008c3c68f110f161ddc1a8801306d610245bf8cc3185a03c414a84a88227004c1b58409047a2dfa07cc6f924f503ce53380eb04b22aca078cb7909fa2dd2072c0bd1196259a071c27512e5036618e82430ede35aa061c681026a1afa060c54d092242f205fc3610ad6058c2a686fd18c613a2054c56b02c6153c9938d3123ea1bfc2c78033088a0572052c5bf06062bd204dcca70119024e1b691e280c70a6c1ae80e2807702a4075403583560db488a8839000609040608147087d00968338063106900760498338802700ec00e80d90026048409b8359006a060c04682bb0186159431440138026) (ReplayFast.packedGroup 6 0x419c098813f16d200940bd8c5d0d4a030c119402580262d645b2810b106a02ac8338131004a0dbc9c88b1d155e0d5c00180ad18ba1a940aa80c316c2140c0e680bf009e1f743bf82df045637e2056c653015905ee009939106de15ac0b18b1d0ca607445b484fd106a419c055813127222abc1ab8b611986209c3b2877702f5074613b8012815b419c0128b1d16ca05545ac8561106a02ac833813106de1aac0e68b61015a07420e6c0130ac215ac2a585031e6202fc027842108d906ee7218d43086e387a0dcc0130ace17fc30084fa836f196400941b38a06004a0d6c5f9034f3e0c0c9c00300c2097a064c0c91e2505f64228b2d184d05ee0dc823f05b105c622e845f1d62132c6c5415f800600fc08240c18182060a048c0911ee90116022808c829b0684046413f86de04a209dc4631c46050c722412d826e057a090c079199a336c0ef8cd08067000c01940e58dfa328200ec01d01c9047e3ab81828233124400941178926004a084ce211c86050c717409980060412022c171003500d61c88fec804333640a68e2a800b068c09e81a68007047c01a800303260084084801304d228bc1aa8bdd0036001437c812d01d62e6c15181b3167204ec5674005823e0cfc01a8269004204240c98a2f04621e3439a878b1e16000c1aa84b31756048492e8a3b022e046404c8b9b0aca05ec7e5800502f9000e001810900422a0a01ac035032609a409f803502120084134835503ee2e8a01ac021000604240228a5b16ba256439e88330692064c5018f851abe2c6401a8b68823f0424010804516c9042600984fd0a02011400181ad0376043408f8317067e0a6c1b281cd00261404099807909fa064c001826914562a0411883550f221e3c3ac873103ce07940db813106161a9408441bb8026140430881ba835b004c27e812b00da011418c8da0833706b40cd816d02d634120d6cec71a060024769419b99fe04d4764411f94be2d841a481cc8043047c0108193043a28d208fc269023e0cfc0d6411f808a004c08f810d06da2d64281856909ae18440f0819a83cb01e40af411f804201145b4834d09ae047a010c1e50272135c00986f90ad222ec0f58fd7004107960f481e483d70cac00941e984d20cfc0d6819310f628ac096833f04d206b40c9887b1456135c03680130df236ac28186f90a9e1342096c697025907960228193140d078687c918f0ded072e16e801283931be4009401d803a14ca08fcb6916c2047c5b24109826620840844193808a4e4408640e382ba3362052c30501c602920c6c59d077210a20b4c1c919b1046e08d811d1615034e12784c8806f00dc06941279c5239240b58e4080a7049c0298e1f027a38b2029c16b02a2386a005d2cb1fe90016029816906ee1e343c586c51e6e257c0c985c10cee001426e800b0ffa0a6425287810f06185c0fe842f0c69013e05f804e82f33b4c76381431d9d053e21381788217042c41d8226824f38ac70e81431c6d03a620384051cd5031e22e845f1b2503162f4845d029d015e1b281ed251d00c60d0803103da00bc0b180d504b2106c07580750236049a017c013006206840f6826900ae00bc2b5818c80af0c5c01881a104d2015c01780c7018a005202bc031034207b406a826900ae19c48e1402f81d20794017801280af0794009803106d615ac134818900ae14046b5405781aa43cc02b40e981d206840e5836d03da0354134927503c24a3c879924704360b9c5d88221061e422442241cb81aa03a486b883503960c5c0f48d8e81d30c5c07441e9862e11bc134929283cb0c5c03b81e519a503a670680e919a506361b58ac30319079606a8086805f09a424681a1006209f45ac8a07163a006c40987410f623d1c313802e839709f418f41c99c6e002470e41998332335466d814319ad068613e827914bd066e09980bf1c5906660cc8e1f029a38b20ccc15d0012386a0cbc27d16c1062e2468012829f053c0c141738a02004a0a7d00b0315041e2c680128207004c28090ca8183402c0cd40a7a1fa236408140458006004c060804503922a2a022c0c10162004c02286fd014d0306058801b008a09a406081eb0c62479c4178761039503060098003127247c4352854b15021a048f940a78036072428891f10ca614d42a580a7069203040b987330e721d943b08389029e2d040d080f7922a03aa060c1c9023a2e9a022c0130dfa07940098285069a011427e8fcd0ea2276c5658f851545011614280450006079400980c1060e1b1c326851112720e3c4ed819917d60e5c0cb84cb01ee094c083404583ca004c1a6828512721a9456791f10ac604e42a5804515950796009828503ca47d456b41e5802607240098003018219320f0cc9324e9076e5f38f6683a3047411441cd80f21ab20e5c349240107162d68c6e837704cc70741ab8ad2004a0d4c0310119069e75e8e9d03a239da0d1ce9b1d720744739419b87c20b6a0c7c3e10599062e1f082c8830b0f841d5418387c20f420bfc3e1079d05de1f082be80130fcc004417188fa00220b7c477001105b61f8800882d70fbc004415d87da00220adc3eb001105461f48008829b0f9c004414387ca002209ec3e3001104d61fa8008826718240044063861a018a041c3ef010504b61cf80128253102400941258c8a103a090c3031755044e1c8869e821b))) (q (q (ReplayFast.packedGroup 6 0x744213852d0c4e01bc0fe8319062e069467782eb220a009a0b3c0170316048c0e385d903d1057e0c585f307f6174c0e38123884a084a033c123002e101c1fc81732196309c00180670525048e00b80ed83160542033c21703d1005e0bc8016806f01e46714017802e019c308815f20b200da033c061233d00de01b819b020e191a01bd339002e0c6415b831720b22fbc09140178c22416407d8bef267205e401b808701da0c5c00b813300f233ac42f810d058100de2739339039a41640018845062e0c6490f8167022e411c033803682f32fbc0fe401786ca005a0afd04302bd05a61c280c282bf05a482c815f15a905a603b915a82bf01840af416587fe02320afc3fd2255029e0b980a682bb04fc515415b81a205660d580c282a303440f7414b84b205320a4c0030119050e7478eab03ae3402022c00d008904be22e84631b1d048669d8e0f1c1a020c704400182420002071c12f01c504ee00d8473011904c67788ef302d63b92097c13102b604d471640e39c56038c71b41259a2604d4775404390c6010a090c85b1b6d03fe0a48b39026e28ba069c00301fd032e1b381250311019603280ca814f04840538ecf026a3b42053c15d02b63b4a04dc09b035602ac05390d900ee03ec275814b1232034c4668167077d034e0468d2901a6329a04dc0a721b203ec27980210156029c86c8077025e0c5c1c2809a825f456c35140fb80ee141a055c0a721b20262053d33900a5001617180fb000a05ac0a88e7080ef01dc053808c80ef06cc30881b3014e021c03b80ab19aa03cc0cc8cdb02d605a408381ca8157029c0d980ab014e06cc308808719b604bc05381b3020e021c04680f3036633640a88d2911b2335a097c12f008904c666d815119ad04be0d980a7010e05ec097844901562f42097c0a70366125a010c131004204bc0ad8d2282633bd4778815d1a3904be0a880208243340c68081511a09046677281511dd5042618b810902f1029e00681b3014e1844073c0f502be014a048c00d0006039c04840a7801a06cc00180f3014d045e00680030201029618c80a482130c5c05240e781ce04f40b58ebc81f7077c00240f5801a000c0c840a5814a04f40b58ed0814b3b240a88ec4807706cc0b980b901ea07c401d86510826029407d831506ba000c011838c81f700347668ed90862061a07ac31924fa03e2052c0a50173003404c40a5801a035420980b903e2006418c912d1daa3b2c73680a5031d02e60d9841d0826194401d800d01aa3be47808eed01063582021c0ad02f63ecc26784430a66010c97740ab80ee0232048c00d0006024475f40219de604d468c4017863222dc18b400d822e02ac08c800d0d520d2c00180211f26088469c80171399003600180fb001a046408b80ab1f26056426582188157045c308800d0042045c08c801b020e02e41124021801a0464055907901ea193408b80210362033409740f5823200340559079000600640a340b9822e06b2006c15901ea046408b8f930006003401f8120801b000c07a80b9001a00ac08c81171f260f041df8d850b3a04c41108d39021227340859391148204ec46f90970e9104ee0cf86ea8213000c08c811701ea3e4c6c282211a720efc00bc1ed14be0cfc85280f31505003608b8119001a0efc0988017078206340bd81070982315c29940f58172056408b80f50103041c04040f5822e069a05cc1190036045c00185a5015a05ec083820b045202e482c82630326139c0b2802b039e14cc01988df0c320e9471440b9815a04640558003022e05ec1058159003606ec08b800301aa066408480f50456050c09d8d711bee34f4711822d00aa02e45f4422b9a7e10dc70d413b828604ec6b842298006045c0798263023202b40bd820b020e02ac0ac801b044b06ec71a81431c51073e0bd80ad039d082e2d2859b077a0f0426081cf801e003421492d0833f073c4074159822e1842022c1b301e6082a010c021020e011411280ab0c220f74029404580424ce40838045010e38ac66c815d0c2238da0a0c0410e920912092c3670282201a073ceb71d72054475a40919d76050c75b402181ce011404881071b7a0084489861100a500860108cd91c3a3ecc0ac8da2822b000c08a8e5e81cf18440488107044a014a048c1070122041c09283d701ce1272092c045020e03cc96a812500c218440b4412581e64b542738045033e041c3a98f83093a2f54623816913f20492113c52d23160972112c15f1b09063e0c7910118e105be0b7808c82cf03440b38f42843b000c870421b80060a4a10cc0031fe507860d581e08123000c05584228027024400940e581ca004a10acf650025076e0ed80128083010400942139ece004a108c723002502d605a8012815302a400942098572004a103c343002506c60d88012840315ec00941ff8e1e004a0fec939002507ee667801283f322ec00941f7a64e004a0f9d1670025055e0ab801283e347d400941efa17a004a0f6c38f002507ae814801283d340f400941e7a07e004a0f2c511002507467ba8012839b159c009419f8b06004a0bdc581002504c62a58012821715ac00940c38b1e004a05fc589002502b62c3801281572f5400c849c8127189c0378237033e00f48e0829b0339013e0498012800f004c2fd854d0fc2001c0e3402580262c749c88aaf06ae) (ReplayFast.packedGroup 6 0xc8c07e4005801a39040028413083a352c7248e2901aa020a002c009000a0054010813d0746003430881308043005400480050c22008408c4015801a3902002c4f30009002600a800d00121844093400980120054010c005039a03cc0fc86a8802b021c004c015004200243088e4880130054671800903fd00860218017841e371200ac0150c0a008400b802d1a3a05ac6898605004200ac28384f11a4e3e0c8318026805b002409a8ee917de3bfc35e88931df900ae07983d6802f005430280210bfa00ac00481351dd232dc77f8017117100ae30280210bfa34745e88d2702d6344c00b80278d7a349200bc59b0b4e133434d8507077a033410a844709d9005600a86111a45005600a86111de90056308816d024a00840e5802101e6456c73e905903a63a92008c03f1931003e0408052800f03bc0f980da800b011428340018002062c0028107006d00060a88015002200140078089002a003c0038319062e05cc01380ef002e0bbc869802b0002052c0d4402b805607040d48c388053042c0654027800a026200fc0f910e64cbc08e80f0802b0044002801701c5004630890830022001c18b836900ce17340f4401181da1842007c007062e0c6414d818b021a0d9410e80d10a6201bc3138456800f001c002818b0132007a003c00705aa001400b81b3031610ac6818d01001e342400a85e908ba33e40bb8b590f8609f43d1808d040a05fa007cd011a06003c67c80110996025c663845f00aa0bc4682841122b233fc67480392075004661391690191003e086824f0496088c0088cc719e2117c2f6811f037d001e003810d001e0014126824b0356099a007c0070006001400b800f1a02007e03a808c801f001c002800f002b04340c5842b1a06342422e85e90022060c3d387c702ed004602c805519e20924663400f80ea0524003c005002e06cc0c5800f000e00547588cf91d5600447564015802a34040a181e303ba3b448ac8e68800f062c003911308221152003c18b000a005c04e8c270766001a00ac0d5002a007c0148027014e2e6c1028b58805323d4062807300b233c2013d1591f5a017402480c4803f34240f181dd03ae3b7473791591d2d005600a8d091dae078c0eb80c71dba41cc74b401588ba04bc68188f503c641cc769400f802a003c017808c801f062c0028017085633e47558ead00a2007c0078eb0803f062c75680171d56001467c842b02e6007c20883ad1d5216ec2e98c97005a06140648eb30f3205c42f587a31789007e67c80511d5a309c7578171060100560c58005002e06a467c8eab1d5a0044758904523963fbc613401180a210ac007c45d0bd201d40604005801e004404385c5000a435c0b980411b910046007810b000a034c00b80d1002205cc03e8015003e06bc63b9067004e07bc18b402781a605cc03e8015021e104c20e8003108a000c0b1810103d206040ce40158282241a008c0110c22026c483803f00a5004e1a68b68801f034c0688159001e001486b80d3011a32b4011810c801f034c002800f01f6104c001814f0425003e84e817301a6005c03b80870006014c01f915b010a017c7f94005800a034c0a84005800a000c043841301a6084c10480d3000a000c043841308aa0134009841d00ee003c2e2821b0d16083431e81bd05a6070c1528f8e801f001406980d1001e06ac0b4400f81a6001400180870826003c009c531066a0842007c319062e0a6c1b28f23043500160078005007e03d42098004801f001401f8087225243cc1d983ad04c1001606980d103de034c22a801701a64274002800f006600f402d82e7108a0c5c16a82e30426004c0188027002a42ac01482230856087c20d85b921e2178c0a6815f1b9e31c43cc879d0eaa1f1c0bb805703aa06fc02c8ebc80af3a1422e8e8a807b42740078031006601dc01e831706ca0a6c02b807f03b2175434d86d30125015e0698005213a003c01e831704c200c4068806b011e1b8c37681e6807b003c130909d108a17641d64031863205f2007c029000a005c0b9803301de003c018800501a64274019805f063205cc173933f016d00c602f90ab05ce00c416985d5065a0b2a018d0df062e0bbc12c814d0001003e069803300be084c2949129001e42ac173806504a200c401e831703860af201ec2d3248e16e2018c319011a01b40188dac806702c40198005062e05cc9c8815301fe36e2019c0d3000a01ec0158095014601f41b282a10066067422a4033a13a3fcc069909d0066013c12d81008067437c06a8120800b005c84e80d3010e02ac07d81cd000a354402f90c108aa084c29684fb0372437c2dc927318e60b4c04580a4800b021c07d81cd002e427406980ab012200440688005007a0214019805703b614b427d86e30185015e04380b500ae0422069c00d0316021a033c1ab0c1d009e0098f0e802f005c1fc80170246009c0c581d11fe214a403386010316034420380e902060c5c18c80d304360964086410382d2034e04c816480cf005c0e8852903d2048c013818b01a218f4081840702e603a486380d300ce05a40b2415f8436068c04681a11b9e075474141238be60fec84481e880cf086c0a682c0804f009c1fc8016804f005c0af806702ce166c1ea81e90ffe17f42fc818b0246009c5f8817903e63dea0bcc1d10a52166c1a38316804f)) (q (ReplayFast.packedGroup 5 0x40098ba71502152401c40138a864a4439e8833148a00e4545400d801601dc1908b60800300940058077000203ac036823d009a2e9c0ca803e80030014012800b002601dc0138a2b174e00341bd878d0e6a3c440168a490036189c000803d053e2f3c4738316804f047401d40258016004c03b872f0e621cd43c785c9008a2d82005c005001604fc503400b80ee002c1bf834f0251002e0ae8005809200ac005800503662d82002c02b004a00140b98042801700a40138565001500ae012802900ae01e401580250052009c0ba805700a600da024c0230049001e0688006804b0124025818b003600946a5404b82b600a402c801b004a3502024c0790052009c0ba8ce300a635f2020c61103c2003a01bc1071ae900ae0838cd8805301045d08049006e00a411e8a7901d600ac39b8731036601e409680a1165d01260208029172a012c0248958809b01e40b0404b9cb629ea024c73d10662e841a68d5f172901060238036807f05cc020403780ca017c020402980b600a419f8355006e42941bf8b8301e62e02014c1750052011c0e481b7009100a602d8b59004600a40ba8015009200fc59781371b8a012c026403f9f9a00fc09c805d1b89012600a80491af901760ab82f301c900a60148281028d016e02d805d00c2010c032c0f316b20d541bf8b9480c3017402fc2b516b10176011805b93062e8472d80771729001e0c581588007000c00340118006004201ac00300690166001813a80af000c0b7400d832e003200ec1ab0039015600180dc80a7000c29c4051817a0032027c1ab0401013606b800c8097000c88b4049863e0032022c04b0019010e00187ac8083000c077403f8006036a01ec003182900ee8a8800c8073236c006403799fa0032019cca7001900c6694800c805f000c188402d92ea0032015cc1b001900a60d58fb8804f02bc0064025813e0032010c0750019007e1b580d880330064153823d0236194409586871b4d006611e8ba6802b000c067400d80060232002c139023a40cc18d932e800700340108003003e02e4002802303660052006c173003d000e00c8003005207ec0118025003207ec011801f000600a40b981b3040603e2001c01f001a000c13740198032003400180bf000a041200cc01f004e00ec00c800d003e009c01d8115117d009e01388bf004e0a7408581630a5a0dbc00e4027801a007c0018835017607d200cc00d003e05cc0d98115004e00640b1822726d5009e0068115003e05cc0d9810b02c6037c299402180e202e200fc6110172003404d9067003e045c03090e722e202140278144803f00340734013867e004a00ac0f9003e) (q (ReplayFast.packedGroup 4 0x2fc0fe8c9725150036000800303ee00241b08527000a05cc0aa810f0222058c056818b0039002e0008003000a05cc059800b001a027407081e4801b000400181f7001200140b98d6b000e07ac64b81fc800f07bc00040058c2204cc03c800b19b5000e001800b001a00140088032800b001400580010502001c08380150061001e00680030016005a002c0050002001c027815100a9001e083914b001e00140008007008e0152007c005001601e40074011820e005a006c0010012054c27a81fc801301dc0068009000202a400c80ea801b0004004921f03ee02cc054816300060c34205829b231225a400f88e7038a42c2004c00514560474001800b00423322001c00100460004001812b001207dc1b081b301e62f0c0204009800604ac0d98003001a044c004400d800603cc0954003801a03ec0d9800d00220b1c0018001061a49247ce81f70369004600680fb000e00047ed800d01f606cc924902f002235940318206802300047ed8047000a0144034864d1aad003e8d08cda801b05cc03c800b0c2204cc691400b801606cc006400b8016000400680f3006a008c004400d8002011c002800b145600140058e5b1469002e00081f70152008c0fe84f50016006407b802e801706cc308801118f6003c7e2830918b9000603b800b001a) (ReplayFast.packedGroup 0 0x1a002c00281730002000c1b08009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31518 : (runProg 6 (evenMask 217) (s31518,get4 s31518 0) p31518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h20 h56 h60 h64 h70 h76 h80 h84 h94 h103 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u28 := (R u60 (R u20 (R u12 Z1433 12) 20) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z5261,Z1108,Z1108⟩,⟨Z1850,Z6130,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z189 u76 76),Z4246,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1229,(R (R Z5490 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2048,Z6454,Z2048,Z2048⟩,⟨(R u60 Z2958 60),(R Z7567 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4590 u103 103),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1407,(R Z5626 u103 103),Z1407,Z1407⟩,⟨(R u108 Z2273 108),(R Z6830 u28 28),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7834,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z767,Z4815,Z767,Z767⟩,⟨Z1639,(R Z5789 u103 103),Z1639,Z1639⟩,⟨(R u108 Z2466 108),(R Z7084 u28 28),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z5286 u103 103),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1871,(R (R Z6234 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z263,(R (R Z4354 u56 56) u120 120),Z263,Z263⟩,⟨(R u93 Z1292 93),Z5527,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z6558,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2996 u124 124),Z7607,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4627 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1472 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z6871,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3378⟩,⟨⟨(R u20 Z894 20),Z4849,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4007,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1175,(R (R Z5427 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1950,(R (R Z6311 u16 16) u80 80),Z1950,Z1950⟩,⟨Z2778,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z332,Z4436,Z332,Z332⟩,⟨Z1343,(R Z5560 u103 103),Z1343,Z1343⟩,⟨(R u108 Z2164 108),(R (R (R Z6716 u16 16) u70 70) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u60 (R (R Z3076 u28 28) u44 44) 60),(R Z7677 u64 64),(R u60 (R (R Z3076 u28 28) u44 44) 60),(R u60 (R (R Z3076 u28 28) u44 44) 60)⟩⟩,⟨⟨Z550,(R (R Z4677 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1504 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R (R (R Z6938 u16 16) u70 70) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3462⟩,⟨⟨Z979,(R (R Z4894 u56 56) u120 120),Z979,Z979⟩,⟨Z1761,(R Z5986 u28 28),Z1761,Z1761⟩,⟨(R u49 Z2527 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4194,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1197,Z5462,Z1197,Z1197⟩,⟨Z1987,Z6366,Z1987,Z1987⟩,⟨(R u127 Z2831 127),(R Z7500 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z363,Z4528,Z363,Z363⟩,⟨(R Z1385 u28 28),Z5599,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2212 u44 44),(R (R Z6791 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3209 u94 94) u125 125),Z7733,(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4772,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1582 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),(R Z7028 u70 70),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3531⟩,⟨⟨(R u20 Z1005 20),Z5236,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1818,(R (R Z6058 u28 28) u70 70),Z1818,Z1818⟩,⟨Z2574,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2574,Z2574⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1117,Z5268,Z1117,Z1117⟩,⟨Z1854,Z6154,Z1854,Z1854⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4316,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1248 u84 84),Z5501,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z2055 u56 56),Z6474,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2965,Z7572,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z4596,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R (R Z5634 u56 56) u120 120),Z1411,Z1411⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R Z6835 u28 28),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,Z3325⟩,⟨⟨(R Z773 u80 80),Z4824,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u94 94),Z5797,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2473 108),(R Z7106 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1154,Z5293,Z1154,Z1154⟩,⟨(R Z1920 u103 103),(R Z6250 u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2742,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z270,Z4364,Z270,Z270⟩,⟨Z1315,(R Z5534 u103 103),Z1315,Z1315⟩,⟨(R u109 Z2115 109),Z6586,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3007 60),(R Z7633 u28 28),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4635 u56 56) u103 103) u120 120),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1477 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z6886 u16 16) u70 70) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3395⟩,⟨⟨Z928,Z4857,Z928,Z928⟩,⟨Z1734,(R (R Z5853 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2513 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z4016,Z88,Z88⟩,⟨Z1180,Z5436,Z1180,Z1180⟩,⟨Z1961,(R (R Z6326 u16 16) u80 80),Z1961,Z1961⟩,⟨(R Z2782 u120 120),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z347,(R (R Z4456 u56 56) u120 120),Z347,Z347⟩,⟨Z1353,Z5567,Z1353,Z1353⟩,⟨(R u108 Z2174 108),(R (R Z6749 u16 16) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3179 u64 64),(R Z7691 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z556,Z4687,Z556,Z556⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5718,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z6944 u16 16) u70 70) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3467⟩,⟨⟨(R Z984 u84 84),Z5213,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1770,Z6006,Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z7311,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4219,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1201,Z5471,Z1201,Z1201⟩,⟨Z2001,Z6394,Z2001,Z2001⟩,⟨(R u113 Z2921 113),(R Z7513 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z372,(R (R Z4540 u56 56) u120 120),Z372,Z372⟩,⟨Z1391,(R (R Z5604 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u108 Z2218 108),(R Z6795 u28 28),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3245 127),(R Z7747 u64 64),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u14 Z689 14),(R Z4776 u103 103),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5748 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7068 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3542⟩,⟨⟨Z1042,Z5240,Z1042,Z1042⟩,⟨Z1824,(R Z6078 u70 70),Z1824,Z1824⟩,⟨(R u49 Z2587 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,Z5275,Z1122,Z1122⟩,⟨(R u108 Z1858 108),Z6178,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z7439 u16 16) u28 28) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4330,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5512,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2071,(R Z6502 u28 28),Z2071,Z2071⟩,⟨Z2982,(R Z7580 u28 28),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4605 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5641,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2299 45),Z6842,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4829,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,(R (R Z5807 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2490 49),(R Z7122 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1161,Z5301,Z1161,Z1161⟩,⟨Z1936,Z6278,Z1936,Z1936⟩,⟨Z2754,(R (R Z7457 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z310,(R Z4392 u103 103),Z310,Z310⟩,⟨(R Z1329 u28 28),Z5542,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2133,Z6614,Z2133,Z2133⟩,⟨(R u127 Z3038 127),(R Z7639 u28 28),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z512,Z4651,Z512,Z512⟩,⟨(R u93 Z1491 93),(R Z5685 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z6902 u16 16) u70 70) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3434⟩,⟨⟨(R Z932 u84 84),(R Z4868 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1749,Z5919,Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R Z7291 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1186,(R Z5446 u103 103),Z1186,Z1186⟩,⟨Z1971,(R (R Z6338 u16 16) u80 80),Z1971,Z1971⟩,⟨(R Z2786 u120 120),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4494,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1358 u94 94),Z5575,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2178 108),(R (R Z6781 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3183,(R Z7699 u28 28),Z3183,Z3183⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4695 u56 56) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1554 29),Z5723,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),(R (R Z6981 u64 64) u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩,⟨⟨(R u20 Z990 20),Z5224,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1788,(R Z6026 u64 64),Z1788,Z1788⟩,⟨(R u113 Z2551 113),(R (R (R Z7400 u16 16) u28 28) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3715⟩⟩,⟨⟨⟨Z141,Z4231,Z141,Z141⟩,⟨(R u20 Z1206 20),Z5476,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2032,Z6414,Z2032,Z2032⟩,⟨(R u113 Z2934 113),Z7522,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4556,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1395,Z5611,Z1395,Z1395⟩,⟨(R u108 Z2223 108),(R Z6807 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7775 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4802,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1606,(R Z5762 u103 103),Z1606,Z1606⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7072 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3564⟩,⟨⟨(R u93 Z1077 93),Z5247,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z6102,Z1831,Z1831⟩,⟨(R u113 Z2603 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1142 u70 70) u94 94),Z5280,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u108 Z1862 108),Z6198,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4340 u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1278,Z5523,Z1278,Z1278⟩,⟨(R (R Z2080 u103 103) u120 120),Z6538,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2992,(R (R Z7587 u28 28) u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4615,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5657,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2304 45),(R Z6855 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3341⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4836,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5823 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7166 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1171,Z5422,Z1171,Z1171⟩,⟨Z1945,(R (R Z6302 u16 16) u80 80),Z1945,Z1945⟩,⟨Z2768,(R (R Z7463 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z323,(R (R Z4407 u56 56) u120 120),Z323,Z323⟩,⟨Z1336,Z5553,Z1336,Z1336⟩,⟨(R Z2157 u44 44),Z6654,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3045,Z7646,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4660 u56 56) u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R Z5694 u56 56) u120 120),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u45 Z2331 45),(R (R (R Z6934 u16 16) u70 70) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3455⟩,⟨⟨(R u20 Z941 20),(R Z4881 u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1755,(R (R Z5970 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R (R (R Z7296 u16 16) u28 28) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4035 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1192,(R Z5456 u103 103),Z1192,Z1192⟩,⟨(R Z1975 u70 70),Z6350,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z356,Z4508,Z356,Z356⟩,⟨(R Z1381 u28 28),Z5591,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2204,(R (R Z6785 u16 16) u80 80),Z2204,Z2204⟩,⟨(R Z3205 u125 125),(R Z7709 u28 28),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4716 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1565 29),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,(R (R Z7000 u64 64) u70 70),Z2382,Z2382⟩,Z3512⟩,⟨⟨(R u20 Z996 20),Z5230,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1813 u103 103),(R Z6046 u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4237 u56 56) u120 120),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z1213 20),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2039,Z6434,Z2039,Z2039⟩,⟨(R u60 Z2949 60),Z7535,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z398,(R (R Z4575 u56 56) u120 120),Z398,Z398⟩,⟨Z1402,Z5618,Z1402,Z1402⟩,⟨Z2235,(R Z6818 u28 28),Z2235,Z2235⟩,⟨(R u127 Z3293 127),Z7809,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4806,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5775 u56 56) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7078 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3574⟩,⟨⟨Z1095,Z5253,Z1095,Z1095⟩,⟨(R u108 Z1846 108),Z6114,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2613 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1111,Z5262,Z1111,Z1111⟩,⟨Z1851,Z6134,Z1851,Z1851⟩,⟨Z2626,(R (R Z7431 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z190 u84 84),Z4247,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1230,(R (R Z5495 u56 56) u120 120),Z1230,Z1230⟩,⟨(R Z2051 u56 56),Z6458,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u60 Z2959 60),Z7568,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4591 u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1408,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1408,Z1408⟩,⟨(R u108 Z2279 108),(R Z6831 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3317,(R Z7845 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z768,(R Z4818 u103 103),Z768,Z768⟩,⟨Z1641,(R Z5790 u103 103),Z1641,Z1641⟩,⟨(R u108 Z2467 108),Z7086,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R Z5287 u103 103),Z1148,Z1148⟩,⟨(R u45 Z1873 45),Z6238,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2726 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4355 u56 56) u120 120),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1293 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2095 45),(R Z6567 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2998 u124 124),Z7618,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z495,(R Z4628 u103 103),Z495,Z495⟩,⟨(R u29 Z1473 29),(R Z5672 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z6873 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3385⟩,⟨⟨Z908,(R Z4851 u103 103),Z908,Z908⟩,⟨Z1712,(R (R Z5839 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1177,Z5432,Z1177,Z1177⟩,⟨Z1951,(R (R Z6314 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2779,(R (R Z7474 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z334,Z4450,Z334,Z334⟩,⟨Z1347,(R Z5561 u103 103),Z1347,Z1347⟩,⟨(R u108 Z2165 108),(R Z6725 u70 70),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R Z7684 u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4678 u56 56) u120 120),Z551,Z551⟩,⟨(R u29 Z1505 29),(R Z5709 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z6940 u16 16) u70 70) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3463⟩,⟨⟨Z980,(R (R Z4899 u56 56) u120 120),Z980,Z980⟩,⟨Z1762,Z5990,Z1762,Z1762⟩,⟨(R u49 Z2528 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4196,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1198,Z5464,Z1198,Z1198⟩,⟨Z1996,Z6378,Z1996,Z1996⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7501 u28 28),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z365,Z4534,Z365,Z365⟩,⟨Z1388,(R Z5600 u103 103),Z1388,Z1388⟩,⟨(R Z2213 u44 44),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3242 127),Z7735,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4773,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5738,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2395 45),(R (R Z7030 u64 64) u70 70),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3533⟩,⟨⟨(R u20 Z1008 20),Z5237,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1819,(R Z6062 u70 70),Z1819,Z1819⟩,⟨Z2575,(R (R Z7411 u16 16) u80 80),Z2575,Z2575⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1118,(R Z5269 u103 103),Z1118,Z1118⟩,⟨(R u108 Z1855 108),(R Z6166 u64 64),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7435 u16 16) u28 28) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4320,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5504 u56 56) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2056 u56 56),Z6478,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2971,Z7574,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z440 65),Z4599,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5636,Z1412,Z1412⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R Z6838 u28 28) u64 64),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,Z3327⟩,⟨⟨(R Z774 u80 80),Z4826,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5798 u56 56) u120 120),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2475,(R Z7107 u28 28),Z2475,Z2475⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1155,(R (R Z5294 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1924,Z6254,Z1924,Z1924⟩,⟨Z2743,(R (R Z7453 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z300,Z4382,Z300,Z300⟩,⟨Z1316,Z5535,Z1316,Z1316⟩,⟨(R u109 Z2116 109),(R Z6599 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3009 60),(R Z7634 u28 28),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R Z4636 u56 56) u103 103) u120 120),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5680 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2321 109),(R Z6893 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3399⟩,⟨⟨Z929,Z4861,Z929,Z929⟩,⟨Z1735,(R (R Z5858 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2514 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4019 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1181,Z5438,Z1181,Z1181⟩,⟨Z1962,(R (R Z6327 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z2783 u120 120),(R (R Z7479 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4487,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1354 u94 94),(R (R Z5568 u56 56) u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2175 108),(R (R Z6764 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3180 u64 64),(R Z7692 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z557,Z4688,Z557,Z557⟩,⟨(R u29 Z1509 29),Z5719,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),(R (R (R (R Z6945 u16 16) u64 64) u70 70) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨(R Z985 u84 84),Z5216,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1782,Z6010,Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z7314,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4223 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1202 20),(R Z5473 u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2002,Z6402,Z2002,Z2002⟩,⟨(R u113 Z2927 113),(R Z7516 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4547,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1392,Z5608,Z1392,Z1392⟩,⟨(R u108 Z2219 108),Z6800,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3246 127),(R Z7758 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4777,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),(R Z5753 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3551⟩,⟨⟨(R u29 Z1044 29),Z5241,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,(R Z6082 u70 70),Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3850,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R Z5277 u103 103),Z1125,Z1125⟩,⟨(R u108 Z1859 108),Z6182,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z7440 u16 16) u28 28) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4333,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5515,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2074,(R Z6510 u28 28),Z2074,Z2074⟩,⟨Z2989,(R Z7582 u28 28),Z2989,Z2989⟩⟩,⟨⟨Z455,(R (R Z4606 u56 56) u120 120),Z455,Z455⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5643 u56 56) u120 120),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2300 45),(R Z6847 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4830 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5812 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),(R Z7124 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R (R Z5303 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1937,Z6282,Z1937,Z1937⟩,⟨(R Z2755 u56 56),(R (R Z7459 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z319,Z4402,Z319,Z319⟩,⟨(R Z1330 u28 28),(R (R Z5547 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2136,Z6618,Z2136,Z2136⟩,⟨(R u127 Z3042 127),(R Z7641 u28 28),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u12 Z515 12),Z4656,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1493 93),Z5688,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6918 u70 70),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3451⟩,⟨⟨(R Z933 u84 84),(R (R Z4872 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1750,(R Z5954 u70 70),Z1750,Z1750⟩,⟨(R u113 Z2518 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4028,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1187,Z5449,Z1187,Z1187⟩,⟨(R Z1972 u70 70),(R (R Z6339 u16 16) u80 80),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2787,(R (R Z7484 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z352 u103 103),Z4496,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1359 u94 94),(R (R Z5577 u56 56) u120 120),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2179,(R (R (R Z6782 u16 16) u28 28) u80 80),Z2179,Z2179⟩,⟨Z3195,(R Z7706 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4696 u56 56) u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1555 29),(R Z5725 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),(R (R Z6982 u28 28) u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3496⟩,⟨⟨(R u20 Z992 20),Z5226,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1789,(R Z6030 u70 70),Z1789,Z1789⟩,⟨(R u113 Z2552 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4232,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R u20 Z1207 20),(R (R Z5477 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2034,Z6418,Z2034,Z2034⟩,⟨(R Z2942 u125 125),Z7525,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z385,(R Z4559 u103 103),Z385,Z385⟩,⟨Z1396,(R (R Z5613 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u108 Z2224 108),Z6812,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7786 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4803,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R (R Z5764 u56 56) u103 103) u120 120),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2435,(R (R Z7073 u16 16) u80 80),Z2435,Z2435⟩,Z3566⟩,⟨⟨(R u93 Z1082 93),Z5249,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z6106,Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1143 u94 94),(R (R Z5281 u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1863,Z6202,Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4344,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1281 93),(R Z5524 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6546,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2993 u124 124),Z7591,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4616,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1468 29),Z5658,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6857,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4838,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7169 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3991,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1172,(R Z5423 u103 103),Z1172,Z1172⟩,⟨Z1946,(R (R (R Z6306 u16 16) u28 28) u80 80),Z1946,Z1946⟩,⟨Z2769,(R (R Z7464 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z328,(R (R Z4408 u56 56) u120 120),Z328,Z328⟩,⟨Z1337,(R (R Z5555 u56 56) u120 120),Z1337,Z1337⟩,⟨(R Z2158 u44 44),Z6658,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3049 u124 124),Z7652,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z521 12),Z4666,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1501 29),Z5696,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R (R (R (R Z6935 u16 16) u28 28) u70 70) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3456⟩,⟨⟨Z953,(R (R Z4885 u56 56) u120 120),Z953,Z953⟩,⟨Z1756,Z5974,Z1756,Z1756⟩,⟨Z2522,(R (R Z7298 u16 16) u80 80),Z2522,Z2522⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4036 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,Z5458,Z1193,Z1193⟩,⟨(R Z1976 u70 70),Z6354,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7489,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z357,Z4520,Z357,Z357⟩,⟨(R Z1382 u28 28),Z5592,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2209,(R (R Z6787 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R Z3206 u94 94) u125 125),(R Z7718 u28 28),(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4769,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1567 29),(R Z5730 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R Z7012 u70 70),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3527⟩,⟨⟨(R u20 Z999 20),(R (R Z5231 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1814 u103 103),(R Z6050 u70 70),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3722⟩⟩,⟨⟨⟨Z174,(R (R Z4238 u56 56) u120 120),Z174,Z174⟩,⟨Z1215,(R Z5486 u103 103),Z1215,Z1215⟩,⟨Z2041,Z6442,Z2041,Z2041⟩,⟨(R u60 Z2950 60),Z7552,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4576 u56 56) u120 120),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1403,Z5619,Z1403,Z1403⟩,⟨Z2241,Z6823,Z2241,Z2241⟩,⟨(R u127 Z3294 127),(R Z7811 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4809 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5777,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7080 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3575⟩,⟨⟨Z1101,(R (R Z5254 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1847,Z6118,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,Z5263,Z1114,Z1114⟩,⟨(R u108 Z1852 108),Z6138,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2628,(R (R Z7432 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4248,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1235,Z5497,Z1235,Z1235⟩,⟨Z2052,Z6462,Z2052,Z2052⟩,⟨(R u60 Z2961 60),Z7569,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4592 u103 103),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1409,(R Z5630 u103 103),Z1409,Z1409⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z6833 u28 28),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,Z3318⟩,⟨⟨(R Z771 u80 80),Z4819,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1650,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1650,Z1650⟩,⟨Z2469,Z7091,Z2469,Z2469⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1149,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1149,Z1149⟩,⟨(R u109 Z1905 109),Z6242,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2731 u125 125),(R (R Z7450 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4356 u56 56) u120 120),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1304,Z5530,Z1304,Z1304⟩,⟨Z2107,Z6570,Z2107,Z2107⟩,⟨Z2999,(R Z7622 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z505,(R Z4632 u103 103),Z505,Z505⟩,⟨(R u29 Z1474 29),Z5674,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),(R Z6882 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3390⟩,⟨⟨Z926,Z4852,Z926,Z926⟩,⟨Z1723,(R (R Z5843 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1178,Z5434,Z1178,Z1178⟩,⟨Z1953,(R (R Z6315 u16 16) u80 80),Z1953,Z1953⟩,⟨Z2780,(R (R Z7475 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z340,(R (R Z4453 u56 56) u120 120),Z340,Z340⟩,⟨Z1348,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1348,Z1348⟩,⟨(R u108 Z2166 108),(R (R Z6733 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7688 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z554,(R (R Z4679 u56 56) u120 120),Z554,Z554⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5713 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2337 45),(R (R (R Z6941 u16 16) u70 70) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464⟩,⟨⟨Z982,Z5211,Z982,Z982⟩,⟨Z1763,Z5994,Z1763,Z1763⟩,⟨(R u49 Z2529 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4208,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,Z5467,Z1199,Z1199⟩,⟨Z1998,Z6382,Z1998,Z1998⟩,⟨Z2893,Z7506,Z2893,Z2893⟩⟩,⟨⟨Z366,(R (R Z4538 u56 56) u120 120),Z366,Z366⟩,⟨Z1389,Z5602,Z1389,Z1389⟩,⟨(R Z2214 u44 44),Z6793,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3243 127),(R Z7740 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4774,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3536⟩,⟨⟨(R (R u20 Z1013 20) u28 28),Z5238,(R (R u20 Z1013 20) u28 28),(R (R u20 Z1013 20) u28 28)⟩,⟨Z1821,(R Z6066 u70 70),Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R (R (R Z7412 u16 16) u28 28) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,Z5270,Z1119,Z1119⟩,⟨Z1856,Z6170,Z1856,Z1856⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z7436 u16 16) u28 28) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4325,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1250 u84 84) u120 120),Z5509,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2067,(R Z6494 u28 28),Z2067,Z2067⟩,⟨Z2978,(R Z7577 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),Z4600,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,Z5638,Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z6839,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3328⟩,⟨⟨Z776,Z4827,Z776,Z776⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5803 u56 56) u120 120),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u108 Z2478 108),(R Z7117 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,Z5298,Z1158,Z1158⟩,⟨Z1931,Z6258,Z1931,Z1931⟩,⟨Z2751,(R (R Z7455 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z308,Z4386,Z308,Z308⟩,⟨Z1327,Z5537,Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6606,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3025 u63 63),(R Z7635 u28 28),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4643 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5682 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R Z6898 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3432⟩,⟨⟨(R Z930 u84 84),(R (R Z4864 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,(R (R Z5864 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R Z7227 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4020 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1183,(R (R Z5439 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1964,(R (R Z6330 u16 16) u80 80),Z1964,Z1964⟩,⟨(R Z2784 u120 120),(R (R Z7480 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4491,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1355 u94 94),Z5570,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2176 108),(R (R Z6779 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3181 u64 64),(R Z7694 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z558,(R (R Z4693 u56 56) u120 120),Z558,Z558⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5720,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2357 109),(R Z6954 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3491⟩,⟨⟨(R Z986 u84 84),(R (R Z5218 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1783,Z6014,Z1783,Z1783⟩,⟨(R u113 Z2549 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4224 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,Z5474,Z1203,Z1203⟩,⟨Z2003,(R Z6406 u28 28),Z2003,Z2003⟩,⟨(R u113 Z2928 113),(R Z7517 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4548,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1393,(R Z5609 u103 103),Z1393,Z1393⟩,⟨(R u108 Z2220 108),Z6801,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 Z3254 127),Z7760,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4780 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5757 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7070 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3559⟩,⟨⟨(R u93 Z1070 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R Z6086 u70 70),Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z5278,Z1128,Z1128⟩,⟨Z1860,Z6186,Z1860,Z1860⟩,⟨(R u49 Z2682 49),(R (R (R Z7441 u16 16) u28 28) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z244 u70 70),Z4334,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1254,(R (R Z5517 u56 56) u120 120),Z1254,Z1254⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6518 u28 28),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2990,(R Z7583 u28 28),Z2990,Z2990⟩⟩,⟨⟨Z459,(R (R Z4607 u56 56) u120 120),Z459,Z459⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5648 u56 56) u120 120),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2302 45),Z6848,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4831,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),Z7147,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1169,(R (R Z5308 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1940,(R (R Z6294 u16 16) u80 80),Z1940,Z1940⟩,⟨(R Z2757 u56 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z320,Z4404,Z320,Z320⟩,⟨(R Z1333 u28 28),(R Z5551 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2145,Z6622,Z2145,Z2145⟩,⟨(R u127 Z3043 127),Z7643,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4658 u56 56) u120 120),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1494 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R (R (R Z6932 u16 16) u70 70) u80 80),Z2329,Z2329⟩,Z3452⟩,⟨⟨Z934,(R Z4876 u103 103),Z934,Z934⟩,⟨Z1751,Z5958,Z1751,Z1751⟩,⟨(R u113 Z2519 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4030,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,(R (R Z5450 u56 56) u120 120),Z1190,Z1190⟩,⟨(R Z1973 u70 70),(R (R Z6342 u16 16) u80 80),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2803,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2803,Z2803⟩⟩,⟨⟨Z353,(R (R Z4499 u56 56) u120 120),Z353,Z353⟩,⟨Z1360,Z5579,Z1360,Z1360⟩,⟨Z2187,(R (R Z6783 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3196,(R Z7707 u28 28),Z3196,Z3196⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4714 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1556 29),(R Z5726 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),(R (R Z6984 u28 28) u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3498⟩,⟨⟨(R u20 Z993 20),Z5228,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1801,(R Z6034 u70 70),Z1801,Z1801⟩,⟨(R u113 Z2553 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4235,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1209,(R Z5481 u103 103),Z1209,Z1209⟩,⟨Z2035,Z6426,Z2035,Z2035⟩,⟨Z2946,Z7526,Z2946,Z2946⟩⟩,⟨⟨Z386,Z4563,Z386,Z386⟩,⟨Z1400,Z5615,Z1400,Z1400⟩,⟨(R u108 Z2225 108),Z6813,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7807 u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z724,Z4804,Z724,Z724⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5770 u56 56) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7074 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3569⟩,⟨⟨(R u93 Z1083 93),(R Z5250 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R (R Z6110 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R (R (R Z7423 u16 16) u28 28) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1145 u70 70) u94 94),Z5283,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u108 Z1864 108),Z6210,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2714 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4348,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1286 93),Z5525,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2082 u120 120),Z6550,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2994 u124 124),Z7599,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4623 u103 103),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 Z1469 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6862 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4841 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5826 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1173,Z5424,Z1173,Z1173⟩,⟨Z1947,(R (R (R Z6307 u16 16) u28 28) u80 80),Z1947,Z1947⟩,⟨Z2770,(R (R Z7465 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z329,Z4416,Z329,Z329⟩,⟨Z1341,Z5557,Z1341,Z1341⟩,⟨(R Z2159 u44 44),Z6674,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3054 60),Z7654,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4667,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1502 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z6936 u16 16) u70 70) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3458⟩,⟨⟨Z954,Z4887,Z954,Z954⟩,⟨Z1759,Z5978,Z1759,Z1759⟩,⟨(R u49 Z2524 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1195,Z5459,Z1195,Z1195⟩,⟨Z1983,(R Z6358 u28 28),Z1983,Z1983⟩,⟨(R Z2810 u56 56),(R Z7490 u28 28),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z359,(R Z4524 u103 103),Z359,Z359⟩,⟨(R Z1383 u28 28),Z5593,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2210 u44 44),(R (R Z6788 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3207 u94 94) u125 125),(R Z7719 u28 28),(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4770,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1580 93),Z5732,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),(R (R Z7015 u64 64) u70 70),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3528⟩,⟨⟨(R u20 Z1001 20),Z5233,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1815,(R Z6054 u70 70),Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3724⟩⟩,⟨⟨⟨Z180,(R (R Z4239 u56 56) u120 120),Z180,Z180⟩,⟨(R u20 Z1218 20),Z5488,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2043,(R Z6450 u28 28),Z2043,Z2043⟩,⟨Z2952,(R Z7556 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4583,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1404,(R (R Z5621 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u108 Z2269 108),(R Z6828 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3300 127),(R Z7816 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4811,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5779 u56 56) u120 120),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3577⟩,⟨⟨Z1105,Z5259,Z1105,Z1105⟩,⟨Z1848,Z6122,Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3818,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1116,(R (R Z5264 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u108 Z1853 108),Z6146,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u60 (R u20 Z2637 20) 60),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4314,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1241,(R (R Z5499 u56 56) u120 120),Z1241,Z1241⟩,⟨(R Z2053 u56 56),Z6470,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u60 Z2962 60),Z7570,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4595,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,Z5633,Z1410,Z1410⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),(R Z6834 u28 28),(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,Z3323⟩,⟨⟨(R Z772 u80 80),(R (R Z4822 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5794 u103 103),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u108 Z2472 108),(R Z7094 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R Z5290 u103 103),Z1151,Z1151⟩,⟨(R u109 Z1906 109),Z6246,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z7451 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u14 Z267 14),Z4363,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1307,Z5533,Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z6578,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3003 60),(R Z7629 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z4634 u56 56) u103 103) u120 120),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1476 29),Z5675,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),(R Z6883 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3393⟩,⟨⟨Z927,(R (R Z4855 u56 56) u120 120),Z927,Z927⟩,⟨Z1733,(R (R Z5848 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2512 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3645⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4015,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1179,(R Z5435 u103 103),Z1179,Z1179⟩,⟨Z1956,(R (R Z6318 u16 16) u80 80),Z1956,Z1956⟩,⟨(R Z2781 u120 120),(R (R Z7477 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z343,(R (R Z4455 u56 56) u120 120),Z343,Z343⟩,⟨Z1349,Z5566,Z1349,Z1349⟩,⟨Z2170,(R Z6737 u28 28),Z2170,Z2170⟩,⟨Z3158,(R Z7689 u28 28),Z3158,Z3158⟩⟩,⟨⟨Z555,(R (R Z4680 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1507 29),(R Z5717 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z6942 u16 16) u70 70) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3465⟩,⟨⟨(R Z983 u84 84),Z5212,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,Z5998,Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z7310,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4218,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,(R (R Z5469 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1999,Z6386,Z1999,Z1999⟩,⟨(R u49 Z2895 49),(R Z7511 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z369,(R (R Z4539 u56 56) u120 120),Z369,Z369⟩,⟨Z1390,Z5603,Z1390,Z1390⟩,⟨(R u108 Z2217 108),Z6794,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3244 127),Z7742,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4775,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z7054,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3540⟩,⟨⟨(R (R u20 Z1014 20) u28 28),(R Z5239 u103 103),(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1822,(R Z6070 u70 70),Z1822,Z1822⟩,⟨(R u49 Z2578 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,(R (R Z5273 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1857,(R (R Z6174 u16 16) u80 80),Z1857,Z1857⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z7438 u16 16) u28 28) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4328,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1251 u120 120),Z5511,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2069,(R Z6498 u28 28),Z2069,Z2069⟩,⟨Z2979,(R Z7579 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),Z4604,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5639 u56 56) u120 120),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2298 45),Z6840,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3331⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4828,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5805,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2485 u80 80),(R Z7120 u28 28),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1160,(R (R Z5299 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1934,Z6270,Z1934,Z1934⟩,⟨Z2752,(R (R Z7456 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z309,(R Z4390 u103 103),Z309,Z309⟩,⟨(R Z1328 u28 28),(R (R Z5538 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2122 109),Z6610,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3037 127),(R Z7637 u28 28),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4644 u103 103),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1490 93),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R (R Z6900 u64 64) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3433⟩,⟨⟨(R Z931 u84 84),Z4866,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1737,Z5875,Z1737,Z1737⟩,⟨(R u113 Z2516 113),(R (R Z7247 u28 28) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1184,Z5441,Z1184,Z1184⟩,⟨Z1967,(R (R Z6334 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2785,(R (R Z7481 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R Z350 u103 103),Z4492,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1356 u94 94),(R (R Z5573 u56 56) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2177 108),(R (R Z6780 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3182 u64 64),(R Z7697 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4694 u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1553,(R (R Z5721 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u109 Z2358 109),(R Z6963 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3493⟩,⟨⟨Z988,Z5220,Z988,Z988⟩,⟨Z1786,Z6022,Z1786,Z1786⟩,⟨(R u113 Z2550 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3710⟩⟩,⟨⟨⟨Z139,Z4227,Z139,Z139⟩,⟨Z1204,Z5475,Z1204,Z1204⟩,⟨Z2030,Z6410,Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z7518 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4555,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1394,Z5610,Z1394,Z1394⟩,⟨(R u108 Z2222 108),Z6806,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7770,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4782,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5761 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2421 109),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3560⟩,⟨⟨(R u93 Z1076 93),Z5245,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,(R Z6090 u70 70),Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3856,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,Z5279,Z1134,Z1134⟩,⟨(R u108 Z1861 108),(R Z6190 u28 28),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2688 49),(R (R (R Z7442 u16 16) u28 28) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z249 14),Z4336,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1255 29),Z5522,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6534,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2991,(R Z7584 u28 28),Z2991,Z2991⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z4608 u56 56) u120 120),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5654,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2303 45),Z6850,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4834 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5821 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2494 49),(R Z7151 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3938,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1170,Z5419,Z1170,Z1170⟩,⟨Z1943,(R (R Z6298 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2759,(R (R Z7462 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z322,(R (R Z4406 u56 56) u120 120),Z322,Z322⟩,⟨Z1335,Z5552,Z1335,Z1335⟩,⟨Z2156,(R Z6626 u64 64),Z2156,Z2156⟩,⟨(R u127 Z3044 127),Z7644,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4659 u56 56) u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1496 93),Z5693,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z6933 u16 16) u70 70) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3454⟩,⟨⟨Z936,(R (R (R Z4879 u56 56) u103 103) u120 120),Z936,Z936⟩,⟨Z1753,Z5966,Z1753,Z1753⟩,⟨(R u113 Z2520 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4034 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1191,Z5455,Z1191,Z1191⟩,⟨(R Z1974 u70 70),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2806,(R (R Z7486 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨Z354,Z4506,Z354,Z354⟩,⟨Z1380,(R (R Z5582 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2189,(R (R Z6784 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3198,(R Z7708 u28 28),Z3198,Z3198⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4715 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1564 29),(R Z5727 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2381 u78 78),(R (R Z6987 u28 28) u70 70),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3505⟩,⟨⟨(R u20 Z995 20),Z5229,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1812 u103 103),(R (R (R Z6042 u16 16) u70 70) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4236,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u20 Z1212 20),(R Z5482 u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2037,Z6430,Z2037,Z2037⟩,⟨(R u60 Z2947 60),Z7533,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z389,(R (R Z4573 u56 56) u120 120),Z389,Z389⟩,⟨Z1401,(R Z5617 u103 103),Z1401,Z1401⟩,⟨Z2232,(R Z6817 u64 64),Z2232,Z2232⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7808,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4805 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5772,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7076 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3572⟩,⟨⟨Z1091,Z5252,Z1091,Z1091⟩,⟨(R Z1840 u44 44),(R (R Z6111 u16 16) u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2612 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5285 u103 103),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1867,Z6218,Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4353 u56 56) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1287 93),Z5526,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z6554,Z2083,Z2083⟩,⟨(R Z2995 u124 124),Z7606,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4624 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1470 29),(R Z5664 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z6869,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3375⟩,⟨⟨Z883,(R (R Z4845 u56 56) u120 120),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4000,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1174,Z5426,Z1174,Z1174⟩,⟨Z1948,(R (R Z6310 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2777,(R (R Z7466 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z331,Z4428,Z331,Z331⟩,⟨Z1342,(R Z5559 u103 103),Z1342,Z1342⟩,⟨(R Z2162 u44 44),Z6678,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),Z7661,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z531,Z4668,Z531,Z531⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5700,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z6937 u16 16) u70 70) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460⟩,⟨⟨Z962,(R (R Z4890 u56 56) u120 120),Z962,Z962⟩,⟨Z1760,Z5982,Z1760,Z1760⟩,⟨(R u49 Z2525 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1196,(R (R Z5460 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1984,Z6362,Z1984,Z1984⟩,⟨(R u127 Z2828 127),Z7496,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z360,Z4527,Z360,Z360⟩,⟨(R Z1384 u28 28),(R (R Z5594 u56 56) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2211 u44 44),(R (R Z6789 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z3208 u94 94) u125 125),(R (R Z7722 u28 28) u64 64),(R (R Z3208 u94 94) u125 125),(R (R Z3208 u94 94) u125 125)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4771,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1581 93),Z5733,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),(R Z7022 u70 70),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3530⟩,⟨⟨(R u20 Z1002 20),Z5235,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1817 u103 103),(R Z6055 u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4240 u56 56) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1225 u56 56),Z5489,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2045,(R Z6451 u28 28),Z2045,Z2045⟩,⟨(R u60 Z2957 60),(R Z7563 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z402 u70 70),Z4584,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1406,(R Z5625 u103 103),Z1406,Z1406⟩,⟨(R u108 Z2270 108),(R Z6829 u28 28),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3306,(R Z7817 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R Z750 u13 13),Z4814,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1637,(R (R Z5784 u56 56) u120 120),Z1637,Z1637⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7082,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3579⟩,⟨⟨Z1107,(R Z5260 u103 103),Z1107,Z1107⟩,⟨(R u108 Z1849 108),(R Z6126 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2616 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31518 ok31518)
