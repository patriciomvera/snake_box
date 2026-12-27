import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s31987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 1153030365788028942) (lf 57349)) (node (lf 10478164998020038606868) (lf 5829873768000938803216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516127) (lf 11275206696) (lf 516127) (lf 516127)) (node (lf 7047258181) (lf 16845930564) (lf 7047258181) (lf 7047258181))) (node (node (lf 22541666230281) (lf 810727102260609040) (lf 1769520) (lf 22541666230281)) (node (lf 57727112241189) (lf 5829873772398985314328) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564270279) (lf 864786791604420654) (lf 14564270279) (lf 14564270279)) (node (lf 62129722466349) (lf 138005219033136) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980976582794) (lf 107212853608476) (lf 9002902910864219226148) (lf 7527046286980976582794)) (node (lf 131404458746023) (lf 86871887822876) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309215443) (lf 963875880890449984) (lf 16309215443) (lf 16309215443)) (node (lf 7852597305) (lf 140754334629998) (lf 7852597305) (lf 7852597305))) (node (node (lf 86321931657363) (lf 864790088998453300) (lf 1153052358839484472) (lf 86321931657363)) (node (lf 35737953542169) (lf 8264898036627138740254) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 1130537656284774412) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 1044953869933412360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3178857) (lf 17181081620) (lf 1335443)) (node (lf 999903581552459926) (lf 711647911599128592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922748) (lf 95669054717996) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 2097179) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325701) (lf 702645109250031640) (lf 108864805060676) (lf 92919001325701)) (node (lf 57728185999369) (lf 711652311524687896) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262138234951729288) (lf 109963242962996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943791) (lf 1130512371275055172) (lf 16040943791) (lf 16040943791))) (node (node (lf 87420906365063) (lf 963857187447791646) (lf 1153022670817132582) (lf 87420906365063)) (node (lf 62126769446959) (lf 7527046286976412385308) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038389123694614) (lf 1130481580922486792) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248813248) (lf 81372987424776) (lf 17248813248) (lf 17248813248))) (node (node (lf 47830836387863) (lf 15033172003) (lf 1062968272603676742) (lf 47830836387863)) (node (lf 105565532782744) (lf 7084360459103108497438) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510338135) (lf 1044920335231418382) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 90169349013516) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 127553416003606) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 7527046280379342618640) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 11543412780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1107975678689460260) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 89620398899224) (lf 16510550134) (lf 13624254603)) (node (lf 1044936279962452104) (lf 783709903683698712) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249124504285601153036) (lf 98963563380788) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662515) (lf 1130531063107223622) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854093) (lf 783720904101576748) (lf 8781713119864653971494) (lf 26939175854093)) (node (lf 11289920812058490978322) (lf 8264952078723155656732) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9076770979996205891734) (lf 138003205914632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 129751499767816) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 918844288233209928) (lf 1099008065946943596) (lf 1253401)) (node (lf 1564827) (lf 864777997390446622) (lf 1564827) (lf 1564827)) (node (lf 193520556818524) (lf 1130512368053829652) (lf 193520556818524) (lf 193520556818524)) (node (lf 3375425) (lf 1062926485121531916) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 134151425392676) (lf 4764852231)) (node (lf 10846892702916925472774) (lf 105562780467216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14430036103) (lf 94565516869676) (lf 14430036103) (lf 14430036103)) (node (lf 1049465172316979368) (lf 1130538757541249062) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293049483) (lf 10940022812) (lf 7231871364596804927524) (lf 95118293049483)) (node (lf 130304812884133) (lf 10201464856) (lf 130304812884133) (lf 130304812884133)) (node (lf 1958111) (lf 13691125836) (lf 1958111) (lf 1958111)) (node (lf 134706416615604) (lf 1062977065811017832) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10134659219) (lf 1008900880973979692) (lf 17181638704) (lf 10134659219)) (node (lf 103916265447589) (lf 900805693018800156) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765570287955020955674) (lf 738675560435449868) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3408145) (lf 9002758780282980319240) (lf 3408145) (lf 3408145))) (node (node (lf 119309428007061) (lf 112163273179212) (lf 119309428007061) (lf 119309428007061)) (node (lf 499765) (lf 774711502401011752) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 1130512368188047382) (lf 1990885) (lf 1990885)) (node (lf 3293511) (lf 135249460641806) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1153051256509267982) (lf 1106053)) (node (lf 846763051944411276) (lf 6641530507245635469328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1769499) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760533807327459983364) (lf 900799095143686160) (lf 16375513136) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 7084252369413516525592) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502125705) (lf 7527172397661583638574) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307833233612) (lf 1130511270958104632) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 17043571204107) (lf 810737553727979550) (lf 1098997067341004836) (lf 17043571204107)) (node (lf 1071952929991475342) (lf 7895918118056491204636) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158293) (lf 109958679658568) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056435) (lf 76974940848136) (lf 2056435) (lf 2056435))) (node (node (lf 99516339658901) (lf 98961684193332) (lf 1044953873959944260) (lf 99516339658901)) (node (lf 35737953443865) (lf 94568603549726) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321693) (lf 1130485979371716622) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 9003056017858387312648) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3178861) (lf 140747420860436) (lf 872488965)) (node (lf 319523) (lf 92368640737296) (lf 319523) (lf 319523)) (node (lf 565315) (lf 783720898799976492) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 90170355744804) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261177481) (lf 878296495538143256) (lf 130855037943876) (lf 110512261177481)) (node (lf 101716168335497) (lf 6420241640352802766872) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328511995280900106) (lf 7527136372163099492404) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129856946225) (lf 1130531062973005892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671497359) (lf 774711505823563816) (lf 8781532975879558823974) (lf 10671497359)) (node (lf 62125695672361) (lf 95667980976156) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 10402988040) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 8707529810309797806088) (lf 3162371) (lf 3162371))) (node (node (lf 87421443301523) (lf 1335408) (lf 140751985492038) (lf 87421443301523)) (node (lf 516147) (lf 8264952079822667284510) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 1130534357884059662) (lf 6376054815) (lf 6376054815)) (node (lf 3359023) (lf 14496661516) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 7305658333195195957270) (lf 13221601413)) (node (lf 125905692598437) (lf 95667175669776) (lf 125905692598437) (lf 125905692598437)) (node (lf 918844288368394372) (lf 7527136367765052981292) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781927) (lf 882796796832153638) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 89620399128600) (lf 135255500439656) (lf 24740957888523)) (node (lf 15772000427) (lf 98966247473176) (lf 15772000427) (lf 15772000427)) (node (lf 15906480325) (lf 112163071557696) (lf 15906480325) (lf 15906480325)) (node (lf 9224480056519836713138) (lf 1130534361642156102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224988445433233416) (lf 11544059948) (lf 1044936275599491120) (lf 1224988445433233416)) (node (lf 1482805) (lf 112160655638556) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 1130533257969762312) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260681) (lf 17180983304) (lf 3260681) (lf 3260681))) (node (node (lf 31337759285257) (lf 1008916280780783688) (lf 140753864687732) (lf 31337759285257)) (node (lf 2056371) (lf 918821192918990878) (lf 2056371) (lf 2056371)) (node (lf 17248821471) (lf 1062934734143586324) (lf 17248821471) (lf 17248821471)) (node (lf 3506497) (lf 1153052355886694412) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 101166210285606) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 117657408552976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 7084360467899201519662) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 138001057775664) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 900805692213452828) (lf 1153012775078117412) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 864774698855563288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978770662473870) (lf 14362214486) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974951) (lf 1099005862830047336) (lf 974951) (lf 974951))) (node (node (lf 14161207443) (lf 11677319203) (lf 140753461166128) (lf 14161207443)) (node (lf 134702591025301) (lf 8265060165114212745244) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056413) (lf 137998104920076) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 1098953083654111240) (lf 3277077) (lf 3277077))) (node (node (lf 972878684850667668) (lf 7516880963) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 7527055300772736909352) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 1130534358420930582) (lf 1990887) (lf 1990887)) (node (lf 3457353) (lf 7231871352502177021966) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 9932505108) (lf 1597573)) (node (lf 8117414155484147122316) (lf 702640712344371216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702576) (lf 900812291967615016) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 16846225512) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605869320014209028) (lf 89619862028304) (lf 108863999754296) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 8264843990133075312664) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 918829987132964910) (lf 13490495625) (lf 13490495625)) (node (lf 1067481769849749676) (lf 1130531062167699512) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 25840603750407) (lf 864780749256523806) (lf 1153055656032239652) (lf 25840603750407)) (node (lf 26941189365801) (lf 6641584557038233780252) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879316) (lf 112157702914124) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 208914994659388) (lf 6051171642093026263048) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 702645114753925252) (lf 1008913530995081268) (lf 140751985475652) (lf 702645114753925252)) (node (lf 11511056563710483300376) (lf 774706004842872862) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761933) (lf 1130494775464869902) (lf 761933) (lf 761933)) (node (lf 3195173) (lf 9003083039456151584776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 8707754996888236507156) (lf 1409392645)) (node (lf 1368227) (lf 756683907872915472) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 7084360466799689891884) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 891802896575283236) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454313395251101828) (lf 878300893584719896) (lf 127556637229126) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 7527046284777389129752) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772246155) (lf 864790092018352180) (lf 15772246155) (lf 15772246155)) (node (lf 13577312605488510992432) (lf 1098986071620747332) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745222795) (lf 11274616867) (lf 8707755006783841157158) (lf 11745222795)) (node (lf 35737416572945) (lf 8264925057125391384604) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804250415255) (lf 85221278351368) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 90169080578056) (lf 3227907) (lf 3227907))) (node (node (lf 118207768879239) (lf 900825483422752832) (lf 1153051260267364422) (lf 118207768879239)) (node (lf 11584834534455200006170) (lf 112160789856286) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321375) (lf 10403086356) (lf 15101321375) (lf 15101321375)) (node (lf 3309873) (lf 134149814779916) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 91270471270436) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 783705505637187600) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 864785693971841068) (lf 1630279) (lf 1630279)) (node (lf 7584161833) (lf 118758397141030) (lf 7584161833) (lf 7584161833))) (node (node (lf 24740957888517) (lf 878288799225069596) (lf 17181802604) (lf 24740957888517)) (node (lf 26941055082509) (lf 8264952076524132401176) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 12885819456) (lf 130305886822541) (lf 130305886822541)) (node (lf 958549) (lf 140754334302278) (lf 958549) (lf 958549))) (node (node (lf 79724190736521) (lf 900827139401121836) (lf 140750642249776) (lf 79724190736521)) (node (lf 64324987297813) (lf 10469900316) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311374549144) (lf 1130538755527983112) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195149) (lf 972867688592605192) (lf 3195149) (lf 3195149))) (node (node (lf 84122774184073) (lf 112161125466188) (lf 1153056760107286632) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 963857189192777758) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 10403102742) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195205) (lf 9529851918) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134610055) (lf 734172510832263184) (lf 127554489745446) (lf 10134610055)) (node (lf 1035923583082487970) (lf 864770298930003984) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1477237857281687620) (lf 109962840309806) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906726059) (lf 14496784432) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552868493) (lf 85767544397852) (lf 1098968476816900132) (lf 112711552868493)) (node (lf 1433647) (lf 8265060162915189489688) (lf 1433647) (lf 1433647)) (node (lf 1843401) (lf 900825486107148352) (lf 1843401) (lf 1843401)) (node (lf 16577872102) (lf 1071986464089030764) (lf 16577872102) (lf 16577872102))) (node (node (lf 29139004465171) (lf 900827139535339566) (lf 972886383511781432) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 85769423847452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 1130512367516958732) (lf 2056415) (lf 2056415)) (node (lf 3408153) (lf 8707745983091911983112) (lf 3408153) (lf 3408153))) (node (node (lf 253979) (lf 5829855753602429288464) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 783718701655769128) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 11141341222) (lf 1925315) (lf 1925315)) (node (lf 3440973) (lf 118756785651726) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 127553281785876) (lf 1597575)) (node (lf 10551960982613777399822) (lf 6641539514444890226704) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197728441) (lf 92366493614120) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 16846274670) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325703) (lf 89619862257680) (lf 130854232637496) (lf 92919001325703)) (node (lf 57727112224777) (lf 86871619387416) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638143177) (lf 1008901980485746734) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 1130538758749208632) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961448981879765196806) (lf 918841536971112478) (lf 1098969576328527910) (lf 9961448981879765196806)) (node (lf 35737416622121) (lf 7895963154052764991516) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426780905495) (lf 123152819290196) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640521278) (lf 8707502788712033533960) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 810733705035423876) (lf 13690830883) (lf 1153051260133146692) (lf 810733705035423876)) (node (lf 106115288604825) (lf 7895990176750040891422) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101304989) (lf 891797947900542990) (lf 15101304989) (lf 15101304989)) (node (lf 3326245) (lf 78074720927756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 9003056024455457079316) (lf 4630683653)) (node (lf 29140078370853) (lf 6641602564839673528336) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 810742498443296812) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1130531060825522212) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 900803493190197272) (lf 15571026024) (lf 1138699)) (node (lf 1044936279962468516) (lf 6641611576436974796824) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 8265060178308352278580) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 140754334285892) (lf 1990771) (lf 1990771))) (node (node (lf 11745353871) (lf 900827139132686376) (lf 1098997067475222566) (lf 11745353871)) (node (lf 91880723694654925561987088) (lf 7379508363183486566428) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804116066455) (lf 1130511267736879112) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 107761266884616) (lf 3350935) (lf 3350935))) (node (node (lf 7895918115861830975622) (lf 107215269298240) (lf 1062977069904658536) (lf 7895918115861830975622)) (node (lf 1548443) (lf 10604118046) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 9002749775282748817420) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 108862657576996) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 7527082309176361648144) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 7896125292435443646508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608430249) (lf 1062940781927301158) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000834017446539126980612) (lf 783715955829489692) (lf 17181868148) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 112160387203096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663119) (lf 13422690376) (lf 1663119) (lf 1663119)) (node (lf 7852433461) (lf 130856380489838) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724123619464) (lf 94568939421740) (lf 127557845188656) (lf 79724123619464)) (node (lf 101716973740197) (lf 7896071240443822080028) (lf 101716973740197) (lf 101716973740197)) (node (lf 761939) (lf 698139315498287116) (lf 761939) (lf 761939)) (node (lf 3211535) (lf 747672308155727880) (lf 3211535) (lf 3211535))) (node (node (lf 119307280507017) (lf 1008918473160097859) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575901) (lf 7379472340983537303592) (lf 4362575901) (lf 4362575901)) (node (lf 843811) (lf 137998776008726) (lf 843811) (lf 843811)) (node (lf 3342661) (lf 127552879132686) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 756694357259911184) (lf 17181229094) (lf 13355901063)) (node (lf 1384489) (lf 900799097828081680) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 123156980039726) (lf 13490512069) (lf 13490512069)) (node (lf 59930564993069) (lf 129752774836272) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112711552966797) (lf 963856087936163868) (lf 1153029267752779812) (lf 112711552966797)) (node (lf 61026184060943) (lf 963853890657894424) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758963857) (lf 963875879145603136) (lf 13758963857) (lf 13758963857)) (node (lf 135805928259798) (lf 140754334613612) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 46732801155093) (lf 107214061568046) (lf 1098997068683182136) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 6346436652957855711262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 1130531059214909452) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 8781541966586139164680) (lf 3391773) (lf 3391773))) (node (node (lf 1269899) (lf 83572547584016) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 105564391079976) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 12349300792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391829) (lf 1153029266276384782) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 1062968268845580302) (lf 90117)) (node (lf 10478164998020038606860) (lf 6198808649475800924176) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 7379562412976084877352) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 13288128539) (lf 7047258149) (lf 7047258149))) (node (node (lf 40133852274697) (lf 10939924496) (lf 15570108464) (lf 40133852274697)) (node (lf 31339370061863) (lf 6346382606463792283672) (lf 31339370061863) (lf 31339370061863)) (node (lf 15638012103) (lf 7896071250339426730030) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 17181138992) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 756694358199435294) (lf 9076689887159191650340) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 7084261378811794538524) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1008911877164236864) (lf 14430134419) (lf 14430134419)) (node (lf 1693418338862825528) (lf 1130538762775740532) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 99516071190675) (lf 900827139937992756) (lf 1153055657374416952) (lf 99516071190675)) (node (lf 4362543157) (lf 756691606333358110) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 1107970729880502284) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 1062968268442927112) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3211625) (lf 972867689397911572) (lf 1597587)) (node (lf 999903581552459918) (lf 711647913478176784) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922744) (lf 7084333445201925619756) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 2097307) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370117) (lf 711652308504789016) (lf 14497120324) (lf 110511187370117)) (node (lf 101716168335525) (lf 6641584554839210524696) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 12080283700) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 118760410406980) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387271) (lf 963877533244899358) (lf 7305793449980110340134) (lf 96216999387271)) (node (lf 62125695688721) (lf 7895981168451274506268) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441748167) (lf 698139315229851656) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248813248) (lf 6051198663690790535176) (lf 17248813248) (lf 17248813248))) (node (node (lf 47830836371475) (lf 15033172035) (lf 1071975471858434118) (lf 47830836371475)) (node (lf 516157) (lf 7527082316872943042590) (lf 516157) (lf 516157)) (node (lf 794719) (lf 1130531059349127182) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 9395634188) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 129752439291926) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 774698306382430224) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 117659287601196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 91269867372582) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 83568521404440) (lf 2097368) (lf 11476787339)) (node (lf 3154485291) (lf 7895990173451506008088) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 8265105214304626065460) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577880275) (lf 1062958374113345606) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 878297596391964716) (lf 1153051258119880742) (lf 26939175854089)) (node (lf 12148170899) (lf 810733702350274588) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 1044920334828765192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 130851011411976) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 109956800512067) (lf 140753327816812) (lf 13745439023113)) (node (lf 2056383) (lf 7896107270340352737310) (lf 2056383) (lf 2056383)) (node (lf 23623114846) (lf 138003206012948) (lf 23623114846) (lf 23623114846)) (node (lf 3408193) (lf 1098955282677366796) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 135250937036836) (lf 2617434119)) (node (lf 10847144907794660253730) (lf 109960827043856) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15503777927) (lf 963864885774172204) (lf 15503777927) (lf 15503777927)) (node (lf 1049465172316979368) (lf 140748629696550) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112710479093899) (lf 10469531676) (lf 7305658340891777351716) (lf 112710479093899)) (node (lf 130303739076749) (lf 7527136356769936703512) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958031) (lf 15033172052) (lf 1958031) (lf 1958031)) (node (lf 16443539636) (lf 1130533264412213352) (lf 16443539636) (lf 16443539636))) (node (node (lf 12013707411) (lf 94568939651116) (lf 1099005860212703280) (lf 12013707411)) (node (lf 103916265447573) (lf 900805694897848348) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827037) (lf 747682759690207244) (lf 1827037) (lf 1827037)) (node (lf 3440913) (lf 1153012773199069192) (lf 3440913) (lf 3440913))) (node (node (lf 119309428007049) (lf 117653516222531) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 95668786282536) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 138003206029334) (lf 1876163) (lf 1876163)) (node (lf 3342663) (lf 17181032462) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 9076870019049658892302) (lf 1138821)) (node (lf 990878240020267148) (lf 85771570872336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238779568176) (lf 7527172394363048755240) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 1769627) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605864921497911300) (lf 900827137522073616) (lf 16509747248) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 7379400274593406222360) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 7896107279136445759534) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233580) (lf 1130512370469748792) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 17043571204103) (lf 810734798842003486) (lf 9003056033251550101540) (lf 17043571204103)) (node (lf 1071961176664260750) (lf 8264852999531353325596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 963880278936961096) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 8707493781512778776584) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190661) (lf 1008905279020367907) (lf 1062968272469459012) (lf 99516071190661)) (node (lf 4362543145) (lf 7084324430306089467934) (lf 4362543145) (lf 4362543145)) (node (lf 6241820749) (lf 10403037198) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 1153049057083326472) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3195245) (lf 9002839851673342902292) (lf 1409359877)) (node (lf 352291) (lf 7084306408210998558736) (lf 352291) (lf 352291)) (node (lf 581699) (lf 8264925065921484406828) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 137999715532836) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261243017) (lf 783709901133471768) (lf 135253084520516) (lf 110512261243017)) (node (lf 128105521160359) (lf 6641602569237720039448) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679563) (lf 864790090139303988) (lf 1679563) (lf 1679563)) (node (lf 62129856913457) (lf 1062957274601717828) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745239183) (lf 878296496611885096) (lf 9076680881059448520742) (lf 11745239183)) (node (lf 35737416605713) (lf 7084333436405832597532) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610110881943) (lf 738675560167014408) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 8781316786604770230280) (lf 3187075) (lf 3187075))) (node (node (lf 118207768879251) (lf 917571) (lf 9003056051943247773766) (lf 118207768879251)) (node (lf 516139) (lf 810734801861902366) (lf 516139) (lf 516139)) (node (lf 778271) (lf 1130538755930636302) (lf 778271) (lf 778271)) (node (lf 3178801) (lf 127552744914956) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 140747555078166) (lf 11074183301)) (node (lf 99517145063557) (lf 7084333429808762830864) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 864785692092792876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 1130511269750145062) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 107212585173016) (lf 17181769832) (lf 24740957921293)) (node (lf 11745452171) (lf 7084360455804573614104) (lf 11745452171) (lf 11745452171)) (node (lf 13758931085) (lf 12885590080) (lf 13758931085) (lf 13758931085)) (node (lf 2007157) (lf 1098987171132375110) (lf 2007157) (lf 2007157))) (node (node (lf 1225005488064806924) (lf 13087637548) (lf 140749836845104) (lf 1225005488064806924)) (node (lf 31339638464533) (lf 10469670940) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441666201) (lf 1071941932593037320) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293449) (lf 6125057697579801018376) (lf 3293449) (lf 3293449))) (node (node (lf 1261038683667218452) (lf 109958679560259) (lf 140753998905462) (lf 1261038683667218452)) (node (lf 1400987) (lf 963857187447930910) (lf 1400987) (lf 1400987)) (node (lf 15101305049) (lf 1071941933398343700) (lf 15101305049) (lf 15101305049)) (node (lf 3522881) (lf 7305586271203111387150) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 107214463729699) (lf 107763280150566) (lf 10134560903)) (node (lf 96218610196615) (lf 123154966773776) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 810743596075876398) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 107762541953072) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 900827138327379996) (lf 828752495148138532) (lf 112709673787525)) (node (lf 1062952877763674252) (lf 900803493995544600) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679561) (lf 15033303136) (lf 1679561) (lf 1679561)) (node (lf 974935) (lf 1108013062084804712) (lf 974935) (lf 974935))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 140753863868464) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 918820093407363100) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 828747552983023628) (lf 1810587) (lf 1810587)) (node (lf 3211543) (lf 140746615554056) (lf 3211543) (lf 3211543))) (node (node (lf 972878684850667656) (lf 13087146068) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559213) (lf 783718699776720936) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 11006148635) (lf 1892547) (lf 1892547)) (node (lf 3293515) (lf 7305658328797149446158) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 107762072190996) (lf 1138823)) (node (lf 1302559) (lf 702640714223419408) (lf 1302559) (lf 1302559)) (node (lf 1441187619047669808) (lf 918826688598081576) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443580645) (lf 15838961772) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432583) (lf 79170474893328) (lf 14497022008) (lf 84122371432583)) (node (lf 57727649128485) (lf 6346391613663047041048) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906181) (lf 7896125293534955274286) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307430383788) (lf 1071957876786708536) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 81604190059559036492267526) (lf 878307491057238046) (lf 828753594659766310) (lf 81604190059559036492267526)) (node (lf 35737416622125) (lf 92369446043676) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308434414017740820) (lf 963882477960216652) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208914457788476) (lf 6124958618387998687240) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 810733705035423890) (lf 98963563118627) (lf 8707908145663846449220) (lf 810733705035423890)) (node (lf 106115288703145) (lf 95668115193886) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241755165) (lf 85221681004558) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 1153052355618258952) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3211631) (lf 1044953870738718740) (lf 2483134469)) (node (lf 1400995) (lf 8264898028930557345808) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 7527082324569524437036) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 1130512369127571492) (lf 7986798663) (lf 7986798663))) (node (node (lf 7379454317793297612932) (lf 10939990040) (lf 134153707094086) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 7895981166252251250712) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 900818887158333492) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171696) (lf 1130537660042870852) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 96217938911367) (lf 11275624488) (lf 8781541983078813581350) (lf 96217938911367)) (node (lf 62126769446953) (lf 783712104586002460) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116164807) (lf 137997836484616) (lf 135804116164807) (lf 135804116164807)) (node (lf 3260675) (lf 91268592222216) (lf 3260675) (lf 3260675))) (node (node (lf 118208171532435) (lf 900827140743299136) (lf 1153052359779008582) (lf 118208171532435)) (node (lf 1564861) (lf 10603888670) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 16845537300) (lf 1827031) (lf 1827031)) (node (lf 3195187) (lf 135249326424076) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3416479) (lf 11006246948) (lf 1105927)) (node (lf 125906229436549) (lf 8264925050528321617936) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504451858498) (lf 7527172396562072010796) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129453998121) (lf 138003206160422) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42333143932933) (lf 756694358065217564) (lf 135255903092846) (lf 42333143932933)) (node (lf 59926672416805) (lf 810731503327019032) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 112163608428616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958517) (lf 127557845606504) (lf 958517) (lf 958517))) (node (node (lf 9731956877) (lf 918828887084204067) (lf 118760543928368) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 7379562406379015110684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008925627905540248) (lf 140747891343368) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244301) (lf 8781388844198808289288) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462613) (lf 112155823800387) (lf 1153052362329145452) (lf 101715094462613)) (node (lf 1548349) (lf 6420241649148895789096) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 738675561106538518) (lf 843877) (lf 843877)) (node (lf 3227973) (lf 107761669537806) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 702640711203520528) (lf 129753513033766) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 864770300809052176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477220814650114056) (lf 112161863598126) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9224444023324234301610) (lf 16846094384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 89620667334684) (lf 140748494602276) (lf 95118293049477)) (node (lf 26941189316623) (lf 918817894384107544) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646737) (lf 918839882737614912) (lf 1646737) (lf 1646737)) (node (lf 16577872086) (lf 1130534364192292972) (lf 16577872086) (lf 16577872086))) (node (node (lf 46731190509587) (lf 918841538044854318) (lf 1153030368606601272) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 8265105201110486532124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 118757658820620) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 1153029265873731592) (lf 3424537) (lf 3424537))) (node (node (lf 1286299) (lf 6346364587667236257808) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 98967321215016) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 16845684774) (lf 1925283) (lf 1925283)) (node (lf 3457357) (lf 1107963581577953294) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 129752305074196) (lf 1204363)) (node (lf 105014031999119) (lf 86871082516496) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304824) (lf 963862686750916648) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 16846323828) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370119) (lf 79172353941520) (lf 134152767569976) (lf 110511187370119)) (node (lf 31339370061833) (lf 7084261376612771282968) (lf 31339370061833) (lf 31339370061833)) (node (lf 14564270217) (lf 95665028497454) (lf 14564270217) (lf 14564270217)) (node (lf 7584210991) (lf 140749837656120) (lf 7584210991) (lf 7584210991))) (node (node (lf 87420906365067) (lf 89620801552414) (lf 140748628820006) (lf 87420906365067)) (node (lf 26941189333009) (lf 6420241642551826022428) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248672326) (lf 698134917183275016) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 210014103650366) (lf 8781289765007005958152) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1237015) (lf 688195) (lf 1153052359644790852) (lf 1237015)) (node (lf 105565532881064) (lf 8264925058224903012382) (lf 105565532881064) (lf 105565532881064)) (node (lf 14832738461) (lf 1130512367651176462) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 81373255860236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 1153055654958497812) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 94567664025616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 105564659515436) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 1062939682415673380) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 900827138058944536) (lf 15839461484) (lf 1006739467)) (node (lf 1044928033423917192) (lf 95667712540696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59929625468941) (lf 918833287546896436) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986913395) (lf 118760544624710) (lf 7986913395) (lf 7986913395))) (node (node (lf 6420178585566483398790) (lf 918826693899681832) (lf 1108004266729979942) (lf 6420178585566483398790)) (node (lf 91882494649641645491191848) (lf 7527082315773431414812) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076798002144061571270) (lf 891797947497889800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 108860778528776) (lf 3449251) (lf 3449251))) (node (node (lf 963857191877664914) (lf 105564055928896) (lf 1099005866923688040) (lf 963857191877664914)) (node (lf 2056381) (lf 7527136360068471586846) (lf 2056381) (lf 2056381)) (node (lf 193520556818524) (lf 85222083657748) (lf 193520556818524) (lf 193520556818524)) (node (lf 3391803) (lf 1153011673955860492) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 14496858148) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 810727103401459728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504384708614) (lf 8265060173910305767468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108474212521) (lf 1071947981182058534) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86321394720907) (lf 783712101566103580) (lf 17181884534) (lf 86321394720907)) (node (lf 90673421238059478307651596) (lf 10201235480) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1827015) (lf 13690896460) (lf 1827015) (lf 1827015)) (node (lf 16443654372) (lf 138004682965102) (lf 16443654372) (lf 16443654372))) (node (node (lf 1204243) (lf 94563637682220) (lf 129756868476976) (lf 1204243)) (node (lf 101716973740181) (lf 8265006121918684200988) (lf 101716973740181) (lf 101716973740181)) (node (lf 778323) (lf 1130484879725854732) (lf 778323) (lf 778323)) (node (lf 3244303) (lf 7231871349203642138632) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007063) (lf 1008918479804039244) (lf 119309428007063) (lf 119309428007063)) (node (lf 532541) (lf 7527046293573482151976) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 882790749182656534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 129751902421006) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 774708755769425936) (lf 12348489776) (lf 13356032135)) (node (lf 26940786663461) (lf 918813496337596432) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 11677859886) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722662957) (lf 138004547862576) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 6346382602072256233604) (lf 1008892084880957468) (lf 972886382169604132) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 1008889886931681304) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101173905) (lf 1008911876090396736) (lf 15101173905) (lf 15101173905)) (node (lf 7986913385) (lf 1130537662861443182) (lf 7986913385) (lf 7986913385))) (node (node (lf 29139004465157) (lf 12080930868) (lf 1108004267937939512) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 6420223629252828135454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 1062934733606715404) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 9002902895471056437256) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 7084234350616960499728) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 11274977320) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 16845832248) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 972886380693209102) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 1071975468100337678) (lf 90119)) (node (lf 85837127663780156267462668) (lf 6346382602065745772560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 7527136365566029725736) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 13288824902) (lf 7852630117) (lf 7852630117))) (node (node (lf 40134926016521) (lf 864780748316999696) (lf 15838576688) (lf 40134926016521)) (node (lf 26940786663433) (lf 6420169582758764707864) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512009) (lf 8265006131814288850990) (lf 13490512009) (lf 13490512009)) (node (lf 110016382146554406048989228) (lf 17181925424) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046286980976582788) (lf 774708756708950046) (lf 1153030367264423972) (lf 7527046286980976582788)) (node (lf 855780147877691534) (lf 7526983236581629083676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 918844280784126024) (lf 16309182611) (lf 16309182611)) (node (lf 206716105818168) (lf 140754334679156) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 99516339626131) (lf 98961684070435) (lf 972886384317087812) (lf 99516339626131)) (node (lf 3825639465) (lf 6420241643651337650206) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 698139315632504846) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 1071975467697684488) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 972868788909555732) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 6346436645261274316816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441906360) (lf 7379481350381815316524) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892455) (lf 2097403) (lf 1892455) (lf 1892455))) (node (node (lf 92919001391241) (lf 878288798956634136) (lf 127556503011396) (lf 92919001391241)) (node (lf 92919941079177) (lf 92369177608216) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181279307) (lf 123157382692916) (lf 7181279307) (lf 7181279307)) (node (lf 131407344877742) (lf 138003206406212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9731956871) (lf 1008893184392585246) (lf 972885282792177702) (lf 9731956871)) (node (lf 35737416605737) (lf 774704905331245084) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415315) (lf 1130484879457419272) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248813248) (lf 6124985639985762959368) (lf 17248813248) (lf 17248813248))) (node (node (lf 84023517438318590189256710) (lf 15033983072) (lf 1098997069622706246) (lf 84023517438318590189256710)) (node (lf 499755) (lf 810734799982854174) (lf 499755) (lf 499755)) (node (lf 6510338079) (lf 1062934733740933134) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 107761535320076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 135249997512726) (lf 10000375941)) (node (lf 99517413531813) (lf 8264916043329066860560) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 123156845821996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 137999849750566) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 1008889885857701912) (lf 129757942218856) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 8264925054926368129048) (lf 11745468587) (lf 11745468587)) (node (lf 13758980293) (lf 1008905280094470196) (lf 13758980293) (lf 13758980293)) (node (lf 16577880243) (lf 1130533262130511942) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 810742501865848876) (lf 1153052357631524902) (lf 26939175837705)) (node (lf 16308920467) (lf 105563585773596) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 1130531058946473992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 134149546344456) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301653) (lf 109964249694280) (lf 140753462034542) (lf 31337759301653)) (node (lf 1466539) (lf 918821191039942686) (lf 1466539) (lf 1466539)) (node (lf 23623114844) (lf 1044920335634071572) (lf 23623114844) (lf 23623114844)) (node (lf 3440961) (lf 140746883989516) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764917767) (lf 3473791) (lf 17181212708) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 112159850332176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1008900882047959084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541313192) (lf 140754334040102) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112711552835723) (lf 13087506460) (lf 8560036937906308562980) (lf 112711552835723)) (node (lf 846771849111306380) (lf 864774696976515096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040648847) (lf 917588) (lf 16040648847) (lf 16040648847)) (node (lf 2023543) (lf 1071984265065775208) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 107213927350316) (lf 140753058463792) (lf 14161191059)) (node (lf 101716973625493) (lf 918820091528314908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 1130494775330652172) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 118756382998536) (lf 3457297) (lf 3457297))) (node (node (lf 828746454143238280) (lf 123151745450051) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499757) (lf 7084333443002902364200) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 1044920335768289302) (lf 1876131) (lf 1876131)) (node (lf 3408201) (lf 7305649321597894688782) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1153052356020912142) (lf 1204357)) (node (lf 990895282651873428) (lf 7084252365015470014480) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806208975238779568176) (lf 900812290088566824) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 2056408) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605869319544422404) (lf 918813493921603600) (lf 2097200) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 7526974227183351070744) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270277) (lf 8265042160611307880494) (lf 14564270277) (lf 14564270277)) (node (lf 1067481769849749676) (lf 138003206307896) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 25840603766799) (lf 10940039198) (lf 1153051257985663012) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 711654510547943452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509879364) (lf 1008916275210747976) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 208914994790492) (lf 5460875831733246869512) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 99516339626117) (lf 1008905283517022260) (lf 1071975471724216388) (lf 99516339626117)) (node (lf 4362543129) (lf 7527046288075924013086) (lf 4362543129) (lf 4362543129)) (node (lf 761941) (lf 738675560569667598) (lf 761941) (lf 761941)) (node (lf 3522847) (lf 9003074032256896827400) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 972885281584218132) (lf 2483101701)) (node (lf 417827) (lf 7379454313390888255504) (lf 417827) (lf 417827)) (node (lf 614467) (lf 783720900679024684) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 828752501791981604) (lf 7986864231) (lf 7986864231))) (node (node (lf 6198790635083801870468) (lf 878297595049787416) (lf 17181474884) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 94568200896536) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980235) (lf 7896071253637961613364) (lf 13758980235) (lf 13758980235)) (node (lf 62129722695729) (lf 1130533261996294212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 96217938911371) (lf 783718705078321192) (lf 1153029267886997542) (lf 96217938911371)) (node (lf 62126769446957) (lf 783712102706954268) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415303) (lf 747682759421771784) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 6124994647185017716744) (lf 3195139) (lf 3195139))) (node (node (lf 87421443301511) (lf 1597552) (lf 1153049061244076102) (lf 87421443301511)) (node (lf 516123) (lf 105563719991326) (lf 516123) (lf 516123)) (node (lf 15101321431) (lf 698140415546802196) (lf 15101321431) (lf 15101321431)) (node (lf 3211569) (lf 129751768203276) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 1108004265656238102) (lf 13221666949)) (node (lf 125906229469349) (lf 7379481334988652527632) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 7896071249239915102252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 891803996086911014) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 734173611149213724) (lf 134156257230956) (lf 42333143965709)) (node (lf 8633859947400709554314) (lf 7379508360984463310872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906611405) (lf 117660629778496) (lf 15906611405) (lf 15906611405)) (node (lf 7852679221) (lf 1130537660177088582) (lf 7852679221) (lf 7852679221))) (node (node (lf 1225005488064806920) (lf 864785697394393132) (lf 118760409694256) (lf 1225005488064806920)) (node (lf 64325255864357) (lf 117658213859356) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622395033) (lf 1130534357481406472) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326217) (lf 738665108900970504) (lf 3326217) (lf 3326217))) (node (node (lf 1261038683667218440) (lf 109964249923656) (lf 1153051262549065832) (lf 1261038683667218440)) (node (lf 2056363) (lf 1008893184392724510) (lf 2056363) (lf 2056363)) (node (lf 17248821469) (lf 1098963531162615828) (lf 17248821469) (lf 17248821469)) (node (lf 3547567) (lf 90169483231246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 123158389325859) (lf 108862791794726) (lf 11208302727)) (node (lf 127004935774343) (lf 9664593936) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259986953) (lf 8264952088618760306734) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 108862053597232) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293082253) (lf 918820090991370268) (lf 118758262046756) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 8265042148516679974936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843405) (lf 7527172407557188288576) (lf 1843405) (lf 1843405)) (node (lf 7986798679) (lf 1130538761970434152) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 13087653934) (lf 140753998102576) (lf 1220629)) (node (lf 134702859460757) (lf 963856087936303132) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827027) (lf 882790748511567884) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 1153022668803866632) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850651272) (lf 117660831318102) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559197) (lf 7895990182247599030312) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 11007123492) (lf 1892515) (lf 1892515)) (node (lf 3375437) (lf 972868788506902542) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 108861583835156) (lf 1204359)) (node (lf 10551960965571011592206) (lf 6198817656675055681552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187618913452080) (lf 8265060171711282511912) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241477) (lf 16846258284) (lf 15638241477) (lf 15638241477))) (node (node (lf 92918464454791) (lf 1008885487811190800) (lf 127555697705016) (lf 92918464454791)) (node (lf 31338833158153) (lf 6420178589958019465240) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 8265060175009817395246) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 1130534360702631992) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 900827138461597726) (lf 118758396264486) (lf 9961448974183116652550)) (node (lf 26941189365777) (lf 7527028272577902870556) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544308438262509764628) (lf 1008918474234003532) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1711431637323710524) (lf 7305550239107557474312) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 810731505810817156) (lf 12885450816) (lf 9003056050843736145988) (lf 810731505810817156)) (node (lf 106115288703129) (lf 7084333437505344225310) (lf 106115288703129) (lf 106115288703129)) (node (lf 761885) (lf 1130504671069667342) (lf 761885) (lf 761885)) (node (lf 3260709) (lf 1153055654153191432) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 1062968269248233492) (lf 4630618117)) (node (lf 1466531) (lf 756683909751963664) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 810742496564248620) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 118758262923300) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379454317793767399558) (lf 10201096216) (lf 135253218738246) (lf 7379454317793767399558)) (node (lf 128105521160329) (lf 8264916047727113371672) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551710789) (lf 918833285667848244) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662138928) (lf 1107993270875504708) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10671480967) (lf 13087604776) (lf 1153030367398641702) (lf 10671480967)) (node (lf 62125695639569) (lf 98966515908636) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211661586583) (lf 1130504670667014152) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 9127198728) (lf 3293443) (lf 3293443))) (node (node (lf 118208171532423) (lf 105564055699520) (lf 1153055658313941062) (lf 118208171532423)) (node (lf 1548467) (lf 117658348077086) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 738675560972320788) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 17181016076) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 101166076067876) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 783705507516235792) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664485213765386246) (lf 900814490990870572) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047028777) (lf 1044926383417786406) (lf 7047028777) (lf 7047028777))) (node (node (lf 42334217805837) (lf 774708756574732316) (lf 17181818990) (lf 42334217805837)) (node (lf 59926672416781) (lf 105563317338136) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663175) (lf 117661166649416) (lf 1663175) (lf 1663175)) (node (lf 7852564533) (lf 138004280311912) (lf 7852564533) (lf 7852564533))) (node (node (lf 9731956873) (lf 918828892922937388) (lf 1062958370958917680) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 7527136358968959959068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159866572952) (lf 140754333794312) (lf 123159866572952) (lf 123159866572952)) (node (lf 3293453) (lf 9002749773083725561864) (lf 3293453) (lf 3293453))) (node (node (lf 119307280507029) (lf 112163272949836) (lf 1153055660864077932) (lf 119307280507029)) (node (lf 4362575925) (lf 6641602578033813061672) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 1130494776001740822) (lf 876645) (lf 876645)) (node (lf 3260741) (lf 108861181181966) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 878287698908119056) (lf 130853024677926) (lf 13355835527)) (node (lf 1035920284480454790) (lf 7527172381168909221904) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1477237857281687560) (lf 11677630510) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1941613) (lf 127553751547952) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 85767544659996) (lf 8560118002699601379364) (lf 112710479093893)) (node (lf 61026184060967) (lf 963853888913047576) (lf 61026184060967) (lf 61026184060967)) (node (lf 1843345) (lf 7896125303430559924288) (lf 1843345) (lf 1843345)) (node (lf 135805928259798) (lf 1099008061853302892) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 29139004497941) (lf 963877534318641198) (lf 1044953873154637880) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 963856089681149980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 138003205947404) (lf 1728715) (lf 1728715)) (node (lf 3490073) (lf 972886380290555912) (lf 3490073) (lf 3490073))) (node (node (lf 1302683) (lf 6420151563962208682000) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 7379508369780556333096) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1269808) (lf 1990851) (lf 1990851)) (node (lf 3490125) (lf 140747018207246) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 134150351650836) (lf 1335435)) (node (lf 855771350710796430) (lf 7084261372214724771856) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 1008898683024703528) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 16510050422) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432581) (lf 107212048302096) (lf 135252279214136) (lf 84122371432581)) (node (lf 57728186064937) (lf 7526983234382605828120) (lf 57728186064937) (lf 57728186064937)) (node (lf 15638012041) (lf 1008901981559586862) (lf 15638012041) (lf 15638012041)) (node (lf 7449927727) (lf 140754334187576) (lf 7449927727) (lf 7449927727))) (node (node (lf 96216999387275) (lf 86867056287774) (lf 972878685722312742) (lf 96216999387275)) (node (lf 62125695688745) (lf 94568469331996) (lf 62125695688745) (lf 62125695688745)) (node (lf 12617996332616565440534) (lf 1130480481410842632) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105568) (lf 9002650693891923230728) (lf 2105568) (lf 2105568))) (node (node (lf 17044108140563) (lf 14362632278) (lf 1153055658179723332) (lf 17044108140563)) (node (lf 105565532881048) (lf 783713204097630238) (lf 105565532881048) (lf 105565532881048)) (node (lf 123160135041180) (lf 118757658837006) (lf 123160135041180) (lf 123160135041180)) (node (lf 3211559) (lf 972858892767887372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 10066722838) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 7084324422609508073488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55530505183301) (lf 109962706092076) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257863) (lf 1071946881670430756) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 918817891967852568) (lf 15973679214) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 7084333434206809341976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285601153092) (lf 963869282075836468) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986896979) (lf 138003206422598) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187857) (lf 1008913530189774888) (lf 9003056034351061729318) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 810733700471226396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191327264458147414166) (lf 1130512367248523272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 14496628744) (lf 3482023) (lf 3482023))) (node (node (lf 963853893275631750) (lf 105560633008192) (lf 1108013066178445416) (lf 963853893275631750)) (node (lf 1564851) (lf 864777995511398430) (lf 1564851) (lf 1564851)) (node (lf 193520556818524) (lf 882790749048438804) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522875) (lf 1153012773467504652) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 127554355527716) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 8264952072126085890064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 918828889500385324) (lf 14430052551) (lf 14430052551)) (node (lf 128108541542600) (lf 1130534359494672422) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95117487743115) (lf 878297595318222876) (lf 747687701318516772) (lf 95117487743115)) (node (lf 90673421238057828838834188) (lf 117657945423896) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1958087) (lf 117661435084876) (lf 1958087) (lf 1958087)) (node (lf 134706416615604) (lf 138005085618292) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1543675923) (lf 107213927120940) (lf 130856380121136) (lf 1543675923)) (node (lf 134702591025331) (lf 864776897878818844) (lf 134702591025331) (lf 134702591025331)) (node (lf 778315) (lf 698140415009931276) (lf 778315) (lf 778315)) (node (lf 3326223) (lf 7305658325498614562824) (lf 3326223) (lf 3326223))) (node (node (lf 101715094446217) (lf 112161125695564) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 7895981175048344272936) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1130511268676403222) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 130851414065166) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 878296495001272336) (lf 13153894448) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 79172354080784) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 7379562416274619760686) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194637) (lf 130852286480432) (lf 7584194637) (lf 7584194637))) (node (node (lf 7526974222789667537028) (lf 89620667564060) (lf 8707755005684329529380) (lf 7526974222789667537028)) (node (lf 91277957943850287122169870) (lf 6346391615862070296604) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123158994157712) (lf 105560633147456) (lf 123158994157712) (lf 123158994157712)) (node (lf 7986913337) (lf 1130538762373087342) (lf 7986913337) (lf 7986913337))) (node (node (lf 46732801187861) (lf 13087703092) (lf 140751985377336) (lf 46732801187861)) (node (lf 1515577) (lf 92369580261406) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 1071941932861472780) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 9076689871766028861448) (lf 3473693) (lf 3473693))) (node (node (lf 10478020865789331144716) (lf 684626313834856464) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228243487) (lf 117659019165736) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 13153894427) (lf 7315726437) (lf 7315726437)) (node (lf 3473749) (lf 8707754993589701623822) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 140751985033230) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 6420169578360718196752) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819226783) (lf 864783493069537320) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 16845946950) (lf 7315693637) (lf 7315693637))) (node (node (lf 79790579942186610048679940) (lf 900809545336029200) (lf 15972810800) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 85772107743256) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906183) (lf 864786793483468846) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307900154029) (lf 882806692436803640) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 878297595452440606) (lf 1062968270321975332) (lf 1171471)) (node (lf 1071961176664260774) (lf 711654508668895260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089988771729391762) (lf 918844282663174216) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 206715971502136) (lf 140754334695542) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 86321931657349) (lf 98966985932852) (lf 1153030369411907652) (lf 86321931657349)) (node (lf 3825639449) (lf 6641602572536254922782) (lf 3825639449) (lf 3825639449)) (node (lf 794717) (lf 698140415144149006) (lf 794717) (lf 794717)) (node (lf 3440927) (lf 140751984984072) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3342697) (lf 118757188304916) (lf 1089541)) (node (lf 303139) (lf 6420223621556246741008) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 7527055302971760164908) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 747687708499165220) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 774708756306296856) (lf 129755526299716) (lf 110511187435657)) (node (lf 128104447402149) (lf 756688305919426584) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996939) (lf 12080513076) (lf 5167996939) (lf 5167996939)) (node (lf 62129856946281) (lf 1044942876092203076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938927759) (lf 107212987826206) (lf 8707745999584586399782) (lf 96217938927759)) (node (lf 26941055115281) (lf 6641611578635998052380) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311441748119) (lf 1130485978969063432) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248813248) (lf 7305577260705321746440) (lf 17248813248) (lf 17248813248))) (node (node (lf 10256777027746147745798) (lf 917539) (lf 1108004268877463622) (lf 10256777027746147745798)) (node (lf 499739) (lf 7896017198347805163550) (lf 499739) (lf 499739)) (node (lf 778327) (lf 1071941932995690510) (lf 778327) (lf 778327)) (node (lf 3457325) (lf 108861046964236) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 17181098006) (lf 11074117765)) (node (lf 95119098552453) (lf 774698308261478416) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878649893058) (lf 11543642156) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781959) (lf 1130504672680280102) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 1008913529116033048) (lf 134155988795496) (lf 1155085)) (node (lf 11611234443) (lf 783709905562746904) (lf 11611234443) (lf 11611234443)) (node (lf 14832738501) (lf 109964048269376) (lf 14832738501) (lf 14832738501)) (node (lf 16309182643) (lf 1071965573368102982) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035244958226898321416) (lf 810742495423397932) (lf 1153055656166457382) (lf 10035244958226898321416)) (node (lf 1089970077883973778) (lf 109961632350236) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123709622509769) (lf 1062934733338279944) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227913) (lf 135249057988616) (lf 3227913) (lf 3227913))) (node (node (lf 31337759301641) (lf 963880284506996808) (lf 1108019663248212084) (lf 31337759301641)) (node (lf 1466523) (lf 7896125284738862252062) (lf 1466523) (lf 1466523)) (node (lf 15101321433) (lf 1130531059751780372) (lf 15101321433) (lf 15101321433)) (node (lf 3473729) (lf 1062968268711362572) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 11140464678) (lf 4765048839)) (node (lf 10847144904496058220550) (lf 9664364560) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 98967723868206) (lf 1646665) (lf 1646665)) (node (lf 128108407095464) (lf 101165472088112) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 86321394720901) (lf 864780749122306076) (lf 9002758795676143108132) (lf 86321394720901)) (node (lf 1062952877763674276) (lf 8265006119719660945432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845455) (lf 123159664394326) (lf 16040845455) (lf 16040845455)) (node (lf 974963) (lf 1130534363923857512) (lf 974963) (lf 974963))) (node (node (lf 12013723795) (lf 810743601377476654) (lf 140753326932016) (lf 12013723795)) (node (lf 134702591025317) (lf 7896125283639350624284) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 85221546786828) (lf 1810635) (lf 1810635)) (node (lf 3490065) (lf 1062924286098276360) (lf 3490065) (lf 3490065))) (node (node (lf 972861642219094152) (lf 123158389325908) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499741) (lf 7379481348182792060968) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 1130531059885998102) (lf 1925351) (lf 1925351)) (node (lf 3424585) (lf 1153011674090078222) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1153056754067488782) (lf 1335429)) (node (lf 990895282651873420) (lf 7379400270195359711248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 8265042157312772997160) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 15570526312) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869320014209030) (lf 918841536031588368) (lf 107764488110136) (lf 79791760605869320014209030)) (node (lf 31339370061861) (lf 7895909108658213191704) (lf 31339370061861) (lf 31339370061861)) (node (lf 15638012101) (lf 900815590502498350) (lf 15638012101) (lf 15638012101)) (node (lf 130307833036972) (lf 1044936279022436408) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 25840603750411) (lf 13087522846) (lf 1153052357497307172) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 6420223628153316507676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200348022960848916) (lf 963882476215369804) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 208914994790460) (lf 78074452492296) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6641530511650192507012) (lf 1008905279020490804) (lf 1098997069488488516) (lf 6641530511650192507012)) (node (lf 3825541145) (lf 8264916051025648255006) (lf 3825541145) (lf 3825541145)) (node (lf 6241820701) (lf 747682759824424974) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 1153051256106614792) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 972886381095862292) (lf 4630585349)) (node (lf 1351843) (lf 7527028265980833103888) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 98967589650476) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 882795697320525860) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379382255801213173892) (lf 810737553325326360) (lf 14497136710) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 7084324427007554584600) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663115) (lf 8265006135112823734324) (lf 1663115) (lf 1663115)) (node (lf 1657386792662171752) (lf 1071964473856475204) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10671480971) (lf 810740302842593320) (lf 972886382303821862) (lf 10671480971)) (node (lf 62125695672337) (lf 7895990175650529263644) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 1130494775062216712) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 7305586267904576503816) (lf 3219847) (lf 3219847))) (node (node (lf 118208171548823) (lf 900825489529700416) (lf 9003074066341757288518) (lf 118208171548823)) (node (lf 417835) (lf 109961766567966) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 9932333076) (lf 1843423) (lf 1843423)) (node (lf 3244337) (lf 130851279847436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 140751985098774) (lf 13221798021)) (node (lf 99517413499013) (lf 7527055287578597376016) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 8265006130714777223212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584161865) (lf 1130512369261789222) (lf 7584161865) (lf 7584161865))) (node (node (lf 42334217707533) (lf 711654507528044572) (lf 135255768875116) (lf 42334217707533)) (node (lf 1417261) (lf 810731501447970840) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 123158187999296) (lf 15906480269) (lf 15906480269)) (node (lf 958565) (lf 1130538759688732742) (lf 958565) (lf 958565))) (node (node (lf 1225005488064790536) (lf 900814488306475052) (lf 1062957271447273520) (lf 1225005488064790536)) (node (lf 64325255864341) (lf 123155772080156) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866687640) (lf 1130537656016338952) (lf 123159866687640) (lf 123159866687640)) (node (lf 3178765) (lf 7305649318299359805448) (lf 3178765) (lf 3178765))) (node (node (lf 1261038683667202056) (lf 112155823800355) (lf 1153055660595642472) (lf 1261038683667202056)) (node (lf 2056347) (lf 86868935475230) (lf 2056347) (lf 2056347)) (node (lf 17248821465) (lf 140754333892628) (lf 17248821465) (lf 17248821465)) (node (lf 3178821) (lf 91268994875406) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 734170311808974864) (lf 14496874534) (lf 13355786375)) (node (lf 783718705347707014) (lf 7379562399781945344016) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 57729259970569) (lf 105564793733166) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 138001997414448) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479126669) (lf 918841536836894748) (lf 1044925280483147812) (lf 112710479126669)) (node (lf 1062952877763625100) (lf 7896125281440327368728) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679505) (lf 7896107289032050409536) (lf 1679505) (lf 1679505)) (node (lf 135805928259798) (lf 140754334580840) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 15944596496403) (lf 864786796906020910) (lf 1153029269094957112) (lf 15944596496403)) (node (lf 134702322458773) (lf 1008892084881096732) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 891797947766325260) (lf 1827019) (lf 1827019)) (node (lf 3375385) (lf 972885280778911752) (lf 3375385) (lf 3375385))) (node (node (lf 237595) (lf 5756068777307456864272) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 8264925063722461151272) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 16845668388) (lf 1990891) (lf 1990891)) (node (lf 3391821) (lf 1153012773601722382) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 14496727060) (lf 1335431)) (node (lf 10551960982613777399830) (lf 6346391609265000529936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744825) (lf 1008898681950863400) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 15973179502) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499207) (lf 1008913528579162128) (lf 129754720993336) (lf 110510650499207)) (node (lf 57728185999397) (lf 6641539518842936737816) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 918829989012013102) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211051) (lf 1130537659237564472) (lf 7584211051) (lf 7584211051))) (node (node (lf 9961448981879765196810) (lf 918821190502998046) (lf 1044926379994775590) (lf 9961448981879765196810)) (node (lf 62125695688749) (lf 756690504942682140) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 117655261069396) (lf 1761367) (lf 1761367)) (node (lf 210014640652382) (lf 972855593964519432) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 810733704834072708) (lf 13423370312) (lf 1153049061109858372) (lf 810733704834072708)) (node (lf 101716973658265) (lf 783713202218582046) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101305037) (lf 882790748645785614) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 1153056753664835592) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1098997066267262996) (lf 2483200005)) (node (lf 1351717) (lf 6420241635954756255760) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 8264952087519248678956) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1044925283906158628) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793767399556) (lf 864780748853870616) (lf 17181491270) (lf 7379454317793767399556)) (node (lf 828755251310133384) (lf 774702706307989528) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551710733) (lf 7896125296833490157620) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657386792527921200) (lf 1130538759554515012) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11745222791) (lf 864783498371137576) (lf 1071975469710950438) (lf 11745222791)) (node (lf 62126769446929) (lf 7084360458003596869660) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116164759) (lf 882790748243132424) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326211) (lf 101164197019656) (lf 3326211) (lf 3326211))) (node (node (lf 711652314142883974) (lf 105558753960000) (lf 1153056757825585222) (lf 711652314142883974)) (node (lf 1548459) (lf 123155906297886) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 747682760227078164) (lf 1826975) (lf 1826975)) (node (lf 3277113) (lf 972867688861040652) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 107763145932836) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 98965710602256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736542807803314182) (lf 918828887621337132) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807456308923179341512744) (lf 1130531060959739942) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 80999653353768227677749252) (lf 878296495806578716) (lf 135256305746036) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 109961363914776) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958091) (lf 123158724870216) (lf 1958091) (lf 1958091)) (node (lf 7852433461) (lf 138004548747372) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731940489) (lf 918841537910636588) (lf 140750776483888) (lf 9731940489)) (node (lf 93091568025198314593222676) (lf 864776895999770652) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778333) (lf 698136016963354636) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 1153011673687425032) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462601) (lf 1008918477656555596) (lf 1153055660998295662) (lf 101715094462601)) (node (lf 4362575917) (lf 7084324435803647606824) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 85222217875478) (lf 876647) (lf 876647)) (node (lf 3293509) (lf 14496677902) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 878288798419763216) (lf 135251071254566) (lf 11208417415)) (node (lf 1035923583015338118) (lf 900799095949033488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477237857281671176) (lf 117659421818926) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7315742765) (lf 138004279394352) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552835717) (lf 107212853379100) (lf 1153022670682914852) (lf 112711552835717)) (node (lf 61027123601455) (lf 1008889885857841176) (lf 61027123601455) (lf 61027123601455)) (node (lf 15101173961) (lf 8265060184905422045248) (lf 15101173961) (lf 15101173961)) (node (lf 16577773782) (lf 1130537662727225452) (lf 16577773782) (lf 16577773782))) (node (node (lf 46731190542357) (lf 95668451278894) (lf 1062968271664152632) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 1008892085954936860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 1044920335097200652) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 8707754990291166740488) (lf 3375389) (lf 3375389))) (node (node (lf 1269907) (lf 6641512492847125954576) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 810740297540993064) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 2056240) (lf 1990819) (lf 1990819)) (node (lf 3375445) (lf 1153022669206519822) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 135249863294996) (lf 1597579)) (node (lf 999886538786652302) (lf 7526983229984559317008) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 6641611587432091074604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 16846340214) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454789) (lf 734172511369134104) (lf 17181376568) (lf 92918464454789)) (node (lf 57727649128457) (lf 8264852997332330070040) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906121) (lf 105565196386356) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503521126143666995246) (lf 891820488761327684) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731956875) (lf 107212987596830) (lf 8560118003799113007142) (lf 9731956875)) (node (lf 35737416622097) (lf 7084324429206577840156) (lf 35737416622097) (lf 35737416622097)) (node (lf 12618104422856248672278) (lf 698136016694919176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105536) (lf 1152999579059339272) (lf 2105536) (lf 2105536))) (node (node (lf 17044108140551) (lf 14362894422) (lf 1044953874094161990) (lf 17044108140551)) (node (lf 101716906541208) (lf 98966650126366) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 138003205963790) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8707529812508821061644) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 14496743446) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 7379472327789397770256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336097181701) (lf 112161729380396) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638257831) (lf 1098968479434702884) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 918817891968114712) (lf 16376332404) (lf 11476770955)) (node (lf 1044936279962468488) (lf 7527055291976643887128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249052438445024641036) (lf 1008905279020630068) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577896691) (lf 1044943975603830854) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 92369916395560) (lf 1153049059096592422) (lf 9346855575561)) (node (lf 1466419) (lf 7896017197248293535772) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 118757658787848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 127552476479496) (lf 3514795) (lf 3514795))) (node (node (lf 963857191877664902) (lf 918844280247222339) (lf 140753059381352) (lf 963857191877664902)) (node (lf 1564843) (lf 8265006123018195828766) (lf 1564843) (lf 1564843)) (node (lf 193520556818524) (lf 891797948303196180) (lf 193520556818524) (lf 193520556818524)) (node (lf 3350935) (lf 118756651433996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 129753378816036) (lf 2617368583)) (node (lf 1368103) (lf 810727105280507920) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 963864884029325356) (lf 15503909063) (lf 15503909063)) (node (lf 128108541542568) (lf 1130537658029604902) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112709673787531) (lf 810737553593761820) (lf 6789149506826970382372) (lf 112709673787531)) (node (lf 103915460010125) (lf 123155503644696) (lf 103915460010125) (lf 103915460010125)) (node (lf 1630351) (lf 123158993305676) (lf 1630351) (lf 1630351)) (node (lf 16443654324) (lf 138005219836022) (lf 16443654324) (lf 16443654324))) (node (node (lf 3422740499) (lf 1008900880973791267) (lf 134154915053616) (lf 3422740499)) (node (lf 134702322573461) (lf 7527172387765978988572) (lf 134702322573461) (lf 134702322573461)) (node (lf 680011) (lf 10403020812) (lf 680011) (lf 680011)) (node (lf 3375377) (lf 972868788104249352) (lf 3375377) (lf 3375377))) (node (node (lf 119307280490633) (lf 112157702848579) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074909) (lf 8264916056523206393896) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 891797948437413910) (lf 1925349) (lf 1925349)) (node (lf 3227975) (lf 134149948997646) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 878297594512916496) (lf 13288128560) (lf 1122313)) (node (lf 22542605918217) (lf 1008885488885170192) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 7527136368864564609070) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194605) (lf 138005084799024) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046280383705464964) (lf 85769423708188) (lf 8781541981979301953572) (lf 7527046280383705464964)) (node (lf 131403384971431) (lf 6641539521041959993372) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 7986815033) (lf 140753461534830) (lf 7986815033) (lf 7986815033))) (node (node (lf 83418980840614172431630340) (lf 864790095440904244) (lf 1153051259327840312) (lf 83418980840614172431630340)) (node (lf 35737953542185) (lf 756691604454309918) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 1098963530625744908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490077) (lf 1153030365385375752) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 684626315713904656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516143) (lf 123156577386536) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 13154607172) (lf 7852597349) (lf 7852597349)) (node (lf 3424599) (lf 9076689875064563744782) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p31987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a429a6c49308994b6e11481c725b6023a9a5c2f304c94d2628b86f4a68f1efc3f191c6a57f4afc3d2534590121e8a9a1c64124664d062f786a48a5714ac293c5270afd4cfe9558820a67b0bd4132533b8d164ce62f786daa57f1efc3f184568a8710cc23f92be8a8315042b68542a66f1afc30f85f8a66b155422e854ea667187c96051f7886247da998c6330a3211623a5c8090e954cbe0ec806b01654cb6323806f08c94cae01e815125f14ca63098662a63b08a498e5327837a06ec0068129015d4c963cf875b908a1d6a991c52f08c94c860068009036d4c7e00481b8a63b18ac0318266a63720dc3b6437b856a127c05a437786f60ed41bb53198b66117429d525980f6496298bc48f0c2a197298ac3db07ca30c20dfd0930392405a0ddc1bf002a06ea989d0d920ca0d4481046e3845e011c12a46df87f216948f546938dc6178436f468f8d26177c347531189361742987c591019e4a7434182db261b215c3d3c8430f4d4c2e311825ca61319bc3525307817a03ea111c3b9076616c41115305825e009213bc40704ed4c0e2fb8024a603177497fc5df0d49209e3df88268e571cac410423f844e00cc16b823ea5fb05840ca52fb817a04ea97cc0bd01fd1bde35f86e08de71bcc2f486f682d307d40b4857ea5ef08c43248276a5eb100c93552f3876e0efc21047bd90d20ec43e687bca5e310c430f844ea4cb101c932420f83e6083a977c4030d494bb605e80fca5d707e40f980fca5d308cc1638024a59b016c96652e7a3c60e640c752e58806106a3edc7430e571cac3ed8456a5c7005c2fc51c78c6e115e2158456888f10c4223517ba38e1c048bd52e180b2019c7bd51758dfa45d296fc3b907960b9296ec2310c8a17e296dc26725b347cc3a152d7855219140368272a5ab1b4c3688a5aa5a7022c3c8c79125a321343a247af908a1eba967c65704ca47cc41047ab90961eaa966c42b08ae022c3ed884b0e85217642e885f0fed4b2e37d8e80a5930b1418252c78da61b445fb52c58a1a4b0e42a87fb90921fea960c431092a4afe021844ca57b17e438486c30afd4aee249865ca57318e432f52b7871a334295ac38d198d4ace1fb840ca56320342df484790aa1c1439dc73b108d4abe2c3870c888310a422044538856114a956c78f2557212c3ed52a9a5524aac838827b20b94aae149828720a14aa682990830502419a953c227047d4a9603580aea54718e432e52a18ea61e4a082c16103210406080800b02094a261fb9288a53f1bac38b529d87ca1a0c38951eb8b82104428fc813102a1f22110c1f5044110962c185ba8847164433e91ea8333147c92987868327064c0068198816f10941d98422816b02dc00480b4a5370134224472f8a06137c29e472d800e1cbc39652998b821c6c94bd1e510151dce4248772a52b185422352938c2e0a9c330529184620aac13a528f8c0608fa933c14500b60154933527b886649ea946c4dd1fb94a2e2968464a5130f6c20847b7906e1eda942c43125094a1e218822f009e0092942c44f09d61132418c84b1061136e26a84db0a6a15fa941cda91b4e15fa940d27d104549fe311804f08951f5e40487d6a4fb21343c8527b8a5e1204232527982c60f423ccc52d0de91ce639c8798818b07e40625277819a033c592478d89be137418547418f1a17043a08816a4eb1a5418552738c9209d2938c23104ed49be0b081b68eff16643bf526d89be39b2935c2c5061549a692a85c0a4cf3f4426f907ea4cb16dc0fa8139044549460f99250a4c708c43258276a4c30fb4210525f8fa61d4e4228752a49f07cc92747d582fe1f543b4c8370ed120b6422882ca4bb1afc36d525b909a1f4292cc64b04e9495e3bc880ca4ab21444064801902a2002929c73b0ffd49462cd924f87da083a926c7d710121e5a925c3eb2445476e2cd91daa4930b149095247866e0c8452652458da60f8438852438cde1a2a920c8410d6548fe3da884910a948f61628306a47718ec32e52398bba1bc2333d0b90e02424a332c6650bba199a91bc76110b148d60638675244548ce32086f09083217442f883c8e7b1cf4420520587c64812918d1e5109d48be430922d90a2486a915c3eb0835486e1ef921aa4530e6420d51e1872a4782913c0f5041d4896119823507a1488e16282eaa4431bf4849521f8df642e290ec1e706b607aa90dc5950da61c4290cd1ff081d485e39e8765029548563e1877990a61de23b3d1ff08191cfe39f8766a4270914908c3ef05c9483e099822282d305a4110488b886a10dc2bf48879116221c012520d89fe1442905c0f7049e0bb28f4d1e90d6d482619b8410a40f19fc16d52058b2a19fc3895203858a0fbc1e8520183de165410051ff90a21f0a8fec3f1031208328fdc20f04160fc40ca51f98b2a1c428fbc61f089947d63c791f390961e6a8f8c10d1fa12066434840d0f971d043e547a98e5620642ed42fd85fa20f442f87a8a3df058401251ed83ea088a15ec24b057947ae359871323d320fc428c85310a11e0e42f8782a3cf219c3c5c8150f15479642f885ca3c70e4c8f0c3e90835477e1f782e6a3bb217442f87c0a3b707cc07c877f87e6083a3b0c73f0efd10560a5877910a61d82106c1f30419104e20a83a3082547660f885a507f2085a2e2c0ab03d9170e2e285570b8519ce33983cb0afd) (ReplayFast.packedGroup 6 0x145c22d54078176050498754058c42096aa01c5630a7d50061f79222a7ff06ac0b553fd850e0bcc5f353fb8c2e09629fcc40323c54fde93e88230cad150e30a8542a7eb019c31b933ca7e74f243c753f18c46096a9f7c3eb08364fb61df82eaa7d7188c12c53e9808611229f3c04104a94f9693e82408f2b16dc11047698ed21e529f1c18907e2166c10653e1899611229efc62b051a09929eec63700ce0bd487753db86064f6632292708f5716fc399880c8cd301849ac82f90f550bfe334869e82330bfc1e841178232001408b53d78bce1a229eac4050841497e30380bb006a0b5406c925f08814b3e20292cea7a718e49e8c6110cbd4f3e1db820ea79b186c22753a580c64e929e5c403083d4f2695591c6903b19bc40e52bb8c16110a2eac85f0f3e175495d53c78c02217a9e2c2f304c94f0e15680b28e631cc408a53c180861854225530f85e64c3a9dfc63b0cc54ef61f6820ca6f3101410e50f5868605aa872c63b26f1437e87290f521be0a1c87547318eb61cc29ddc5b1043d4ee605d872ca51f01bc94753b780864ed630a9368895b12b40624e339c6238cc2bf53b3870a2e7a9d8c5b7043d4ebe39a87a2a71b4e0c30080391046496c221538580be0bcc3158264a707180432b535f80c24cc2877d0ef238d4d2e30d844aa66f036c0125331a38e18dc17990eea64f16c48f653258b32082a987c115264a0992877c7e30f4a0992872d30f21de0a0c872530f85160a7486e52db8ed2001a967c5b723d94aee41a869ea53f192c232528f8c7a1192913c5890b7d483e32486f0a40f01c499351fb85124b6a8bac1f323f5217e31592ce90a717f49c2484d87ca4c3a339c70b0ce5212e1f292068ccf199c85f484980aa4e32421c6a92705207e02c934a903b10c499b481580ce4d7a409c42b2661202637d9174900f089c94748058b4e4a7a401c615257508060f78200843307c410c47f58b36489a11ec2270479090e11382428477089c11d4241844e0902101c1ef040508160f7820483fb07bc0fe41ff83de07fa222c4290889085e0f88216842b07c410a4269845209a2130c22904c11166215845884cb08a413242638452098a3e6c407241d116e215845a8f031f343c047f3902a204a3dfc8150fe91dd640a87748e6f1efc39b475d8f7e1d723a6c7bf0e9912a640484a88e6b202439a47e190121f823aac8090ea91fbe42187f28fd3210c3f4476590861d923f3c8490fcd1ed642487b48e67214c39943b190a60ec23f5c8530fdd1ece42f87b2868321341a04751909a1d42394c84b0e51176e40f85da8f7720742ed4561900e15823d9c8030ac11cce402856089531fac25443b18f760ec21a0c7b30681001e39980068e631cc400347298e52001a39ac735000d1cde39b8006a677186499d535980c24d621bdc1e306f54d3e033934ea65b10cc9964277846209da985c22f26154b5e11892d6847f182411f51c780ce471a94dc431253548ae201922aa52b10c494a527b80f249ea949c63f25251dfe0f9877e82d707dc0b546c98e121b22166c233059909ce118827284e308c4138420983e60822105c1f3041508460f9821084bb08bc12e425b845e096a12bc22f04ad0966117825884df08c4137444988621122227c431089d11962198464868f08d41a34507886e141a12ac22f04a9087e0fa821e844b07d4112421d83ea08728fcc3e723f1112e218844aa75b01dc93948338c8e20ca948c07725214eae03d9262a4ff10c493f42ef83520092174c2e9076e0bba9d4c0bb02294b3e14392cea74f1224219852d26590d8e30d83628f4b1efc3d25385853a4e129d2c28b272d4e8e2b2853aa59f08a417a86ab259d4afe31492bea533168c94c533fa67e195a9d0c5750a894e7e118864904e149ce1189272a73b20343fcc8530ff14e6e90a840aa73308a417d8264888710a422142678452099a9cbc2290c56099a9cac13f01154e4e03b92f6a72318a422b538f8262009299ec22926791ffe28d85610ffe2124403538d8c564d2a9c5c6010c4e1aac32b5389828a022a370c6bf0c3e1b82413c74d104e195a9c3c8270e994e163568656a6fb07749be5323a5b2021a422c079264520ce21980790a72119240dc69f0bb620cc426881a90572134415475790961d5a41ac84510694e0e16a860709724d8a9c0c79b06794dfe0ef937d807e02ca9a6c69f106f1e943df883a8f7318549a6444d88620124226476d90be1ee41d847498eda20dc3a453538c7a4d4a9bdc3ef06f14d2e114828526954de635f86eea6ef18440474455885611529bac1df26e700fc057534780ce4d1c9a75259846249629b8c1d101654dbe0339351268f4d1c3d2536d87d60b929b5c61325714da6218844c8fa3115c3d5c1150eb61f7a048c7d1109a019c048479b8f561e6a9b3c63700ce4afa9b2c63f055a125c9aa535d8aea14ea1b1c43100924d721adc36306b60f429b1c66b0d094c8e31e8433090e4c8a9b0c5eb0bda00929afc42b26624d3c9a2d3450fc14d76268844aa6a718549a9528b886618ec243928aa6b718bc34f53598c5e115a9abc05b08ad09d61188274a6ab185433146e186d21b82048c7dd238d023e337868c8003023c0008090a6a711f432e534d88624d3299cd3390d114b4696887d0a6a308a431a8266a69b01349a6534f845218dc13352918c7e)) (q (ReplayFast.packedGroup 6 0x51423592cc9b9309e472c84331d86019c31b84311d5611a46e495510fc2115aaa8c0670c6e07e40fa87a3270a09946d282f11deb055409d4dc988623aac2198ec308d2193413c8e5900ce00d46a382bf028a0d941b3808b1b923bd43a2925b2575553e2be81f70ad607e41188025086210cc2f184d32aa235ec7558ec3006a553c71d825904f20a941538d471dc2051423795578c524b32aa7c4311d5600d42f1864503e60b444ab88d7019a5554770892b04f20a44330849d1a8d24ae2188eab0c1e0b4401a84331d8624ac1568d4708d6553aaaac87d08663b0c2188eab08d20a4c403895112561e5c054874b1a8e554e02d808aaaa315ac2be843109a65544aa653f7a7ee201aaa8c56b0afa10c426982d312ae19f44b2554f80b651a2aa6c5e3086610c4aa682d512ae12e47178259054e3a9c3568964aa9b07dc0f98d6d1ade3584303825904f20a8c15282a71ad6346c6bb802f08de016c35686290cae20943a5808d038207240c88d58928707dc0fc894312820092aa5c2d31ac1552611881f703f2552413c829f1a36010401285e304b155260fc81f7250e35b431382312a8e009421985e31ade096423482a526ae346aaa3c1f903ee4a1c6b680270082012c68d8d5908de4e3432b850b104a35fc3a586212a8a07246b582a304ad5516046946f00b6355caa1c4df1add08560d0821484af0d9c12b554181aa080aa9fc58724321c4aa9ec23304620c12a9dc589295554e60d981b5004954de2d181ef0b121ccaa9ac2cb061554ce94b85beaa6316d40d7821eaa5f16d40d78220aa5b1624a90552b8b125484a94d2570b81549e1938085029d54963a08218aa4747943c184012a1a086434a810709d14e862d993a109d154861f180cb040548fe2c686d90e2a4b0c9064357a47e0d5aa84c62104b90c362d9846109d10c2618683bf061153161f89508a53b1614934929c99430e0c65054978e32525c1c194c48f6b16648fe43538da60f9433f870f10aa215c3da87a706a547768ee8718aa3f03bc105551d88060c1aa8dc5872489546616183151099545e281816aaa2b100c9145513807e02c220fc3e9072a107aa88c07304dd53dea7b8854aa1f1a6ca86c4010b561c6aa85c4af018954260c48208aa0f187412c5505880647829a0c5e92681540e2c887128d871b0c28354678d8a519aa80c705292e1c6293ac10724e953fe06394fe875f43cc8b3861d04ad0d4e194823905b20ebc1a954ff82da0822a7ec0ef24a153ee161831705b553e62c8929ca9ef1fec288411f895e047aa7ac7350f7553662d394d8a9e71baca78c3fb0e3153be16294ed82560c12a59c85b2935490692086b30aba52cc41f54eb87e603b41048181030e024c05292e929a9217627f86eb0a22217438c54e381d2538aa74c24506e1539e31f865ca9cb1a6c38d54e381ba009208fc11f0189538630d9368881b1034a6fd1ff0e251efe3df84bca9bb16643bf820d008a03840c0802486ab0f841aa42718c8a09c2a6dc5990419535e1f994d6a9b31bac38c54d78b325212a6ac0ed04120bac172818729a1534e17294d18c3a096a1aac3550f6a215438854cf8ca20cd435b54cd873202640f554cb83120dd2a64c24506e5531e1f59492a98b1b5c38254c381da0822a60c5ad0a921742a5fc69b248152f62a494bb88c206c42a054b98b5e1742a5bc58d248952d609592f4a483490438d54b38fd61302a58c67f240a4c3416c548f880e523aa57c4010e3252b68f38218a95705d410054a9834233a2a53c851248952961e282e6a9471a5463d810725e9528620d949f877e0b9aa4ec58d0da21c42a4dc6d123f152669188710a92f1cec43154958ff61432a49c403084152462cc93bca913522425f548f824e4c9aa46c399016d522e39d8854a9131fbc3be48019002219a3dfc7bf10b1521e42a873b0e0d5216076820ea9071de43b854818c3651fe172947d85921a22a3dc04b04a951e62cc924ea8ef166410750498eca1e22797d0491e5e019c0328f2c9e5f41247ae80631e5d412602b805900b64122a3ac60f281951ce30b947180820962947c48b251d51be02a8143010d51b60228194a3df01c48f7546b8c6e0992a34d40d028a4b4aa33c163068d519603993daa8c700b40a292d328a551862da8220a4cf02349338000a577142c95d545f8c46123422642678c5601543a191f304cd51761a5823aa85b012ca16545b8b6a47b2a2cc4670cb91b063608346a8af01dc13a545580921122180c143259904661808118a8a7180ca0654518c46013c227544f8c5211b4016944d8c0650faa25c02925995126017808ca88f180c31386ab27ee50329cac02900aa4e52a22c48d26d1510e1519258a88314bc23d929ea87f209c045543d8c46013c9b4543b89aa14a629485230afd4f8602493e08ed31da4120543988f21132a1bc615091e1132a1ac04d23ed50ce01792cca86312cc94a542f88fa4da299ec631267950b6158861728570d9412d54298c62207aa12c34d2849509e309865ca83f18c4014813f283d50963068240a847123c33047698ed205faa10c63104c9507e17d808b283b4b64132541b89321992243c63d090e198aa0cc63f0cc5505e3258272a82b01b405954138e521d3c06c541183b24a9299fd33f08ad503e02f9406a81b00cc16892a6a81700e41a58240a813) (ReplayFast.packedGroup 6 0x255602d84df1c651a760e481c71b6a38d46e9804d108a38bc2358e308977255446e84bb04f25564148829304e618fc6a144bb92aa34a434e88dd1c2e19aca1186a90c1208fc3c9882d0d0a12ec3d78d23028a0cf417b814528460ee41e582eb148e07d45c884f518ca307e2d295248d3b25541dc83cb05d621f446e8e170d52508c2b585730afa15e433980271ac2346c3048291254e1e3c8f98d470d3a358c02c933c8d3b19ac3548d610c12009c14892a724fa208c3c78227001e00441dc83c71af635dc31f82ab1ad61a746b68429183e1ea435c85f90c2635fc1b9834d1871307e316862f1b0635bc9458d728d3b35ac6b08227001e00441dc83c7009a18546ac83710bf20d2c35c8947183e1a743d44d7b8c4e195c23693ab1add351e1dc83cb05d62f824aac9551abd309e0fc81f51de925562b5857d10fa010c26983b907960bac46e8e170d52508c0fc81f512aa309c11f8793105a1ebc4218d231dea365a691c2f902820cf2613c04303f207d471784b9184e2f6c17c809f027636324aac0430d52348c4aa8e2e9a4709e4021829304f6348c25c8ea7120a3922691c6a918b925ce0b78734925702846e581771561237646e8e16920b18fc13948dd8ad615f40fc81f7250e134c43e804107720f2c175866b0d5224144958d6d1a36181c46e8d6304e6189431f8d77053e551a46ec28511b924ae35482d51256255625c8c5c92570b543548d3712563924139863f1d4e0a7c5f0492b85ea0a145e949058d52012c02081f903ee4a1c01382790496241416a892b1a6e36f40a289551c920bd43188059067a1e6c132495584f207e40fb928705460a9c7438ea70392189c4a18853270e499a4a1c46d27563a7a495c2d503e612e43038843184e2c84619882f05ea1f5c220844502fa36dc69182a708de3712482c2790d5219ac02081f903ee4a1c6b68d1b0c0e23746b182a71aee189caa348dd85ea18c402c934d04c921f61dc83cb05d615f40fb83c10ad607e4482887d045e08dc943955d26620094269892b11ba0b54aa68d7d1ac60c1c35482f512f12376219856b0afa134c1e581f3078235ec7788eab1d86250c1838e5905ea25cc06a88dc928718bc01a8279054a0a9c6a38ee1028a11ac02d808b0d564e1c9c1492b9c260ee41e582eb0ad615f40fc81f710fa4a1c269822f004a4cc411b89050782553418395532a9521f648283b907960bac0fb83c103f239e4aa7942312aa250c18583070462009443e892b1afa1aa44b2492b886212e46ff487da84607cc46b8d7b1c760334069887d2aaa3b840aa892b0522351a4a1d42303ee07e40fa89432a96554c7788e3b05ea0be40198e591b4a08c409d8025027a17acaaa82731dc209e449555539286255425c95530afa07dc2b981f927f608c4012843309d1554e0fb81f903ea04ec2799561004a17944b1844b2aa5558621889652aa71aa4757554b928607dc0fc8d7b1afa1aa417a8d63046225940125423a846552c6bd554f9cf224141dc83cb05d615f40fb83c10ad607e42698431004a08c41838dc927f6250ca1195631af5508e16882d51c754fee9fd82f905e6396a9fdc57d0ae615ac2bc8d8f05ea4a0a6e4c1f903ea372273cc90507720f2c175857d03ee0f042b581f903ea39e46b38e7d1c524fec16b84d30862009411883071c86250c17d8d931b9313bc09d490587720f2c175857d03ee15ac0fc8dc91cf2359c9988e2905ae4fec2698431004a08c4721942304f2137411f8e6d0f1e18dc03391f304ca07d448284e309de364c086887aa84708c472185ed0bca24a414094231ce94fee71482d703ee07e44aa84b91cd610c401282310bca390c2258491091e34c415d827f12514cc66b38e7907720f2c175857d03ee07cc2b581f9045e4a1caae802509a639ac13c84330972181c01a8e6d12ae23bc065888f2662270422080a90fb234c43a69552a66311a42358e75056634c26e4c3b907960bac2be81f7078215ac0fc954f1b92138c18293fb2ac208bc943955d004a134c21995651ac6355c6b68d6f00be4cc4234846b1aee0acc68d556585aa55944a1556187820ee41e582eb2a9e138c1828dc90afa07dc2b581f92ac60b54ab08943004a10c4269956592aa12e472482f31b2d558e6b18d571ac20bcc1698942aac30f041dc83cb05d6553c27183051b920b544a195612ac613bc43d832312c5558e0f982d511aa17944aa84b9019a21ec279844b12c61ab4753556185aa250c2f685e512c60c8c43d955f89e619729fdd54f03ee07e49fd82d512860c744b28963004955760fb81f92ab94fee13c8d6304f60a1c6b093fb1aed557612c822f0bc60092aadc3f9081d25560fb81f912aa255c0125559aab209ec1488d2caab3389c1428d2aaaa3554414982871c4d554671b827b1ca937261dc83cb05d6553c0fb81f91cb23724012822f1c7609ecaa88eab09ba3b0c31b8d7b045e38ec168892903e6235401985e52ab2255422580cd08ce21ec96680a91a8d55666bd822f1c760b4427784e310f605046d255519cb208bc71d827b1af651d43c791f32aa2137476155518c6e019caa84dc987720f2c175954f1cb235ec21884331d563b0c01a863700ce372471d82d10c1e09ec953878f23e655469e284e31b49372672c84331d8618dc2188eab006a178c12c825d04f2372477082b31a8e))) (q (q (ReplayFast.packedGroup 6 0x7cc590803f00820ee41e380a1056a2ac41b8817518651a760138d1b0086010401f8d6d2846358434e8d770d7218e424e94268d7335646b08d6d07720f1c6e5469d8c0e1ab4149880724fa208c26e8d6f08d218a432b46739abe12ec43e8027028a19cc34e86b90f5a138c6d047ad80b61ab42fe829f08da18a4a1f46b980b610ac0a282d5004e02ec3d686b91d4e013c0268e371b8a089c148823f0f1e1e4c3cb87290ea61d2c06b816f010d1ae60a2846b0d711eb635685fd053e11b4314882727291a7601384dd028a0b5475f86ad053e1a743ce87ad067a0bc42718d99270a4f64726469d8bfa15f40fb85730ad615e40fc925b24fa08fc71992871d3e12e423784408ce719cc1488609281a1e5c3a584bb10fa009c26e869d28d24e5402d84e31b311a761dc869d05221824a06878f23e618e416a83cb05d61ec423587d7262e3a8a3ebc6390fae200c75847d780b60a4431c87d728360aac4018e490c6e4f142718d968faf15ac1dc82370afa0f1c1b987d7069a20bc619880309a51f5e4018e868f630a44304940d0f2e1f5c0138ecb1d76200c74f84b90da2111234ec2910c1250343c987530c72051416a80270c261a7406c800528b251a234ec0270d3a123ca1846f78c724c5a34ec4b90c26182431c865d0522119c241946900b63a7a339c4bb028a0b5443e802707720f2c175857d03ee15ac0fc86730d3a09e43d892870096185c12582b109a624ac61f84b91d0e39246de81c900b2021c3a191f326a21bdc75a495382fa315a495c56b0afa134c0f9892b18662c8462b86d902fa3732495c4b91d0e3ac46de834f105f19f461c47b185aa009c1dc83cb05d6389c02c882f1c7e1ec431c857d0ad624ac98b84d292571b4462b482f84f2051430987b10c724c5c32e8e2f08ce181c22092d101151ec631c87b08d3b19cc0a282d500fe12ec1dc83cb05d61a74aac8a250c7215f42b58be10cfa2f6c26984f926a91a7649584ba8ce712ec43e83b907960bac339869d105e24ae30b92b8905f18e413982f105360df40a282d507720f1c6a3874726d61ebc1b9833907062f5234ec673097618e40a282d510fa009c15384e31b1a02ec34e87450ea203643d8c4b9262e38ba34ec0550536009c045869d28dd19ce33982a7055638b2339c4bb0c7219cc30b865e8d7312e492f4673a83638d225dc87d001e00441dc83cb05d615f42b983c10ad60f1c2bc867309760c1c3d8827912560a4414f829b12a61ae471e8ee5105e3a4a4a9c3c70af235846bb8d6b105f185c31f92731c811ae62b5857d10fa15cc2bc867307960f0425d83070f6209e44958291053e0a6c4aa84d30616009c007801107720bac0a286b9105e12e46bd482f85aa04ac52046b98d723a9c3038843097211ac414c82f0fae110235cc62f08560b54335863f1b6a38b474386170c0e210c25c85f91052254c35c87a89b6b18fc1e38579252249cc6da86171c8317e412b86c89b6b15cc22885790a8a38bc6e98e410972146462c4955801e00441e38579009e396471b492b8f6209e41e583c109760c1c2b585730afa15e4339887d001e00441e3892b1b6a10e44aa82931a86396631f861524e617e4364848f265136d64958d1b0976385c354866b05e234dc421882910624d6c6da492b87960f0425d830b025621f402187b11c2e24ac4aa8293051e3a9c743837b1d4524ae1e583c1097621f402094230ad615f401f86a90cd61ec418382f107720bac2b9857912563584421882910621a7c317878d1c6524ae354827907720f1c149892b097235dc6ac849d0c7e4ca46e5cd7f06f2142c1a88c349257181c3358685105220c434f862504e91ec625d887d004e1ec4495895505a61824953878f1062372c6a580431d5d372e17883cb078219ac354869f0c5e36d4021878d1d3d36d61e583c10f1a34ea495c3b907960bac17883c1061615f42b5843909a624ac6da866b0d5236dc68d884310521e34418935b1a7536de0208dec9b6b352c0208e3c9257181c01381f305a64a9c3c787930f2e20c441687d71b6a35f46a584b9007e2c845ed892b088936d633586a90d3e210c31795429b4b49f43d6495592aa013c0218d2a92ab34dc0208e2e8f630f2c1e084bb060e0c2c178887d004e1ec4a1189550c124a9c3c7879310621ebc6d2833d0d5a1aa47728d7d0c7e137c763805b28d211ac76c88031d5d36961e583c105e205146be878d0cd61aa434f862f1add1ec61e583c109760c1c18582f110fa0ee4175857d03ee15ac0fc928709a61ec40a28d7d1b961e3433586a91ade18bc02d869f08ae1f8441c47b1809607e40fb928705e2009c0fa8da51b6a1aa46db8dcb05aa0cf43d687b110561d2c42180871b7a07040e18e3ba642376a6e5cd6d08d6550a6dbc6a903f207dc943808b0e8a1d0c3a3925b25561ebc19e82d51ada356430392bb1ae635fcaa48d77054e18fc24c93289b6b35f475782d5097230fa6d2c1f903ee4a1c02d95431b4a137c7634da58d520b5419e87ad1056210c6bdc4df1d3d2556013857d0ae615ac2bc94231ac238f40a286a9067a1eb43d8882b0e96210c717804d1b6a23744aa808691bb07dc0fa81c1038606dc6e944bb91ba12ec6f64d47828a009c2be85730ad615e46a3808b00b6015c7198dd3108a38d26a3c145004e15f42b9856b0af21a74a3780871b1a) (ReplayFast.packedGroup 6 0x37b29c3d3611bea07e40fb8025270e0a1c4a982751be14e1e219935b03724dac49c93838f6237fa9b5c49b1c154d86707935b837212ec2be83cb0ae60f04308849d0cc218e431f863d26af0c1c61384e8a6ab4934220534d80825572951cd7705a238da6b6d2a31ad948fe0bc923ea67f37b41478df8a66315f42b9856b0af235bc1688e32a64736841798e54a607389c1798d8c947f29d450780d5147d4a8e1688e2ea5430f2c1e081f903ea04ec2728306a4e70b943464ed990065172747c397056d38fe30892a29c6b18fc32f4dc985ca1a3a6a5c5ab295d34fe04592d9267934ee02c93232679347e0ac8a269a3707dc0f9804b06ca07840c74d0785363a3a0dcc1b91c1e341c6fa84bb079607dc1dc83c103f218446e482e5045e38fc68d8d4b1a7e49cc69d865f048e0a9c0128d2d060e0bd4a2c8e5912e238d468f4d3f92a6091ca0d8d3e9c7f38fc683857d0ae63b6431e84e89db338fc1e58d070772372417284bb0c2249cc76c52879ac6396c7268e591b1d49ce11781f703f210cc2418025048e198271fc3b90796372417284bb0c2238fc2338665048e497e4a9865c9d0f00a40178d6c9c7f137c0fc81f707720f2c6e482e5250e12ec3088d071bea37fc7028d5f005e016c0a28e870fc61d340458285053637c46fc863f1c7d3a1e70b84df1c0a18bc9ab4dc99a0e12ec74384eb0c220f2c1e08dc929ce0c1a77acdff08d63812770c3b90782106a6e4cd0709763a1c27586111b923b6431e865c9db315f42b984e89d870ac4a0d4a5594aa3ad451e831714e53ad61898321148d295651b8a55065a292a612cc25191e0cb463e4e878d1e12ea71fc2ab0cbd38d60fc81f509e604ea716d2a101b134ae8fa82649a0f12ec683808f1a5536d675d846b1d4534de01680291ac1023e308808f0c7213ac32e4d2b8372383a683c1b91a0e383a64bc3cb0782325a683c639097619bc1dc83cb05ca18741e0865f054e325e2718273860a1a920dcc4bb079607dc1dc81f9037209cc4a1928705ca38b24a1c4dd128611bc2368e3e928734ec2348d3684e706e42338df5097609cc4a1846f08da325c35c8d6c992f2fc464b86b91d5d325e26f829f0d721aac7178d9705a2514c6d28d2297e31ae474f494384e606e42338df50976346c6a58d2b0d560b4414994530f261ebc6918d1f09be34ec2348d370d73186c6da4273837237d41e581f7078207e494382731a36352c69b86ab08d234ec26f8d1f0616050417c86b904f20a1ca0b8d2c8d7307e40fb822f086600940f98bf114aa2ccc1238c2d01aa13bc64b427383f207dc9438df507960f0414f846f08da35b47578e9f028a189c26f830b1b2e02ec02a930f128639220dccdf51a520a7c68386b90052051413981b92aae38d20dcc2731a5237d468386b903f207dc9438145053e0f2c1e084df0f1a06e43a1874b23e6209474384811d86369c4248e5b0c963ad2761c6ab2716323c17c8d969d6b369c42492711cb53a1e76c938b1d45361e02a80571b3a49ec6c341b98052499c9ca808b0382367402b81b91b0d38d60a2802903f207dc943829f03ea3b1c74f938b104a1d2c933808b10d7070402b81b71bbd09ce6948df51a0e1ae40a2802903f207dc94384bb0c3a08bc14f81f30cde38d471f84290c02138c26e8d99017601549ca87450e86496c3a891f30eae110c2208849022a12cc72682f10d1a191413982cf048e091406b8025032e36fc0b9817d10d61cb271acd291bea341c35c81451d691ae60fc81f7250e37d46b98d6d1c6a1ae46be4e3583f207dc9438d6d005e18046fa829f0d56189c9c58ec3104235bc95593568d7300bc35c4d079bea34a468386ab1c6a35846be802d0d7313746b78e870d713a4e6b68e2d8c3638b2743c4e31d0d38d66fa8d070d5634a414f8029028a497c26e8e169a0f37d4694829f097649cc014814526063bd46838ee11c69341e1dc83cb05ca07cc26e84811d262d8c62a80d509de341a981c62900b63aac0458e350e96209432b93830bf638bc945c48d1b6949ce6fa829f1ae63584301802d1d8635bc314805b267d3b0e6fa829f09ba35f47498627027a195c9c38ec2a4c706e46ed525faaae3bd614f857d0ae615ac2bc8e3328c6511c02c80551d8e39349ed8d989de33a7c7558e2e9dc30a7ca31944700aa3b642728d9c9d87551404581c100ae06e46ae4eb580521ae2755c05b289d3a4e26f84811bea0f2c1e0830b1d0e293493193fa9d0f050c0a28d569cf3019c42f4e598176050433447d180c21f42720c29328a538fe26e8e9e9c5b13240474dcd8cde4b726e5c1f703e606426dac4c9088d06e60fb81f50a5e06e26bdc05b00b239b492c8e429a8f09e415082991cce50ac7144be183ee07e42fa930297b7186c2468bd58992112a4aac46726d1254e0fb81f926c124ae30884990cb921f69a787a30fc2116a413c61509265062401c791010d12ee25d8df48d730a7caab44bb8976384a34ec0570386021a25dc4bb1c1519ce05d814101b112ee1dc83cb05d621f425d86731a521a740218dff0ad615f402184d3007e010416a84b90d7212e42b5857d09a60ee41e3849b09ba314c6df84691b8a18e4a13837912561f5e15a941a8d73126c26e8c530d721ec670284691c1d1ae6020803f0f6218e435c93288f6307cc59083b9078e0de44a98c328d73)) (q (ReplayFast.packedGroup 6 0x1ca2409c4bb0372014c044808b0e864aac314845908561d5c3a282271026364c6b38dd701761cb40d18112902702243148e1328c650cc74947e39d7e39b499888071c6109b63f184bb011234dc709809717e2555c0dc807f057609b403b84bb00a6022469b8e13012e2fc4045874325561d1493e80171cea38dc6bb8da11bca51d4a348e5910263a9c3068ee51dd620747744bf18372002468f84671d7e11bc5f84d1f88da11ac7698bdb1d4d2f866c693591c7921265f08e6d1cea39f431392cc8fc7025c69b84bb01121f8c5f08e6d2aae39d23f1c07f0976022468f92df097601fc0ac8a25062e28d204bc07f037201ec04b82bb078201d41e5830500a600240448e1309ba357c3f18e551c4e390c6b188491c91357e23c94e08fc706e402987e31cfa3b9471e8d7d1d5e212623794628fc734dc96f81b900a612ec42487a30e96022c3f182fb17a6351c6b6846f2545351e73a846f1cd52126318933d04ca1d3617d8d92812f06e403a807b00f2014c25d807f0112384c04b82bf09ba341c3a68e7d1cd6390c6c98e751ace11bca0f474d81121d344248da71b42363c9e38d9690931b243a1874b23e6209468d884928523b9268dce551cb64e2c7244d0788f20f1a3a6c0891c26119c1e38e870fc61d342378bd51c92376c68d88491b7a1e8c3a5869c8e9b3a1c6f28e5526461d323f1cda108de365a3a6cdc91da61d0c68d869d1b891b269ca8d5e812f025c73a8d67037201d46c9807b1c86014c0448e130d92507c26e8e7c8d93119c23783c71cd517669348712878f132493f4097837201d403d8089012e13749fd4097878206e403a83cb00f60c1425d807f1a3d02267098279012e4d6c4a9934d1bf206e403d8279012e4d6c9a68df90372254c039935b0afa15cc274866f012e09e41e3857912a6191468394570e9a0a7c1488ebf1b42379471b842b00b6050c30e8df9037235dc00c8009005202ec96e825b04b20d941b382cf1b8a1b240e1815d273e0bc408a87590eb61d4439687df0e8e19cc2ec9273011212cc753846724fd1d3604b827917c2375c7368e751af60a643148e2908ae18746fc87e3037212ec6b3874d001200a40448d47038636ea683cd0705420a7c7334d079a0e39d2612d2871c85025e9b582790c22179c04b86650e3a13dc3444097812e34a49b5863f18494dae13c93d09bf3011c6fc5361aab2390c714827f1a61372e0268dcaa6b7025c694534d9bda0a64707533f8c36111a6fcc61d05c6096204bcdf91be201b404b82791bea06e49a6933e9bf3025c6fc82831be9025e04b81e31c154d5e26792eaa6ab05440dc534d85c64d3204bc097261f002401e81b8812f4c3c0ab81b9012e01b413c866513054c3e13c80b5015a126c24e806d1ca23b4c1438e708ed318341a88768890f0ac424352d9850a0bcc0e3946f25b2098252cca3901aa296296dc04909964baa969c3cb077207cc0fc80fd0202011c173527388d6115a75dc157007a02c2751c1f703f208c403d80249cc7183c01d92d3254d37268f982609b6f16ac10c4da5a8460b5c7144d238bfa0a3432b4c278b2a0f9c3894c259d060a147314be19cea11b47364bd588de3a8a4d9c07b282d260e6fa8e0f050e37c24a9c9531c860a7c72a4953850a0a3473a48879c8221e66d2833c8f630bd49c0933c8f370a0c5f1417fa5b605fa343c6110cc112ee0dc8df51abe05040a28d8b00d234a20dcc1b926d612ec0dc892d10f20f2c1dc83c10f361ec41728249048e0914343822f05660abc4a98be10bf210cc5ea841b270607dc0fc8887130626cc6fc80a5070222ea5eac4bb037224b443c83b907961ec4172824712a609241178be10f361a1c2fc8433055e0acc6fa83c108364e0c4e6833713651ec625d81b9125a21e46fa81f7078207e43d8822f0c3a010415282b304ba00942198bd523c64e0c4d9832b12a12f56219892d03ee07e45ea9383110d2f561e583c102aa362c18291e3270637c41798c248f6312ec0dc892d1bfe37d40dc84bb125a21e413c879b1abe2f5425983cb078200d46f682d128ea1e4c3a986730f612f562598ded1bfe00ec307935528e91ec66c58c2709c6137c18382ad0f6125c620d8a548f3712ec1dc83cb03721e6c0208dc892773a8c76984691d751e6e0fb81f90f36178c2f280248f3712ec0dc892d10f20f2c0fb83b903f224ec01285f10f360acc939479b83f207dc49d80250be212ec3468d5f03f207dc49d8025086612ec0dc892d10f209e46fa857d07960ee42b983c1059e0b9415282af12e21e6c74f8e490c52019c9ab892d1c92138ca038d9692e310cc72a8ebf0c6e019c4b884e3280e36824b8c4330afa0f2c2b983c126ad1e6e21983cb07822f541838c2727f625c42348e4d1b323b1c9c286ab0f36348a5eac43307960f04271830517aa11a47268d990c56503a5ecc05f261d2f561dc83c1139a25c4190841b136524ee25d83cb077208bc2f99272925b186c021849117a921e69ad81b91bea0f2c1dc83c117b208bc11882e52aa224a443c82d1125a309c2718306925b08c46b183c12a7a355c179892c90f307cc469822f1ac20354065893b09de21e25ecd3d907720f2c0dc938700820b949b0935b1bea36dc6af8dff05a239043c987af1c16126c5ec87b109ba137c70b8d8b0d56348a9ecc1b9270e01049b08df50526) (q (ReplayFast.packedGroup 6 0x363a132c1a3001206e402480010112384c12f80590fc636d440986c927f620543a191f3267a099431b8ec6902b009c04581431b39204e3378639192d1f8e12f81a31c261d3400047db8c6e43ba3a6c0090afa15cc49586390dc313a4364c3cb07820c1c0dc81f903ea054c09d41a3800218f40d18e128bab183ca05456b8ad627dc0bb8a088ad705f40bc89ee84cf18f40d1c611012f120c32e400180fe022470983cb0782025c000846706c6351c707846d08de2f542678e9f034600240138045128636f475784df0616365c0a182671a764eac72442678382070c93141a38866022470981f303f23a8c9ab81031c92054c16782e30c56365c717881f005a47d440340018002383a089c61b00920c0a000c09700fe384c08984330002009c017802d00563a8c37081a28003044c26e809702260004219808904ce3a8c0248045008e39ac75786ab0d92050c26f8d9684cf025c089800104ce022470986e11c92175402c8e6b1b2e050c2b5808a8dc3186ca1c456b9cd64fec37042679c26133c044800900a601ec03a92eb027a357c0458e4904ce365a000c113012e022470981f303f210e4000856b0012014c03a84cf09ba4d5c081813d059e0b8c0458e631c524c0c370456b8226137400086010872044c219809700fe02241e583c1060e15ac7218e7d00b21f6c02382bb1ce2120426f874d17cd1f6e70984cf011207dc0f981f926ae0094081813d045e0b3c7318e288ad717549fd856b00aa1b84395c14301151b863a1874b23e620949ef8d1a8ad7363c2b5805910bd17560a992a08003044c21980971d4601140008df50286175426f8d848bab13742198ea3008e192c03d86010112050c2b586e10c4e1aac4118825271a49f43a585d5011a137c6c340018112044c2198ea3012e01140238601000213741e583c10e560c2c9d5472b88a2041c2b5938b24d91b862b5938b1be915ae2be85730ad615e426f9282800300240fa8823104a496c93e874b0886022c0008057038217549908dac8bab175446e46c983ea38bc6de86031d5e189c32b88250e96000434e81c11c7517560bc8240834738bc6de861d1bf20b8c12e8365057d044e04b8e130226068c013802f005a1754334c4d11bfd17560f981f902060b8c9e68e2e8347384c0d185d5027a4d5a2eac1a30cd2022470981f303f2133c9ab81530206366416782e300aa38c40458791100d0c0e268844e8347384c3378303099e068a181c0470012022416780e9060649f44038dec86070c0c3ee93911c090c0e0fc81f500b6016402a8e4d1b320c0c09d41a3808e0114024808903e607d4080813d03461d14045800100b6015c0e093211bbd068e0448e1324fa068c6de8e2f0c06090434683510c323ac20d1d25b1c2619a46df92bb1d9618643464113812e384c089813d034639b402d9357004e18a40448e1303e6011c71484cf02020b3c36441a3827a022470981f30346016c31485d5099e4d5c0808027008e0b3c71e86c9900e4ab422b45d58c52022470981f30d56175426792eb0202009c0248047059e38bc30193f68bab18a402d80890e564e2a0d1c0891c2607cc76384cf26ae4b6c0808027008e3a7c1678e3127164a044034113812e02240fb81f5034608c42ea81130cd23b1c31386ab0d924e2c412874b01160004029886a8d93022470981f703f23a7c2188049004a1b84029944c8cd30224aab41138462022470981f703e607e40138003005e00b43ed86ab0dc219a43648073004a10c477882e302251b862be81f30ae615ac2bc81f91c661b8474f47db83e607e475786e11c791b260f981f91b2e1b846c645d5812e022470981f303f2212401387da8347025c0448e1303e607e40d1862b0baa39b436492cd0fb700bc0168e6b1c521b8626882e3020517562ea81a28d93009c96645d59c2e18ac02c808905ea1aac2ea933c8347025c0448e1303e607e47218e4d1cb61aac7558e2705c6011c089c4cf0205025e0448e13037212ec0048053012e044c03986c917e2068c7218d630052022c3a588251a362f6c72841a3811206e408980730d92384c04b8bf10fb601c402984bb0c561f8c74380290056359c6b78d5d034635f46ac8e7923f617fc6b586e11afd1f8e31581b900a612ec044808b0e8647cc9ef87e305ea4b3473647e3811218ac25d92cd1d8d1f6e0dc8053097639d46bb8e551dca00a469f46c989c6044a0d1cd771aba358c6c1846d1029044e04b81b900a612ec0448e130226068c75f8e6d1b3235bc05d86c9272a1d0c8f98757270a393408a82f105f23b1c709861d03720064337934125b91b26233846f078e3a7a0d1c1b900a612ec04481a308da18a4a25862908da02246ab87db0d911cb625987298c0211020d1c1b900a6002425d80891c2639d46bb8da10052347c045874323e6068c6f280771caa09b631b881e8347384c73a8da11aee06e40048d1f1cb23b9425d809700fe066c03e864503460bc498441a39c26002468f8053011200a404587430eae4ea2089c0970372014c25d80891c260f2c1e081f525be34dc5f8808b0e8a1d0c93e92ab0fc610ac13682f1060a0c2c03b826b022639d471b8d771b423794113946905a202ec39685d316f2068c22c4113885612ec0dc8053011234dc04587430eae4aac96f862908b2204c6c68d611ba602ec08981a31262) (ReplayFast.packedGroup 6 0x38f443452a1a3ce085a94fc77906561f0c2085297846a3aaa945ce0525160cdc675528b87f60f6c20883ef03123a8c3e1885107b6337c7198cea9c0b4a0416283db1c0a39aa93ad50d24ea36da1afc1af06bd381619b8e491c0a2ddc90986750b2a031c3899287a46e2372941c8510ef2165446e8713018e19d4a0052819d8e39ae391908c8e7f16ac735414d8e7e0532177c1ad05dd485e03480b0a3f71c848fd909e85b319fc16182d89d4703e47514789a42e1e2291fd23f188949ce09a9304a4db1654389526787fa086209bc137271d480e0fb834324053afe2ca83e724be0802099c1331d7d498e11b8370a4bf48dc8fc524d8f4e1df291fce31169d47ee1c58bfea2f74bec00492f8a2f31b6c1b950ef8db60dd2778c185031a0092775c6db06ed3ba61c68ade9dcb48542084ed38c421b6a5cdc3f707f22e6a765d53904413b1e18f833719393afe09680249d6b060c0124eb18da243623bac7750f91316e33f8c5a9d5f16442ca8b689d570d0c0124ea787ca165471892370e253a8e2cd82108e7f1cfc3e44e79860e39e41854e75841a39d41074e9f87f22eda749c31f065630aa743c3f718f139f63e18851126139e603982749ceb011407f4e71841e083402292f89cdb4854209484d86562132735c10d04311bd62f085dd0de938a671483789ca30fbc7284e678cfa434272dc06d04dd0b363e188511cb5030e06182cc9cc70cdc1958c649cb70f6ca4e8d189cab093c1744e5185ce39361ac83d09c0b0fbc18f83371c9232741228e049c930cc419b8c1c9c870c7c9444e3f871a427a71ec7cb081d38ee3bc885e909b0f6ca7c884d10b60eac71bc7cb082138ce33e95029c631654a904e2fa40a165491b95209c530f141764e2787e2083270bc2450581381616282e69be30a44a344de587ce52c26efcd3f29d5376e02c92d89a4718ac6914dd787b654fa6e9c5830a21372614994629b8b0ffca7245738c1a15ca6dfc31f1d6936f602d92728d3b0f8491f42158b5208521c2c02b0d390d4e1c283529b770fc4a654db587be52aa6d6c02924cd369e1f794c89b4300dca2e4d9d85323aaa6ccc05f27890d061168340895310b42544d6d87c635b26b0c5ab1ac123761f388dc903b01bc40e4d9780ce51aa12bc62104ad364e01c92ba9b1f0fcca424d8d80f251026c5c2872709361e20293269b0b1aa431782f91b0719ac34f4d5da2f61bec37f91788feb07cc3fa47cd83ea1f321afc5b71ab9058e1af81629aff013c9f54d7d856651ca6bdc497278135de03d929e9aeb013c9854d6f88021e0c8f28d6e9ae71014a974d6f8b56358410b86e5033614fa6b6c5932a8135ae93f836305c9358e2d5884f10b61e0c8f287cb0432543417c92889ac3100438c4d5f8b1a05dc1f3820088170f5c195840a90bf164c42f4d5d880e04e41124d598c8e14cc2324d578b4616fa6a3c3f329b934fe07694c49a7716849134d37871a104a68fcd751ae615fa0ccc199042d346e1df8c9787660b9a0bfc0bb006205fa612c5a90342085a5f8c5a50b824a6440586950f064bd4083821897c316dc5eac12923d92de62df92970e3125c61e283b5048a0b9a4a1c3ef294a0dca498c3db293923762ca820290d7166c107485f819a080a360c5850b81131e25584c70afd09de13b822082c7058c360484980b24f7a40ec4851d751f6e01d860f08851d3630a942e8dc301ac0b081d103791b2629686f28cd3186499c457d8b9e1c722b9c35104810f0630d928a86032d7c0658c5284e70e6415b41a380d24d52000c0011c15040e30781a2800309cc000806f261e06e41808e12812f03c43444089815e02c40f182b880030004694930f0ae6025c0448e1307960f044968301020606e40368069060a19a42be8df48cd301a46c5457d80da4e0c6f893fd05e6025452645738112383a181c0670fb5068e01d86c8812f126c13940898002022424f8d288113384c30894e71c2638fc000808907960f041838097034609cc03493fb060615cc2be80950cc915f625d83cb077228dc51382b305c915ce25d83b907820b3c3328095056a25c2181ce1303460024139830182ae4d5a139c0011a51099601d860f254d068e709874d1c26184492f40978afa15cc69886e10afa15cc03484e88003384c1328097034600041808ef4820704f49ab84ba812f384c0008611020618f404b41039c0a000413980290056040c7438d590f7235ca081ce1300020994139802d005e184408183031c5d040e709826504e600bc0f981f905c619a4081427380b6099400080891c2607cc0fc8273103a0c04267935702a6040c09e82cf05c6022c3a192ab17c2398c6cb93591d5d20761398e13000218443378813899e1a222e9c01925c509ce7098001037220742e9866f0c7209cc0398c9684e718e433783cb078209cc40993d2902b13ac3444813854e4b7c27593768ba7016c04484bb01161d0c95591f31bea384c00086111026205431f92cd0ba618bc6be946917c20a9c32f481d9c26000471f805b011212ec045874323e637d4308881329ce20562288c2527f651aa409c05b0976022c3a191f3037201cc70b933d1be11f8e13583048d93110492692a68603123ca7042659bea382c709800104ca18fc495426584ca068c70980010112204c00481b900923924726846b004e396c364862f0602))))) (q (q (q (ReplayFast.packedGroup 6 0x2f369328bccab0b1c241a283d0ab07006c00680fcaabb1c74a4952758f06479493a555582724bd2a25c6d90b1a05e41aa4e31979a38c4914c71d298d31b61ea9556979b48a40408bcd166231b4abd8c98979b2f341ff808116822ea439f878510a255525e6cbcd28962c2a5e6c3ff179a1cfc9168784979b55ec5e65229a4521c84aae5581863e4b6e1ec92daaabb48a40409581166231b464283d92ab95606ac0831f211956060408b5b195e55ec67d557f82f22dbaabec3e11c6555eea9f9237296d55ce1f3886110d2480471e5383845e08c415c4ec79d8e4e0a914cbff010255cc5a08e3107d648a4568936b197d55ceab98b4eaaf300f407e55778cfa4902abac5dd0d4955ce71883eb2ada48a62029228aae31014ab7c3eb084155b656f94058b2a5012aabc3fb2aad55ae3e09569a3ca53629d7c42b275d559e1c18bbe8dab041c6a546cd8d9a1b542ed55658c7a17e2ab1d1e51b8955862db83b323d940460c99010a75f019c9d78d9693b7276c3bd555d87f6556691687c32aaf0e0c207520187ce4802aaad49b197d1cde0b8817b0e6d38c60408ca5188a38c45a7555387f21042aa8c2e52a971874aa5554f858a488c17380472a9b185c12d554b8082096aaa4d21b1751551e162923510c21e1493a55458f02216c9225543a43648c4a6c55418c2e0ba2a02d405243548063bc885124020d3c8fc553f87be163c0be8200a46b0f9c2ca877910a248d293ac40124e954f69fd9503a46e38ca718c6d31c6148d646e92350e254fc602793f0a9d7184c36e540590b21d846da53cd8b2a0f9c9e688dca753011ca02538da71a4ea45f754e5803a003c07e410580960412a6ec4e908ba13f2a58c009032150fe1ba804b06e54c0e009800901fd4b6612592d89b6f16ac2008216881710046db4081810249942054e9f88ba4e82702d43f00820dc2205d4b126060df47028c45199e338c74f8e7d081552c6981837d1c0a0e4c6228ceb17fe338c1f2865129625272a65c6130db617a432f4ee99dd2333a981d4cb1c0a31149818ccea9970204a64c3e925c952ce34790d0a9631b44a434d158d063452a57c4cf0d1d398e7318c4f065e340aa56c695020e0c22951d2a30e350b2e165950a8d631cf4358546baa1a10042d594aca87f0dc4a418258a82f187434546a18d421a8c2fc525f9d2601dc182523fa47e2f7c1978c1ca47f0c9c19a8c649d27505c18548019e7e3ccc1408f3081033814a35880101020fa473540819c0a51ac4008e6b1d2650fc702808124be31e40678cdf24a248fa749ce0528d6200473580c71d2650fe20293949d273814a3588011cd60206702946b10020e541c98c7915be02045db4801a87e0e4c74946bf8d7e48e436d451b9002146aa55c5030afd52961eb8410a90b1f0469b49db8ee6072a4ebc9d713b60092a35c71d28d5520e1b8862106e951ce3728544a8d7381405b8e932119490e34d9243260245a2921c67f0d36459c92191689d273a4ca358c84a4bf497c6154dbb87ca527220fcdbb077a107aa20c58d0e191d7e286855f0979051e15c82c100da49c2040c10d07fe51045ff875f0102051aa35c31f062a313a926c8670f16309216dd24d05b551a61fd8410a8c701c40db545d871e02040e75457a3fe1042a29d1ff23f1513e20291eca6d705dc9b5544d8c8e1bc2a25d1fb16ed497e5c791fb18c938c692f8e30a88f10148f05117852e445a9e6c781279948fe91f8bb70eee0ffca20c7830e7d50fea1f831506362f7aa1fcbef064e30aaa1cc337082550ce90a840e833313fc2d48198a4830c8c1ff869b248150c6a4181cea833163ca0c542fa5f600249764e499c92302419a8d02a85306b49d8541f8b1e0f64a0cc17704014e0611b9380a82f1a8c13a8304a7bf3dac88d827f21e54ce61f7824f26714f06008802303214d3631d934d0de14ea618d93c09c0b38149d493df0806333aa05d1db19ed501e2b793fd81c203129fdc3e710bd4f7e70293df190a340c391832321194fde93993b0a7d70f9c90053dfa7524f6c1c9841717fe31e418d908ca7b71c7405b52a1880216ac950950ca7b31bac67351e78802479a9e8cf631ed60a1c7c5528387ce4a0a9d4d3a91c0a333a9e6c85b0e294f1e110807123d94f161f7818d01e60822843d0671fa20bec84353c1866a32729d4c3ef272b1c742104d35854234d414e8d44a71f158c2b384e8854334cc73482a11ced4e3618d8bfea70f0f141725385807a02ba9c1c3231a0502b6034800b01594e060b68370a6ef18ec378536b87ce48043c094b2a6b701a4058800b801604ea9acc49d0cc94d5e9ab8c78a6434c8403580aca6af33ac8fd8bb6a6ab0ffca6c534d8bc2197a96ec5b704424b748f651fb87fa47ea99cc03d05c9479e1628305247a041c34a91e71b6d250e1288942a51701b413a528185820ae403692f69c0b102470251fb8d361cfc8f3d1e72a19381694082c507de47ec12282e70cea381490980f907b64a2c77483fb081e1f0c42887130b22337a8fdd28b074247ea998d39f04e24eac137951100ee4e82991d39f275609bc03b8540a6170f6c38853098e423892982c725213d4c0e1958e6aa5c716cc6bb52df848a0ba296ec1a924e54b6e772885e882b033420a52d983160dc295dc3d910bd34ae0318d2aa55b01a403881e6a5174a2c7318e6aa547) (ReplayFast.packedGroup 6 0x4e742de4ea3880a3a8ab08c599042138a61f782451c51583e2ca85bb24aa47e2b06c39527b5582e1ed8d572b9a203440b88510f964c2c37e840e908f211c98544b58da2164427f85a1084a202c40687f910a21434388870d074e12d43d9560987b60cb433f94df294920661c18818ac0f1004a6c47bd85861ef46e256058b4216faa7bd4b70db253daafec3df040124160398904aa770ffcae6441f872a107a757c5871d5d15ce01b857285970f7ca9d413182620b2aad8c3cb000219d41dc82ea97e310045f855238b56548a42ec5a710b953561f994d48bb3161c2ec549787f6525aac2c3d92bf940160fb95849287184c4a14d6387ee358a03cc52f00f13fb6ad88fed200a0bd47f855b1a26e56c488a560387ca1c42b00c3e3040556fe12795beabff35b461d55fda866080a3a4c1830e9123de36888f6abf70434ad355e7a46e53e2af2c7132b4721643f98d56a4cf0434933559788f6154a7ccc5b30a7915b62b695a280f301e42324f0f8c9617e2784d5971e123c3c0a28f98a75b4eb429d556daada11227b7d5e51edd3e062d191ea9edf3dbcaf38f80abf3177423255f7877a0ecc1b9535da6ba13a2afac5a307f647aa00dc01b001a03faaf9c165032157ae11795ea9a6b0fec94c42a19a6a0a82af8cf3521060a348334d359a6a0a6c14f8e90abdf3bc410655ed87b2080aaf2d5e5231211ac8cf55eb84660b9aaf4c3fb081d579e2348f74abcb11b42379184abc716142c18c90a8d30f6ca3455e18c3a1a42ad2c3f11de24a5cad24c038cea0002489c3fb12251d262818c02834b1d240d255df8ef220342e155dda9f2285aaedd27f088e4a6c30f8376abb3168c94e55d7ab961122aeac3fb28ad574e92a8710aba30e4c390556d809e55b2ae7c5850b062752ae6c5a316f1572e1f8818d00920822ae4c5890b062842ae3c5b90e414e4e1ed955a84ef19249c98276a8e308bcae353ff819a2bf297fcb8b1ada2c0a075c0eb004931f630e947098070d0c9ff431b98064bfc198831b18f94bfe53783191499300e5168be7063e300a52ed2ff14b93ad60228eb4ab8f08c415b55c58ef235b2ae1c03f1d6a02caae0cbad07162df2adfc18b00a13c260a181411e1156f696981b8ab7701bc02080b0ab7316943a08216ab6f033c0658b049c9b010490b436186c23932adac1e706ca07aaad9c18b030649caab6c3ef0092013471450758686060c0b54eab84fa414a51bc0cd163d28ae51b8a2a97cb0fc40f992251d560f425ebc2f905e641d253fd1ff082528ae5f28a7f14562f5a5f2cc2317ca0c9c525513785f20bcc89b4a37aada28daad8c2fb22b956be2f495ad8bba1b6aad5c22f046a45e2a2bc3db28ae4c2a747c2451d1d21ae077886aa2f317dc2f29178ab5324c41ed92189f7f3efc16b90ecab4f0ff460f4a2b86220c5451555a5842200942b2816aaa4b16941fc9524ab4715d42744d158fe6170a51bcd15146e0c94513556d86560c7c1988bd2aa8f020c239414d829a104a877d48321dd53461f28c22a5ff0f945eb4d1586260c645124a7f86360c4451e4a5da93a301a529c1292a6128ce00a8009032d21966b69215294920661fd881929b10ebe1d78ca48d631ac443243af94660fb468a82cd075e29ac076820924c20efc17282eb00965342519cca5169e33ac5198bd5075e531c5db8c790b5655b490d43af94a633ac68a8c450cfe08e419483ae94a734545ff4a4584720ca48794a339a2a0b3453f8a53298e297451983531489294e1668a7f14a61a6c519831d0ca245a48b292b90c724bfa936c3e70ef2214446e926d018e551a68acd15194956866e292311c6555b69188dc49a2b02dcad08ceb2ada53f41f6842129260efc68a8c7901da1a6c17582e521aa19bc1248688aadb0e64ab68b4e97ab16dc2028bd4ab430b34535559fa4621c4a371c6e328f60822acec6932a7a45aaacdc6210db9559e34990d92a7b1b4ca9e434787260d1a2e9d5670ba617e2005c069001602baaccc0f3030e0822acbcfa31e6a04fc7e845d38ba6007c09d559385720adc055865c82cf059c3628346a71b09bc72d807703c93b2e2cd81872b253a8e2da8eca9c930fcc7514cc5851a446a166ccc5059a39248464cc5998a0b3484694c727191e5620287948e7f0ffc39f557f82ea55fa91fc23920c93316166923f21192c2e17d911a859b09e45858409059a0cdc73542cd810233141ea82cd2aad56560838e62ab2703d4105559187b61c4aa6ed303270950a693994290049502e281816b079215fa95ec64725794d5e369924d8d264362921d275109d1c561f08714828f18840a34ec788024934a6c4e638b665372585cb0b1cc6333c58583ed29264d5a731c08127aa398c9328caf07c2340c6428ec70d36108ca054e63a7aa398c9328c4f1a06490c64253d587da4f5268ac68f21a2316e68a867d18b5345668a8c649cdb0e047368db4aab30f7caac558f85ca19bcac5c61d0d11559e00e80170275551e33a82e8aa7b1b4465f4e3187ce54f207bc0f705c91b1e3638503068d2f3620183eb2a8d2c2e7188bcd010239ac65280812a922c2c2008ccf07aa103c3e087c30f061de4ac55549994a0e0c6674b0b96162ea45df956707be0fec20791ff2a91562e5db958b0282102a951c3fb2545563624280aeab1723745a75589a11a3f8cac3c1431e91)) (q (ReplayFast.packedGroup 6 0x19043488e731d4a11bc9c58edb09ba3af2348cad7287a1a4423c8e6e95af341c75e4691a87a119c23c8ad71d8919064cb81d5045e0d9c3488431009e188c7808bdb1a4637546ba84dd0c823b3437d8ece9aeb1ab41e683c3060e35d417a8c7a9bab1c2c2bd83cf0ae215a477b8ec5257a1bec867469183aa0d9c65091f310421e8c3a5879d24b601644cb870b1baa119c2408e6f1d424e2456b802f0e5235c476284b30c3a0b8c3484dd584f237546f381c10aaa173c7124dd59d423acc37d86c91d6d35d6385857b079e15c42b48efb1d924af437d8efc9a471c2c2bd83cf0ae215a47378e7f257a4b2a20ecd75009e0f341dd841c9943265c13c8059272d0d9e384836695af1ab4691436786ce566a4cbc1d50562384222bc6a90f611076a2f8bdb05d5075679781d51c210c0e2338dd483ab37ec22b824d077615c41e18577045e185c90383030c7619644cb8e5f0a7636e420e8ca115ae1c241dd83c903aa43ba72fcdb919aa1bac7834ad7a56a2b5a650cca1198d265e1178617240e50f46dc8e5f1da10c0e1178617240e4bf438587091e0217e41819459132e126475e4303a81211ac98e830304f24dbc6dc8e64860709e47408e6106064f7477e54099b723ae297ecf2f049a08bc6a28617240e34f497e8d2f0c6e019c6998279079a0f0c31d86391aa20c1c6a6935105ea1e8c73487e128114bf690392fca63b1c2437852fd9a7a34bc13c9459268d481e385870908665592797c24d0c9a0afa781c70b0af60f3c2b885691d6e3a8421992bc9ddb1c2436d4e999b723a7274bc57d240d0c0e38586a505e20c0a74ac4b9088137a6233943c9bcf11bca244dd988da11bc7504dd5a87a58ca22bc24d04f215c42bb82bf08ae379c31286390c7a15146ea8db91e0d37567978dd5079a0f0c1838e6f1c9e3b2417a8e689bab0f341e183071bb2375472e85191cd21a6c6744dd9a6a21e8c3f096211bd239a417a8dd89cd31bac63b4e5f9d7211ac6aa4de7845e093415f861708ae1c2c38485f91b7215c42bb84330a8a3c1c4cfc6eb133d36e61dd83c308361c7a37ccd411d7a11ac75244578e124dda126c709055e093422b86f91b7251346f385710aee391e29e86f29bcf119c9d3943d1bce11a474487090e021bc4ad68eb29bcf1c2474587010de256b47664db988ae0abcb1b8dfa9b133a7437f8f068df3093423380411b721be40ec852f282236240dd46f9855e09342338db910661be422b4db9849a115c233943d1b5738046cac4691c0d36262b883c302aa47b237cd6351d19122675e84691d49115e1598e10849b0acc126848908ae3b02244c24d056658e415293c91cad115e12682b304f258e48f982a51cae39dc22b8de70e12137c6d1805f1b324d443128f031dd9115e031934f267a3b041308e971dcd0936b1c91f3055e0a9413c8e69049a115c6c5862b263a36249a782631bc20bd42728de888af0a946f9424d84f20a9415796391cd23a54411925b08ae1894315824d2c75115e15282af2c7239a48f987090912115c6c58d952c7a4aac13c91f3267a1c246d586f90c82471c7644dab8a2e14c422c8ebc9b2b09e4b1c91f3267a4aac9a88dab1dfa13948e38ece88af122415296392556365422b8e4e9b2b0a941578e471b2a3a62126c2a5086601043858709045e3c042fc8e4b0c42093472f8d931b72074497e4d95890a20ca244c70909123654b1ec6471e0714e437c4d95854a3c0a244c2a5055e12246ca8e9900ce1bfc7674f039c0e019c6f94d959d16019c7234489854a0abcb1c8e6923e612247818d8b1b561bfc6ca4489854a09e4b1c91f30912098c6f94489854a0abcb1c8e690912398417a84e51df912261578489240f1bfc7464e69a3e639a47224489891214bc0ec92069cd339a49d28dd90dfe3a0473985310de558e615782b32c7239dc73487011cfe188437f925d1d0158e641082af054a0acc13c8e951c213c063858709045e10c431185f89d2f0bcc2728da29d2b1c2c2bd83cf0ae215a41178f010866214c31192bd1d2d214e38583cd0786214c744938b1d2a190c3c686a490a710cc385857b0e120f3c2b88569045e214c95e85f90c8658e437f8eb6ac734e2c37f8efca6bf3bcc9c58eac90a7187431088530c561c0472f485390a61c0477b4f01879a0f0c780935f09c60c129afd6391d16391c271935f1b2958ee314862b1c9d58e638596370c821a92b1bc6ff1dbe15f47834f039c8e3a6637f8e609d2f3c0c7468e9926661bec74b4f038e023c0cb1ac6ff1dbd3c0e99986ff1e053c067808e8b1d924e2c3808ea11d9a4ccc75e4f01ac6a3b6c2be8f00ac6b18a4355938b0cae17fcb1a93dd1c9558d69ee8e5f2666394ab19cec11d5211ac6a256318c6e09ec6cc91f504c958be03682a9016158b616992a69f6f0b4c7db562b80da010415280b0ac53172c29456278cfa1762b12c67f0d0629eab11c3ed04115886032851908b541464008299051a41424edc17713b65062b05c3fb0b0e582ab0fc5831aad587634d9298ac370f9433f85d8a44f1fcc91356198b62101411053a986ce4ea29b8c06b007e4dc2b0ad6152351585e6cc86730ea61e7ab0acf8708d64642b09c069015d4e2601482852711210e02c8285011520a625c80351052210aa58c03b2849090e01d8242a3bb0fec2d391dd28d14e7600a94b08b7b) (ReplayFast.packedGroup 6 0xf246a2804100de1214add8d2304b50f26142814500b25074421426989ba07541e683c304d219046fb830f850e37ca134c269061d0d9e03c81d52a0e1884013872c861f02441178ead0c3a0c3c7814269886601e4385857b079e15c42b4822f08820f249af938b0c3a2b5c95e88531dfa0d9c13443c988661c2c2bd83cf0ae215a41178e7b0c3a4af474083c908723a12220c07903aa208c92d84411cf637e46b480350e5212cc2ed4441904247cc11784411de6187456b8e5d1b16137c6d444419046496c300807903aa1aac6088481090a3b5c30e85db0d2212cc01784408c831e344d946218e1657822edc70b2b1512263688c0c86eb00d474a409181220dd424485db0e023a322edc48906ea02442ed8091132d176e3808e9c86eb1b2470d424d80b600ac0e4808c812302441b3824d0afa3c12126c375049a387a129c709241d093638486f1012215f43248e65012201e412985db0c4202441b3857d00ce01e49c887dd24b60932310cea91b8e364c3e792ab263a19248e38e568bb707541b281e1073d02461ba807903aa1c247528edf06ce3b740488dc324721162048c709241e394c0488d928a5b303436c8bf48913094c708437586ea118e2be8e0c88731bec2be843886eb094c77786e506ea0d9c6c4424d9e0a3ae41268dce88b3012ca15443986ce3b721e4c6e51d2e36221baceef0df63c12129c3750932094c30b807907923bb47528edd0872370ca1686fd1d1910e6319805b1b261f3c95586eb08b10f26384937706ea126476f4391a55636f2129c61704a6056c275837583aa1992129c2530c2e11440ea857b0ae212746be828b060639342744303879a0eec1c8425383aa199424c8d4082b71c2c344407988ce50f40ea825302b601e4a0d86f8851718e4330425384a6056c03c830284a7056c03c8467287a376469e84691a71056e03c846703aa0f341dd804102b6094caa6825527e2096c30e83751d82122414580b50723055c175428b80da393c0f1828b1d150dd60ea825327e20104aa6815b00d201b4233846302ae02d470083c3079a0c142348e771b46395c76a82f303c610e2129c07908ce07541e683bb04a602d40ab8e0706ea11a47008d7f125a0baa1bac07902b601a400c85710e1615ec384822f07223842129c15b00d215c400c80790e1615ec384822f04a60dd476083918c2e14b42fc437582b601e40368e4f03aa0a2c74581e30bb50a2e145864f1801094e0ad809303820d241e180690ae201ac112806d03aa0f3412984690c420df439b828b06ea4d3c32087a114521edc1828391063e2f8a1bac3bb0792378c1ba8ddc8e6f0eec1e48e531c960dd60ef83748c830a2c9d28b7d0f421bfc20087b71ac20e4443483db1c6d18861dd83c90bb6078c0ef8e8906eb4ccc1ba45db80f2119ca1e848884a7056c034857100f215ec1298e110a5b18e427444399cae1e6c748425387860f340ad806900da0c14049801903aa1c2c384822f0bf2185c1288e7723c228aa0adc04100f2119c0ea815b0862178c2f5825b04a612243308ed484a7119c05985eb07760f24129857d26523bbc6ca84311c01056e23381d5008202c41e6857b02b63aec0aa80c482b707540208467016602c403c870b079a15ec38483bb0ae20f0c2b483c90aee08bc012815b08723aec0aa84632b8605ac0eb8e0529063a4c17585f9271a24b42448ebd1daa39cc68f8ea51b3e3a347298639226e00d405d828304524eba231c1d5079a0eec12a825b0c3a0baa21cd32f26fe05aa03cc4391a0e01e46f48ea8887301e4233943d0e123a941878ca11d6d0c3e37f86fb1d120d9c75942698df63bea03cc4330e161c2411780790bf2118c11787090e1610cc03c85f90c8615c42b4857b079e4af456b8d5508de119c0ea83cd078609a46978d511a9a117c26f830f1a420bec69982870dd62fb2134c22f0e121c2c21985f90c862b5c0ea83cd079215dc02095bb04b20b3c134932f26fe05ac01294e3023d09a609e8edb02aa367c7398e530d560a1c02f87b084a74dfc0f1837480f33554237846700a7188430e86010852137c03c805300f601bc6978d411a92353c690862b09ba353433582fb04a619046a8425384521aec2ed87a504d101e62ee84df0c4218743008429087215ec1dd856908ca13746dc80410096011c1298d411a92353c6908d4d1a4a084468e84d300f214b4313866b0a1612e405d8d271aa22d9465a89cf00ba1aec39b85da9b73177423284df0c4218746ba8d411a9e14b437d8d509aeb10cc0ea83cd0af60eec117881d0166031417580250e9209526aacd071c21348e1e6857b079215dc0aa8157018a0094ae1816b265e3b52683c22f0c2e481a56bc70b0e1210cc78746918e16505c34482e30966347401a872883ab1a440ea82a71c21265e1dd83c30b9e106c39046918d22075415186c91b723c12364c7091da51a460ea82a30e023a62320c709194107560ea8df2883b1c24a26424d88d2364a0eac41d104247cc12681d50c8234cc4cb827906ce353c37d8d511a821c2436492331a7a4fd46a6441d849a075432086911a7235046aa85cf2ba21072348c24d0c8234cc4cb86911a9e350438486fb1aa22b5c2348d3d1943191c3cc4ad784f21c249c592331a991a461b381d48c83265c650864108da016495f4641994247cc410899704f2))) (q (q (ReplayFast.packedGroup 6 0x430a00fc4b708ce10cc21887b1003e4284852846d1e72428c01180350b8620343bc885127d647e461386cb0166078c380908e816719d4018816d018e10c421990a1084e006400880af0166055483e8fd305aa018405d864104521cd40b8816f116238a445442298452089c30040358046007c2188433214212dc3d890a5214611b479c8467084e0064008886d0df21b240aa907d1fa6018405d80350166231c3208673202600c44b94673896e10c400f843321421ec4852846d1e72428c37c86c920fa00d40fd93c08c831e8c3cb8d8b1c82180683582a520ad00d621881e3014a423c14e893c8047007c2188433214212dc3d890a5214611b479c84670032004446e8fa50ef21e040ab880d10b64dd405785c323f2404c0f186c9069e423a00fc4b70f62119c00c860108d611a485c8f3f0f6e425400f80c702ae23749ba87790f024064406885b0b8647e41a786c8803f12dc30084690f62119c85c846b1e7e1edc84a801900223eac01a8815003e4dd4a0880af203241040e0815d004620342e187088047190490087d51049007e25b87b10c0211a47d585f10bc6420c00f82cf05aa1a2c862401f896e180423487b108d63cfc0aa8fd921063eac40a803500460064008801f0ce61d4c3e98825101a170c27789d6904b214432091f90c16111240ac5f10bc612cc25c868921891ede00c801103c602bc059815702aa0abc15490831f563f6482e907105a258c2300c4b70f62119c2198019002242c423786011e7642bc3db909103c602bc059815702aa09e415782a920fe3e9c7ea905920da362c8fa940c8f6f178c2fa86db096e10cc3d890b10e0242ca3d8c4670bd6178c32e46a78d4e4faa3d0d5e71ad91e363c693fa876308ac11683b08f370c8494447338b2a1efc61344b7896e1ccc269c69109a6173486144d39c1a382c2d7888a896f134c3cd84eb096d134e26987a1101a1de442888dd0972309a3d0c5951aad1e6e2e184d3101a19044ea478d819a5222269c4b70f1a13cc269478d8c0e1cccaef88dc89a7181c39984b709a613ac447889d07ce1654b138e330cfa15743df472d8da2583a269c0c70e5a0334269472d896e17c42f1881489a712dc27586070e66134c0fd859c89a710d421884d30e5a1cde68a88588c0f181c21885c90b9a38046ff888a8e6712dc27987088e5b526c4ea472987d21082384c6c90df355ec4f346c9912e02044c846a7a46e309a321c59d111519063bc885127d6142c8fc44b7896e178c2fa89c50db61b4485f45098d9605b475f44b7896e271428b85eb0bc617d436d86ef0da21bac86b44b78c822704321859503de271c35389c90b7e20343bc885127d623748fc8c27096e1ccc28489c48c87169c4e386430d4f152445d936b13891a462e78e230d4d19063208691122a07d435386428d23169427689c88c87168c4e446418c821a44353864313911a9e2e785c70b96389444546918c8627242e78e228c8716542df960f101a1de49f5850b1389190632089c90b9e181a320d60f0da22712310d287184d181e21890ac8bfb142c22245db8cde19c4185457b8bba179c346448185ea098a221c17902ea2c5a220cbf7162205dc551443980da4df21e7c13f010d0dd602b83748793180c32b4375805a071c14a808c84d301649c492d104d10d9e1f694928607420479e81431fad0a861f2867f0b0e1c4a134c60706e9056e304815a84af19bcaba868884a7094c60e864f181d094e32886551a19075618e94be82b70b4c14792a6800b0014027862325090416249943c81230f9c90c8c2680f316e438e405380b20a1422b400581223554002809109ba3862002cdf7000a19d40ea809100a6010403784852b7605541818d752bf20962029c0910c4e001435385fd00f207541e683c300a634e414f8657104247cc08286411c95041617a884880a7024400285fd00f20754414810502b634749d48d4f00a6496c411938b061e1bec1298d5080a701e40ea8d931a4a11646a0848100a5056e03c85fd105219d40ea829f2716208c92d815b2752386c03c8d931b6601e40ea83650a5a1204706415b80f207541e683bb05d6095c6c08d931ab60d94a3d4105800a01e42fe8829012219340ea82a127162084418810502b60bc417a89b31ac9056e31380050d4e360a082c0790c9a0a849c588211062024431380050d4e19ac0ea81050d3e0bc417a89b31a5d04160ea8079000a1a9c9c5802f0d2a0244412874b02b628d40a188211062189c33583cd07861a7c26f878d05ea04120adc3cd078604f40a9884301160c2c02a810593663642048c0911c0d001604882691d423b140ea80051a7a31f41678df91ae200d40ad8ec11cde01e42ed84b30e521f4c3a986731b36055472684f70e3a3b42002c1d51bf235c401a815b1d8239bc30e80790e120a7c0a2800527163b242ed81050966393c39492d1108504166e684eb1271001630081d51bf235c401a80791046209492d87510e960d9c2218dad01160b3c0e0800500ae035c6f081fb02ee04146e0415b9cde07546fc8d710c3a01e4385815b0966505c16783c91a7a0f3c72784eb25250f3e0a2828500b2210c3a287430ea247cc339933d1b36138c76443c983aa4d62134c07903aa1c2c384822f0866341c1348ea91dc637e430e8d7915ae17e473b80351cae18943218ee705ea) (ReplayFast.packedGroup 6 0x18746e640038fa2000c9664877801a4c7a43ad5f110ea3cfc142907090eb0a7c1438f328fe30624a7446b79a2a219a2fac5a329e517c628c90ae8bd70caca5245e38dd6525a2e9c7fb0fe1004600888ee81670cdc35b401181660044b0585b90e423ac44dc459f87f6168c2c38b1689c316246ab851f003110ce1ea843289a71e0c8f291d9115253c2219c381081d10c6a998dc4803f16d401a401987b257a2008c8d70022134c4d2843109c2167c2d185c110161e0c8f2801f00322544219840b12da10d6083891e88673714483401f91ae134c4d284e10b46170440591e50b3e007c008843108663714a5a89068867235c26989a50b46170440591e50b3e10d46e28432886b235c26989a517e20042219c783086610d445684012a4630942d989748b3f167c00f801109a626942c085891b1e24022cfc4e1124e100426989a50b4a004421884330b824a64405878323ca086410b8d61020e066c37292f512f20be49d089ed05ef146483f401f89a6269400f859f111e161417b889d002210c42d185c1101647946e2955510fd167e00f801123b621d217bc01f10ee227400884d3134a10042c38bf12c3a21fa10ac32307fe52fa00fc4d3042a007c4d6897d0e3a436a00fc4d3134a007c10a8431002200644a891db2b9e17c42f585e3086a17d42e98e6312da267c17b4215803e085426989a50022476cae74215842a13862698011080a271210ac4d3134a08542d1859f10161e0c270890e8b3f134c2e089a489c310c400884e125e9085626989a5086217c42f585e3086610d42fa85d309d2167c2d988a51aae202c3c191e5119608540868ec712e9085610a8aa29197134c4d28919120d229646588a523f622b24e6c5a31b8927161f59394935b35cc4cf481587fe587217bc4d3134a168c2f585f10bea178c2e98431086610d427485b30b821bbc40591e505ee371440a42f78862402c7f982f70e31006600883eb086217ac00c8403058a545473c40198bd60064938497d8bd617d46b986ee92bb3fd4585916892a3100c91e494ba0ee434c17d8fe0923f2f5c84348e581da0b9246bc4d30b0e269200fc01f11c9222e0b682008023134c4d280110b46007c46b858707ca222c2e048f787c65062008c4d300221f5638e93d48023004426989c5134a161c48f880d10a223dc4a8895d0da21f5495748f789a626942c388f7123f1704b0f85a5123d23de406885105420f94a4e89ea851f437c47b828f052609ec88f48f791ee09f488b493581963ed248cc3ff1b8a249c40a8c1e8f7b0ffc3de4259a4d24912008c01112325232008c919016e0e5400885e304b226b44a58935148a25f24e0c12b0611248e93482a09233134c38e49158b46586a3eac4eb0fa910de1e68436905320a434449138b1a13fc0bc94f691ef444c140914890eb007c43a48ef89a62692468c3eb293e55ba445c88b1019214e7b988531efd222e42888f70e2100d6093803490db567ca86485388d23e2a321c0010c8637d2352c3f70821190e3568e0e89c3041c2054437800a0b9a218c43709c2190c35284f109da172c2e7886d10a6222c2f585e30cba10cc2188dab1c211a962f585f10d4a13844d285c31016499421984352a46243a321c5f10bd61384352869509ea269427792650c86573c2e1880b086610d494c95231225190e2f885eb0d4a13d432183b92ab9190e2f585f10d4a138427784f52aba0eec1f68642904b0f8c16a82028e2f00141e683bb05cd19061d19418886f1a542f885eb0d4a2094320926509a6269427585a3086e219c3f986c109a626942d1842513a910de26989a5086e168c38b950d0dca4c6440289228c83499426989a50c82273448a85a32a1a218443388510fe61b044e091db05422542412c64111a213ac41248d18be217ac352926509a6269434a88ef17ee13cc2f885eb0d4a499434a88ef0b464a642e083a30802203443b88d11c7624625fbc4d3134a190448a840125312fd61f6841a902b205444e4bed87f20f649044be387b638ca58bc3db23d52b5e2c383db0dbd2a8e49195a712e9279ea0c8177286127863f78810938b119c4e249d78a3e103a4e7d5c5101927262a790c2938f529c40648ef8b121614477458f8b1e1b5c90649c58aaa19021aac3830da60f6c922835510b60ea471e4997a46254324c8c2c3062e37924b9c393016d25961fd896492e3166ca8f496587aa55acaab49578e4a0b3249ec6eb245e358249cd0f121ce0a147aa48eb872a02da3b3c3e10ece52da463c9711b4d22ee90a8200916342fc849834d20b522a60cd86e50a81225e42894b690db27044e685f10bc610d421b86890cfa384c77c857e90a7006400892eb037120ee0678fac9053476c3454825803e23aa40ac927021a25e23eac7d513c21a0c4b247d58cfa19fc4ab47d3a4e20aea3dbc40528b51ec61f594a08ebb100c964475390761d7408a47098b6216642e846098c1258b237cc2d127991b2616982648d230b4cb1846738ac60832320c6410f6242e2320c64108d210c48514641886642ba303d0b908d2428a300c2d11f8d12de8a6846b22a5109e31996208453428c857846b1e7905be2718f848167178c2fa86da806b101c8f640238b5e15fa00fc4b7003e181c01a80230d22382a01ac4331c0e11a43d88e108047008c21a84370b9217342bf40238d22)) (q (ReplayFast.packedGroup 6 0xd3c1a590cd05be417a1b4cc7b06d219e45368c47025a33ac0778ce10b0a036c0e58cd107ae08342d283f913521704a9286df1a6a205c08383250d2a1f2c1848c0104d6110c63e8181194e1af62198ae08cf3072c6688c47065604b467581cb15ae33421b4c12d19d6476c67085851b1e0da4536443d825a33ac2c283698b4a072c66883f90b825494405810723ca1c6c34a86bc825b072c2cc812d087a1c7c1b44483880e348221ec7b5194e072c668812d0b32259467485ad07531c7c2e8439187aa2062096cce5039633442c6812d15c21ed42a48ca719d21bac423412d83963344498885b0f960f6c27a8a6d0b3226a41c695a92ab6104c72183f507522ee41958c7b264e512c2d88c470f9a04b465383f318f90da657085d10b6216b45dc81bb19d2068468e429d87f655a20e5c1cb14da0a7427a8cea853b16e414e42fba4aa10920e5c1cb19ca34e45dc83ed1352100417d8ceb0b3208343da816d194e163436c94b710ba213c67491e51ac21b9427694bd1a450bee69c8bb919ca16ac2128d39177216ac20081cb07da202c408878323ca1d94933840b042e1cfc6b0950d18f6041c0cd8c470dca1a54a8a8c0106d20bec6704369819e16a4a938ce91d3e336217dcc01188e4944063952709d633620e5c1cb0b320a7638e843c83972b8469c8bb907da493c10680c702da0da4675839114da53f46708585039631ec1fe8c1f2b72041c0cd95cd25321b9434a82fb29524e849d5933520dd072e972837d0b0a0bc42d285bf10162034407878323ca1fac3b981cb033e102c6b0950d0dd229b4279829d19b219e425f43919a722ee4570836919d616941f6820d02da170c405880d101e1e0c428877324ce31eca2e8c0127f2329c1c7d4b719c90da61f6820d15c210f467285cf0da21c2c85f836f06d21afcad7905b212643041c786ff21724c5ca1384832146127485783911e7910f605b843d15c20e546728ca70dae493221ec0b706fa34e45dc83ed087a33ac2cc9479041a05b427a8a6d09da16bc2e884f119b2020c0e78f490ede4dd43c191e50e7e4c0a21ec1c10b7210f453684f30a531554861443d9a722ee42d285c3101e1dcc40591e50f06070405b837d07da07cc09e8401081654346b08c25042e041c34a86e519d2066c9d0843d08c211746708cd908c6166c25580830a52073c7c3816d115a084269cc9a90faa34be1f6859928ee34bc1064d338b421092697d619192e361a4edc5a524cd26ae1ed94df0821269e1ec80cb253e58023e8c5a30ea7160c93494b68c9354945dc44a5858a0c1491187d105c911d61c689da853b129425387530d3d0a6e4d383db07f6168c1848c0104ea13cc32485c119b2202c40888170f0647943f487cb23b23584207819b05360a744438474934f0f6c1fd85a3061201ec1358077180213cc2e08cd91016204440b878323ca1fa43e591d91ac2103c372829b053a4e8423acce90a3211d235ecc7b25ea3344162830b080e2ee42d585850b82202c8f28d610dca1e0c8ec819b027a12cc2dc86bd29e633a235ed3a109aa398a33cc43b19c916a62d485850b8210fe40591e52c0d10f62d1858514da170440687eb101647943c184b30b7226ac4d38d2f177207c42008217081654346b0810902161cfc0cd819d020e1a54372862d188e4e8473180cf08ba128c66c87b3097e130421f843d0d7a19e4a7a4d2f8b4616142e0880d10a21de44d48d3316a21edc0978ca119ca52dca7c8d2e9a67033444e8ce49a5f329c9e28c469a4f05b43bc93ea8eeb073c3ba840e9a4b0c7c2048e6a9a4727546238ce1027a1664a8c94f918f6213c42d926523ca1f2c5dc950d0d2a348c66883ed080639d473895349a470caca34470b994e339434986d9217d10de0028df7086e37bc38582931c211f8e01281370fc534862d893270022088268fd26518f51cfe205873f2946543268ec5170de61bac8264d15a8665062423c6d30706211a0ccc1a10331341e051809b004932ee142933c81b30b5406c4c97817a0114008472ba3da12061d9820e879f0b1464b923c86d70154395402980aa00a41e7417fa7d605fc46e42df808e0b7c1b59508850718b41418480802300448f74ca180223a8a63ec0112bdd3036008929697ef0044ad24be5802256ca5ebc01117c92c5e0088eb4961700447784aa3802250a2177c01105dd291600893f68d43004435049ed80224b7209bc011026d27ae00892728267004409949d58022351a4e2c0112a7126e600894e2935b00446ef496d80224ba22fcc0110bf10096008802480af015c0e38086834b015c0e1815d034a25b24d2c71d0599267e0aa92168723016c235860f0c6600b44cf808d070e09041c8878e933f0e443a1497d8b0e168cae685bf0746574a4bcc5872bc925d62c694f692db00b402b808c924f48c46b0441d8ae215dc20e8e46905f249c4178c32924f1a0c33f8cba8e171c2c3088688923f1844345491987ca2e32487c63f055a4a2a483c0af007e0842480c4cb25f1118e2318e2491df0e4c34948d7852609ec72b48cb8c520f2243ec63700ce21f2456c157270903ae0a080ea915300fc03581d1015d05a60b28169114b0ecc106489d82ee07fa447c33723d5221e22f93a090ff0f141db837081d70a4c168888681bf004406f80ea8887004407393368883110c22047d18022) (q (ReplayFast.packedGroup 6 0x22bc187827301f50c3e1c9938284e724cc118822f04e639dc71582811c8909ce118822f061e235c71c40fb84e623541f683e912921be428f85e50bee1b74007822f003a12940ab80fa91ab252437c8233046a0f441178ded05a637d2457c5ed0bca197a434c6830cfe277238dc67f1351129625282d705aa43c2252cfb905a63f0a139c6f9115e235405b83ed07d209cc25285e5046217dc11786dd10d224a4385d16b05a64442252c231045e1c6c38593df05a63d5c14290e884e7179400780210bee08bc13992e70dba129438d908d05a64192252c22f22d64444252903a91ab22bc21044a585a61292457c6f9046608d445783d1115e106c117823126c207cc2f2800f004217dc6f68df505a624a48f1827325ce1c6c36e84a5203922be20c83e9046217dc11788af051e53ac11782310a3e21a2457c41928e224a433f893e90d324e4434911904fe3da2453c12706091be600086f92449227e885828721cd1be637c871584f217b42f28231045e197c95446f987da0fa42f285f7045e1c5444f88d3125e24a436e86d30df1227e1f683e90bca003c01085f7113e106497388a70dba290244fc5f30462003c11985f7045e00749c1889f29d6247c07d8151210a425c82f9073219a0c147ed834d05e6259a453c3ed07d2003c010841925ce229c45789448df3422437c9060914f17942fb86dd045e4c4a38ac3ed07d208c40078021045e1c544a2892911aa0adc13992e711e6229a38ac3ed07d21794118800f004217dc1178715056e106497386dd148222be4578620948308bc98988de915f17cc2f2822f115d23ce2f985e502ea1a2c80d471587da0fa41e988d3125e1654479878110b61b4c38a48f38b2a17cc2f2822f040622be345867884e708c41178272913f17cc48f85f7045e3eb484b905f0cf253ac4a2834d21992276119823507d657ac60183d090d30a4413d8f6090bb22bc0be889e85db17cc2f28233045e539434482ec908f05d4479481984724432400d051100241c413f905c8fc717cc2f291db07e61a24af547cd86560cdc4b1478989b64d723bec0a528e11dd62d394f124da2182219c3fb296e47fc219476f82ee05e446f476785a63e8a39fc6fd213d147e369851e8e371b4c4a244a5928a229c0ba88d4887b10f4252470b8da624ba35ec31523e104fe09f8f488cf3192482f82d12109192616b82d520a5157e0cb81e48a3f1b444c344a5846208bc82a906904f641ea21ec231045e3aac833438fa2ee1bf48e04389ac4a290433e8a4686ff000433a8da4864b49644a8429ba3ce2332108c013001203f2103c593019a56120e5c59302ee227421d877d0ef61fbc3fd84bf0263157c287412d826231ec0e58cd10422300418c812d194e0f541bf829b256504b60988c7b039633441088c010632081c0968ceb298a0c945708ce517720e242d284130a3e1092108c1cb19a2081c0968ceb0422329ca628ae119ca0c945dc85a5084a205c3e58d37039633440968ceb19ca0c945dc85a5084a202c8f2813118f60fdc2c18c1f06630be4a864325825a33ac1988a6d19ca160c0e58cd1026231ec1fb81290e464a642cf82f91fc508461988a6d04222b84052812d19d6081c2c381cb19a20cc45368159020e04a43244211839633440988c7b07ee04b467584330f921fccb0f8ce482630cc453681cb19a249940958bb907f204c41d983b707e2329c108867924ea02943e086bc842304c41f88ca707e6311c0e58cd124ca2ee41fc8c01064a0dfc3b38ce48263072c6689265177204c46008211194e0f541bf955b05371f0c428838e842330040968ceb066229b49328bb90b4a072c66883f90256081ca628ae119ca0e242c18425102e1f2c20992990d2a0a6a098c1cb19a204b4675926517720fe41038131135210f400680150422329c5fb8ce50336160cadc4211866229b409581cb19a249945dc83f9094a081c0968ceb0396334433c807f014a2b841c084330eea1f240b687f3042216046ab4679840e0562252c207039633441eb83d5188e4924653443d866229b41038131025626a421e8025013e056221ec33114da072c668812d19d649945dc83f9025609ac18484ef0d2a4a641b4c58519c10cc610381cb19a226a41b4831f06560cc463d8c4718020b1409883f324260b941758ca7048e19d41fd84a5177210f409b802504d60c2434a92a12a1a066c43487cb08662b8404c84dd00f910f65dc812d19d6072c66883fb087a375c670838d1c92060457044a5858a0b9412381310272101c18584a5200a1f8a1b4c1cb19a20fec0968ceb0b0e072c66883db1f010d3e0d095b8869704a49d842df880e049c10e4207840e2ee468f81cb19a20b7c18f831314da03b462342df825a33ac16f8ce10b0a072c66883f7069629b40768c4707ae3e021a5c12d0396349466842df825a072c66880ef23b636fc7354207818e04b467581cb19a2169410382df14da0c7c086878924cd0b7e0e58cd1025a33ac0768c4701de338410383130b0a0fe434189aa840f04b40e582070b02166c67082df14da03b4623868f0d061c8c86842df839633441ed812d19d610f436f832b188d081e0e58cd1025a33ac1fc836907e60fc41038c47194e161c16f897114da0caca2b86d919c90b7e1f88ca707e6311c10381cb19a204b467583f919c21a3c341901b1bae) (ReplayFast.packedGroup 6 0x9943ed8241059e1b5c0aad33b21ad00ce31b827b02ae05547d98fe105a200cc6cc96172c621e7425990ab24fa35ec40390c88d5f42d413d93468bfb137c1844481843e08742b184808bdb003400481bc8b1f0104a0a44e78b9e12642a9443d83ee26e4ad844399a7e53521e7c17d0b1d0dfe01c85fc846b0c5c11a436180b232ea198c0c706fd0b6615484388487183c121429b825a2d42139d33f2ad908d61f282d8836f00cc6f8418f8c22250a09cc00506c103e61cb92d8812f10fc2e1402193ae16fa007c949001e025c01040a984e640341799144812f17cc2f283eb2bd608cc11782e50bda08cc11783eb05ca031caf586750c42236404b8871064623f2010c949046608bc01095eb05d2477c1f980a9018e23842ca954511b90086007802112d60c844d440218cea25242f985e5004203e43444021929208cc11782e512920fcc47383ef12fe55ec4da400f929200840c78235036e08c40078233045e0a6c1e795eb05d20ecc1f980c7060a4bb447388dd0eee04e425584e709ca548c488429b910a19d42f985e5046208cc117868913760cd449b80f905ca0ecc1f9830711ce1a54936883f0d5e193415d80ab0ddd03e606380f90c42239a11ac235129106de11782330d7a06dc4738911046208bc93688610f0a122a0c7c021129208cc117818f046a22dc14d878110b6309c33a91df280a25fa14dc595046608bc46e8db5018e48444bf423588c61d9a0c7c949046208cc117818f08061d9c1f5875d0e2e0b942f985e5046204e434480f90535063e01089490be61794119822f0e36239a010c94906621dd40fd843d081208cc1178595004219d461388590ec2237406382e507de02a46da82351191008611981fb081200740078021045e0ba48ef80c7031e02a446e878110b647e4365872326251dd62f985e5046608bc470871b87e657ac17285ed81f21a2221ec233045e1af4470843d07b208bc1fd881286632524118822f0bda1c6c0db833107f621a41be877d12061dd43e69573091521a61ec822f1027103c93687c2866308bc11986bd036e08c446988cd0efa0e5c1be88df07aa0cc238dc883066e26a235ec3f311c917b619989a886631c6caad42ed8662102a081c10321aa08bc1d982330e3e005c17280970fc657ac26782ec820717b438f81028bdb17cc2f692ee812f17cc2f28233045e0b9404b95ea8207204c865822f20ca08c483c83b30be617b42f28233211a09ec35e82cf05ca57ac34484d1096642b4a2c81028d7b17cc2f2868b0d7a4342409c22f20ca0ecc2f985e5211a204c34590d105a61ab44b14813845e17cc2f2823305ca204caf5485d806638b495346ef8c9e26ba21ac4350ddd211e423911b05024592423c27b052644fa3b7c89d002d1d063a089da8ecf100c44e46ef9f9e3f7417a8fd08d630f544474415882a4aea32fc0831e91147e0ed83a08a13236434d88fc894b075c0f1853e86e70f642c9820083231ac4a8640a9815225fa07dc76f06e60fa44a640a9803a02a4b05898c8153238428f838307b20fec252401d803a02a40c880fa887b0e3445941918bca003c01085f7045e064477540fb803a03ec47040a991c200741fd837d07b2103c25287c30d961de442893eb02da03ec054949b09da27443d08958803b1bbc00e88e10a1210f41be83d90bca17dc36d865f0b2a103c3e1877910a208040b680a912b21e844d389d109f61d9a32fc6ef003a0df4ad4843d87ea54bc21e450986fa147c1ec8509094a0fd41fc952f123514261ec84a52af60fd41fc952f1211007600e86ef0a9217942fb86dd0bda1794118822f2b26197c333401d91c256ac1d983ef0812007411785088f9b49b43c24775925e24a43b7c3ef06e508d619b886e81f7147c07d8ebe815308d4117937a803b08c4119801d29da02a2284c5952baa51a436587c31a4e0dda1b9c235045e0dcc28483708ddf17dc2f686ef11c20fec117899d0dd653648ee877510c225243bc906305a223723b3d49b11211c6e3e0878323ca122a385c27b052644f237cd2552c091af638d89488cc719e47d686498c921d9c7d044a5a8a6103a24fc3d91a29122e20594ad2a1910f61fc890c862316940fec5870b7d06de1188233080e229a09dc0cb03f903ee07d885d118103ee3b78847130d02a605487cd10f60cb444c40a9910a26ec197894c803b00744a0896f065a25da00ec01d129a0c844b1401d86260c5c4dd4017803a03ec1d98235045e252400b8933072645e200bc40312d60c441d98235045e02a400b8373082e4232054c5ed04f21794118822f21ba43cc20b828f21d6198c1448f4d093e43b200bc5f70bda1bc4201896b062209e42028231002e008411780a9050209f409d93df229645b48b283950dd64ca40db899d0916127c2a0413b882e10f2054c5ed04f21794118822f2236105c14791130cc60a547ac849f2229007607d84030bca17dc117851f003a1b744a4897b12d624cc188823921e1007607d840312d6252409d851f0bda17942fb86dd094a105c9c194710cba02a400e44a587ca08c4117916b228e1c2c17a89970e1d0c3e2c39602827703ec202890c803b03ec00b84050806007409d89490d7a220a139c69512ba0be417a8fee81f703ec1dd9395129209cc2f280fb0be61a2c18784ed10d10c3e2f285f70dba147c77b4273a3c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x427484582a720c609e4082874524fa056c1329425219e0b3c0aa4105800642ac06b82ad1e8e00bc845827906d6115a075c0032156035c1568f47005e0aac84e908b054e418c13c81c901d61e5c3a5946f1fc215ec235824c81d70a542ea40d7a8364302027c2b30171000e001804f21921ee4860404f809e123486040b98172418a044d045192e3f82027c003286a435c380804f213a0224001943521ae17fc02680d701d602e483b82a921163d1c016929b29c212cc86786090d5a0b4c3c9927d105a208c34285d70cad03ae06b808b0006387470f82a9020a3d1a06bc0031c3a387c06b8f47017241dc075810588da430485a92e31aee148c263929a81d7022400194350912435a06bc00305b2022e05c90768113000c13c8089213a022c831829905023d1c16c90768117188c22c4089852e013ea1e90628007422c04490630c46000c96090c080073d1c06b90c9203e00ac0449063009e433c00190b50f5a05147d9945f2181000e0018456809f0224831804f17b64302044c0031fc2035c864901f006e022407590cf0116208c93e8e4102263eca045cf4721920a4c26f90b501161aac38d40eb9e8e432414980370d5a182493e88230af6022e23688ca811300cc83b90c90526180c02180890f2649f44168823125a433c35682d301d642d4314808b0792427423382a9133d03ae867804309ca11fc869936309661122044c2931c82201c3048fb3059e433c268932a8007022400184911e8d000e04484670006418c06b90c900aa050c6e4810504ce3eca044c00320c600cc83b80d72192407c01b808905e20be486980eb219e097c7a381430209097e06b90c925ae022c84e410581ae432400190630526407c01b86090f2e1d2c356803320ee0e146ce9045216a363486040eb8006418c019907701ae432480f803701120be4869864505e20a4c301861b06c63ecc0a080bb05a22174259844b001249c2044c0891e8e01540a18105219e0d8c7d980eb1b921aac23690d309ba42d2082c2930d5a036630482d310f1022602180d901123eca06cc2930c06050405d80eb05a2217435684b32696433a044c043006641dc1498363219e1ab430482d30f261ebc19e813d089a58bc30f80888007407c3118003006200ac7d98f4709221132001c0d72192000c7a380d9054a01b492c8275216a191403090d3020a119c9c88e590fbe3ecc41a8df91b0a433a082d27f09de58aa06cc0031e8e188c06b90c920ee362c3ce8751092224b493f844d219e12cc7d9814101760362001c623009e035c864901f02860a7c08281c903864274822800320ee362c3d1874b12aa210a001c2a3288601dc1378275216a0bc4312846d00050416a1e8105216a11ec8604105a87a119c14f946f0e864aac02a939081af407c0828fe121160a2c85a80d720ee00cc1aa906281af150c7a38143005601543a683550092418c7d9829105a202ec06b811505e226cc155909d04be36843c8946e81af02ec01587590eb61d4493e874701ae08ec0ba80288517422c0828fe1203e50dc2478fb300620cec83b828b24fe0bfc831428b867641dca1b8fb30176050424786150966132486780d90e9e1d5441887971b0a434c1458279054e08fc831433ba86e3ecc05d8141091e185431b803320c60f1c93f90cf09660b5406c96170e9e09e4418828b1b0a434a082c33b20c60414860435588fa50f219dd01f017241dc845943709be3ecc85a82ffa1820b4401b93651e8e0a440a2805b104e0aac84e825f1db1099e08990ce84bf072486087b9203d02e6019908a8113022484e408ba1824ccc044c70121ad00ce0458f47006642d404490ab0a864324301827b09ba24b486990cf05ea1aac16986af1fc2362c3ce879f105649f43d793630c1208f419d8591006e0d52044c0890d5e3f82044c03b006642d40458f4700de09ec11b825f05e6017c1338fb3007a02e409e848509ba434c318933d0f3a1e7c93e88350c12099486782cf065e133c17f808921810bfe30882ff0d1902e601d808b1e8e099c7d9803d00be00cc85a827b09ba055c8698631267a1e7493e860904ca433c16784cf01fe02e45ec426780be00cc85a827b078251d2045c08b215600b401990b504ce115a045c059006642d413d837b219218ac045933d1b16434c2728fe0811700b43ce91f324fa022c720860908ce3ecc1b190ce8d5f00cc2bdc4df2169115e26f8fe084cf0bcc01990b504f6115c30490cf0af6099c864457b80b209ec315846f109247cc04542678066099c85a445780b20f063c791f3267a0f021bdc033216a137c7f0827b286e3ecc1bd83c189ba434a1bdc631281d00ce13d80670dde1abc0198f4708d642ac86094371f660b440a286f721a6115c1e090ce80671abc23386ef0c6e019c13d875d215600ec30790c100660dec84e87750f3a49f4a06860904ca50947d990cf059e435c267857b284d1dd699e8d9921a6138c7f0475d8d5e119c9db86ee8e37138c86946af88a21aba377d0c90e361bbc9f98e408e37432431b827b046e097c233846d08d23d1c85590c100661bbc02180891c8201a43c78fe123e63662377d0c91f661bbc233846927c242aa377c63700ce09ec3778f472792022e01686030e861e3c410808b254e0cbc32b46ef8c0618dc13d93c90f1e1f3c41086570d5a433c49690ab0076) (ReplayFast.packedGroup 6 0x31c2c884be8c1f10a421680cd0b2612fa2ecc58b0bb21ff424b45d9899e163c2648549085210b43f487ef0c5612fc06380cd28f22282267c48f0b1e13242a484f1085210b44df88b91386162c267849711d21ff42ec9478891f1324278848f138627a42a488c30c561f9442887790106163c30788f528f2476c063895b065e188a307c9e91386193c4618083027a16546da93eb11ba54848fc8c27131205b4063895b0d9619d471480b50cca3cfa247c561091e13242a484f1114223a42fbc62b0fca14363fc8497885210bc24b448f8b1e165c9de816d23b60cec2648549085210bc2c6850f0ffa1fec3f488550bee123c28645f789e236ec4a7458f898e2652264c4c9098e26f426484c709e2186c4d844c989920fb42788657096610a431290a28a1b18ac45144c989ea195c259850d0d42132432b84b30a1a10a4278868d0d4210bc21688730cfa163c30784bd074e22843f68d730f6616ac2fb46a1913623fc214842d0f191a3632b84f111d213244e546578d1a195a307c42908560704307468d89da13c44df861b8c9e10a4215861a8bb31fbc06384be898f176427684c713a51a1613493ba8ce7118c2bf465789da277a312d29b28aa584219ec3f30efe038410680f3067917662ec86248c9310a421794b70db24b12307c0831e7a428c30790ae8c5710a421595468c53112422380092bf1189626389e88c4710a4215814f08e61f9c3b1461ba14642e49a990ae8c1f010c03780ae8bff060414b44c9885210b426445f9866e4b6a2fbc429085a245c26488ce8be721445f145e58b320fcc3bf8363041917661ed85910b1d175e1fd851b885e10ac37594d90b4e146a2c7c429085a19f43df8e328af715947cc44cf8b2a10a421786d1099e357a2b0c595085210bca4d86d125891486217842b0dd61482243c5ab0802121c6124559871a0062243c78724a6121a2a1c38d2b51144e19b85910cfa26aa286c5950b2223b2284c67d184d123e0f8848e89a307c44f1848f8b56123a267d4950ef5132633e8732898f10a421786d10b1a4b14498448f8b1a123a24bc6d10b1a1432089c1132159123e214842f085a1b44244d4950ac1121e217842b03421472241c5130ab2145223ec47d232e11ac8d6447d88de11b48c342ed8f064794176445787ce1762225d4b712ea21642ad87f30849110e35a88412a1910f617f93cf01890f2662b8c332af62c8213ec27d26a10f1e0218497276905a67728202802316dc255859b04ea05a41e183bb04420044106416983e605a42bf43c1abbe357a1c2c5851aad0dee1f9820e86eb0dd41bd8a8b02fa2baa1bdc17502f22d821bacb39159a05dc659436b82ae00f403492ed046622b2130c2f300be0982152c2a50b1d003e007843c86c7003c64b4355801e341a19ec00f09050cee0078d2e85ff003c22140df801e037a008c00f00210bbe0078ca085b3003c90342d1801e2f92153c00f162d0a760078b0a852f003c5514295801e0bba149c00f14890a2e00786a08513003c4f64137801e04da13ac00f13d504ce007813284d3003c4e24267801e26e2119c00f13a908be00785f8804b003c012406380c64d42007c715001d040e2b1822081f71e442b9401d8b7239aa00bc72722cd003e00e80170be617943f1868b0e3e08bc868908d20ca0b4c00740178fc6005a00ec01d002e08cc1f582cf018e57ac33a800f1bee1dbc3b381030c42142200ec8e101f6099c00e88b711ce4dac4da40fb84d20074473893307ce03ec06388dd0f02216ca4e89b481f708bc13a839701f61df43248ea7110909d62f285f7045e25fc36e86d3211241847d882d1001d09a64708267845e1c848469065001e0b441698620846708cc117936d002d097e1f8886a846338cc118884e849b19f40484231a3ca543a0e4c84720c9071e1ff85872c3906de375803282b724c414e884e82ab5264b03413f833651ca082c23920c103ae2c389aa81af3f8c09f8fb4817342347a4828520f1023692c93ac81170afc02082b88113017405d8730809f19cc1104033a18215f486d400380063d1c9ac80031e8e022402790768007022483b80032156035c84e808b08d642d4860908b0066418c30b84868117022483b80b90116411406b909d011241dc02c8003215600bca1682b1203e070c8458285011a1d143a1925b23e6364c1b090d721a64ea49e98fb304d2433a045c0d7213a022483b80eb0116418c30b82b121160d8495c90d281d7430442290b501124d9c83b40d7811241dc02c8003215600bc144810501ae1e8c3a587e1011a43040e39045108a03aa082c003215600bc044907708d642d4860884509be41148458ddb1fc1035e044907700b20a240aa8105216a137406b4155820a42d4044907709ca434c1b0908a820b022483b8289269d03ae8e390b481af41dc869894b2841022e0458089800642ac31f80d704f20ab415382ab1e8e418c845909d005e0224233846b216a430442284df208a3f840e3946f0e8a49f4a12942721ad0226075901f000642ac06b82a720c6183c1568f470556427484582790462041485a805b036e3ecc044874524fa0552044c003215600bc1b583750111055600190ab01ae0a9c831860f21160ab47a38105216a016c0db8fb3005e0aac84e827902b6099486782cf295d041600190ab01ae0ab47a3802f0556)) (q (ReplayFast.packedGroup 6 0xf6c19b84110f862144719949d1a1d108e1fb8c7682932b740a4856f0a1e13b4211851d26d6343a28eca691c6214722edce3119b917665e88e31178d163e1978b228847143c27684228a4313b4287442396ea29a45b3867d08462c242908b6714d22c8c3478101107514868fd8b2f080619f41629275107a213c71983e1167e53241c994cf1631108e6c381070a420e9634d82fd8cfa0c8c21186b3074a0e8c17e41cb819a072a2b7c14916b24dac67c41498b1e176428784ed0a1e15bc2fb84f1025a3354534850f19ba100ca3c80c70cfa17ac2e780830c9e052485d90b9020e176c30888288bef143c278850f292215445e18bd1178e19f45e5929b0da210ec8c78669231517aea6394b28adf29a42789479018e15bc2f580830292043463b4149881641240a445eb9a1647ec645456f97a22f1c2b78b988bb3143c276850f09e233bc67a8cf90876174c2ebd45525364c922e9d0ad0b7b173c851458fa4ca143c19d8c8314d20cec680858f189a54642768cf48b1f0cec2cc91db06f633d4063856f8b2255da2b4c3370b3d13ee1f284fa8ac312bc9fe454fa40606f2290d265165d14769b58d168a370e4c70b450f8e3a272227dc2fb19f1133e07783e50802161c2e09299101620348f288511ac2580c38986bb0c5a181433b881a89930fb4aae44c7a46a203225fc71d2119123e2c395fa8913161c243c9c706211206621831518ed11eea88826f00ee4de2081d3c523fa53140c4856501c20a5408183bd02d60a5a216c69b085911c639b8e3280430e3401042fb85f65272087c05d021e1de442880ef07ce16549f582031c660574018941282f736dc0bd840a887b16543bb884f104a309a217c9cf0d8105ee07786d300ba501490d8ebf10b205740bd8761034e23749dc876a885b0f6c19084228857187c22340ef8912168c0778589085e10b4a9b92b0885319f419089aa875b0fdcac04225880a16d424387b681eb16d4134822481c7038c07a8024874f11847cc42ef817a079c956803d004908760c48749298a0bfc0d8809303cd0046097801081df03bc4718489099e0bbc45a85870b4611c4217842d043a0e9c6b984be874f161c214842d123a132448593e3298a0eb448b435187e6530a177c4cf0b0e168c214842f085610b421e84c70f5616fc1d3880d10a21c4424094fd1bfa3824701847b2bae49fc6f5929b05de36bc1a8890a8903161c2df880d10221fa43fc848f05de1202247c16d091e10a42158dfd1c12380c23d88932a8e270a263c4fb0b0e168c26344fbac1626da267c5a3099e278a263c4c70b7d12fe3d587211c41123e214842f091d125e23093a0891311c44d142ef8b6a10a421587b7080a588c05e822105de0124851852f2141121e1b182208903125c48e443d885e10b40f885a50f550a2628181b3030a43d210ec5a5051103be47180ef043a13ea1d6c0c7097d087623885870b2227620fec11b090103be24384710b3607f407791fd12e23b2c0c0821d075a24942d389e5131e07c424443ad82da14741d6421d841e0ecc08d821d0e5606b421e82948237048408d8024875b10bc48e8975121507f60fe8486851307c428d41fd83fa224c9f184c9110107f628785a10a4207f448e93e323b63b2c4c4895b07c20eb414489b6875b161c217842d06561eac1d691ea83fb143c29085a123b64f8c76581fd09922604144890a83fb161c217842d03fa19243d58817128e0eb43e585ea8513101414445218a1e14760f885a10a3710b421785870f55143e23893e3131e13244f2450d880e04cc10e44c98b1a1922244c429085e10b42c686d90911123e2c185bd0a1d121e2438471118a13ec2c188c2890f123c24384c90bae2652268c5870df2491225fc4bf0b7513260d084c8897f278425f44c983361e5448e448f891e10ac21785a10a3a494c40781fc89871bac2ec448f890e11c44f2443d8ade10f2243c471090e123c47d89250a1a130c28d8894898711c429089d90b1a130c2b18569099219244c744c9a8a210a421783f12b964bc426487f70a1e05b41bc8209077a0f1406d93c717ad132628b84d10991130e2c68471085210bc2168d8f12c21a0c34e898f07e2389c107816d018e143c2e984c28a4311c428d889510d60fc4489898e8a37163428b8471085210bc26880810992263c3fb81790a1d143628b84710852153c851448f891e145c268448f8b06123a268c471085210ac7048e032b2e37f2267c425098f14344064471898e16342c784c708e213ec2b084d1099d13ee24783ad0a351326217842d0b4e1eca263c47113c6131c48e84010a35131e26484c709f611c4b0c833b033623e4290925310c649949aa88da898f131c4db45d9870e1c1227dc4710b4e16ac267c8f906762482264c4c903de165424744c988e2278a247c42f085610b42d386eb0ffd11c62388561133511c62478471099213d443944c9891e163c214842f085a1664a3c93bd018e05b427a88930b1612fc2e9850e88e3123c26487fd0fd2133c23884f5111911c62c7848f09e210a421594fd111211c4327889a899f123c47684fb10e51326264849711e91326247858f0992274ca7e88928993163c2cc93bd02da10a4217858d0a1d123e2648549091e133c2ec89d30bee22fa2ecc4cf0b1e13242a48429085a1764461862b0fca1fac30788f528f2) (ReplayFast.packedGroup 6 0x126443a4785961e526c5f5477f8c2255023bec3c502d625b23bdcc1326d62c523bac5e124711dbe34986668ecf14043784763848a21fc909475d85d6119c344475982863f4a3aacfdf2112050c7a2424984920aea30ec5b3044206cc13a45d98c3a17623a8d0b920de0a1c8404737aae20192399c2c507d6534c92541bf837e3cf2272c5dd27ad11562bc8454864b139419246dd8b0e12342008c1e8c0f181c85746c783ee49e235ad47f05d1187e9d592f70a81084610893848c3b319c2258c748bb32b043e88ab8899b45847c38143200d12365bd8815170501c697d80710d69119e175861d05c911562bb86c707a10a4e01280f3018903de2c380f71aae20544068897175503de2d185c110161e0c4ed8815179d039639990ca80cb176407b82c52b8e582c36e829324ca168c0328587218616fc40587830956388c2dc93090b661d44275840b2a461554083943b08c21d24266861f01c903deb05829301ee283439b8a7081ef582c14980f70b86202c3c1875113b6090e5958737190103deb05806505261b7407b875480cb571c36e834905260b3c22a846708ba42dc861849b091a01947a490ad0fba49f41219065211a093c0a281431f6a4bb47f147558b0e170c40687790eaa20545958c811abe2af23aacb5d19fa357c574475196061cdc5de474fa44e219a3a6c42524ae357a3a3c6952b29187e1f7920a82270b3c83282e50486044a301ce4d06e103de3a483ef2a5e54c41df8275049e03da11ec349059e09e41229065047a099430190ad0926432a139c4470c3e09ca3a1c2692a2d1d0619b95f48e7f18f42a046a5863e1a9239bc73729351cd62c4858316ad1cce23490b686370c6c83d46ddab8e1a4c36e865721b11b762c385c3101a214436e4731832615ac810471b88da46fa38ac14121191c161d993ec8def07dca5544558b7213f2229caa1161a4dac5e740658a2e114c22a863300ca1bda2b0c39d0d5e4c12072c56101ca00922b5c56b142227f40ba8a5a8df30e3453046ef87e60832357c6ef0d5d1b7636e930a8def00cc29890468ddf0e341c18ac88dbb49143688ca28d5f2b541c38c9e8caf1b4c3688caa85270a4c2ec46238aca500a2ecd60b14c115862b080248b1f55349f884a08b031b44288444b82f2112a23ec47d10a515864b684ac89a7159c06244a58ada3e6224bc0e106f706c435740f381c203ca149c37b052610042dc85872b9a4a64adc8c1f0dca1a540cd810727424cd439290c286f70a4c1bd85870802188a1bdc64907e60a4c2d291db0ac212942c085830b0a0dec1068cb501c206041ea838318da009495187c103621a543c191e50816358408386e5092d12961498561080216942dc87210d2643642d984d32a4a16fcae692992b72041c40b86e50d2a066c3e593a10a461b9439f86fd094a561c20944d38c92163c2d985a51ade134c2b2850308c2195a2c7c80b1aad15868ed85870c9210042dc87210b1e276c2058db70bb2041c0cd82c50ac2430cae692990dca1a549d084610a4600940c0816b077a49aa366c06f2b1917662c38c690d9a32022c7c7850f062144405838519e652dc65442938526582c5de91db17760fcc2ae8bc08527163c2ec86dd05260e742d185b907b61c8471f82fb159d1b762dc83490e424d5a2c7c2930b1d1766b0585d90dba168c5de8ba10b060bec1d186228dbb476c36e8c6d0f921fccb0f838517891b762c38bbd0d9b568ca5b46c18362533235ac4610a811abe0d580248abb1614368867d255e215442b88590ff61fbc3f985bb0aba156c26094ff1ba5195e01280e106f5188e2d985a30c9247f43a494c50aca038401281b108c2188c2a245ff85ca0ba4308947c85270a249e2829304ea06d4134896d0ac117663248297aa5e0ef4a9881af025e0a5c2ff95168b1f168c6658753193d153e1f987f08a1b0054004819482d30f640b44003a1ca000a25fc413071a2aca079c0f3004912062128d16800f069c98d800680ef01dc2a740ef94d203bc25f85d90d5e1204201858f07322fd4286865719d11abe3578c428bb312fc0778a690bb20fac35a951519d20cd45fe46b5897e29a437980331cd20c8c67445d9897e29a42ec8ccc8b1f163c5ee832f1835163e19a832718c514362c78b7482670cdc14d404f880e0b141f98649009e14340998295280e47b2027c1a90302013a357c32b065e3402350c3df04051a762d286c08d1b16942c287408cef161440a46579c5e310a2edc6f31cd200ca221c69b0c9e110a25fc657097e13b42ed8a688caf12fc07787b50d26422436986d11979176e67485db169919261f995988c574814312d30d1095188e3728b788c37038c928460fa46252da2fbc71d24c115662ac85f68adf0f9417d452187ca168c17d450f8cfa19fc62c4149830e03ccb1140ef95ba143c27680ef029229a4621884d19b903be28784ed0292183c0778a690ade14842ecc33719d115be2ec8cdd07f60f6c20887c310a238cc2b745d9866e04b2290c5210b2a176473683f907b64b6c2088cb725061f0a307d26501dd14861ed8b6716ea38cc1c68a7e867b166419e44238e3e4232077c52108450226077808882ff03bc0bf460581de1b32003c0ef000d17de07787ba8bd703bc3d4455981de1cd228ec7790f861562211c14914d2108c28e856f871a56a468b451d8846))) (q (q (ReplayFast.packedGroup 6 0xbc41a785091771117610f86e102b110f6093925f05bd103e39089c886d31bcc0db434f96020bc6200834e847b1baca9d42038f8210f4a5240d18032007cb058cc8803f034400c8af30b46007c032961b1561007e2dc836901a2006400f84c91519007e00c80d106d2007c54e8401027a168c45e82f10b122fc42e08c1f1562202c40683e30f061de410082031b6e00c43ca40d186d2499406880650032168c11e8bc92c362e3211ec0d10b7208f42e143118622495415040d186d2100c2dc85f706d200645d8813d05e210042e18b49133220342c4877917e256e460f8c3f2c020674068808882f7486c427878302f50eae48c87b685b71a0419682da80330da4932801885b70f5c43283ab05b50066207801908ba582c54d445d881e006422e95d9152511761d38368827348ac1f582c50272119c92586b5073e1a24151866f12a1103e34e880b081e16e439285b9027e4cd4861440f8032103a11ec23d1015103e34e880b06d22034428840324ea0b142d285b90f7217dc94e87ba854b0e4c9e5414b8d062e4200cc385081e204439e8765101a1fac00c85850b7211740a5801900ca0a945c4445d854a2ee2207c2a5101a214400c80652bb90a9600c82a48297033c340832f0982052c35984a30e8d0a9640585b9047b1f3427e41958656167a00dc01b032907fe50080d5142d04c61f982c501da119a08ec2c50d7900661c2960b0031044e1c695e88033203408980190fc6047442894f90ea22e2a08ec1130fc62f0208ac11d02460092089c5850b4a16fc00c8113101a2144096858508e5044e00c812d0fc6161408a8c3b0d02332c4058783027e36dc228845d0226331a08ac7e300320da41f980ed244619d440688510f21044e40887e9101a1fe43f5813080331f8c0898019081d044e3f18369022616e439285612186155408a83a12b82427a08ac13d05e208f43c78757022e04ac7f14113858a16e409e858505e21c942b083ef0d3a202c40687830fd6044c1d081ff213d044e1f78349211a0b3c2c28279048a484c17380c70cea044c3c787930eae1ebc19c91d92a4a13040cf84a7022907fe40591e50f060b1420581ff0916041c06382e502b2430c24d82a4881f16142d1840f2a520e3497f40198b4a16142e0880d0ef21cdc1c6801883ff202c40687830ef236dc0e281ff071a2d1200cc5a50b0a16fc40688170ef21f2c39b80192bd20f5c58e440f8b4616142df880d102e1de43e592ff07f6103c27083d715f91f8e1b484030fc601e493047e58d2a27023f1c3690b721c74a63949307d21a3c868867d0d0620bca028b248fc3521c92242db9ada035416d47b78b460bec5e243698f6e31cc3f081c706d11f863db83ff2c3a33823e4c44b17551edeaec87b70f920194616867d0b86203442892af0da230a23dbc7c900ca16142d188150b8220343bc87b68fb7033c9ff47c989e61f223e6c45d027d1f2603c85288f7f01f413347bb8a122a0a3dcd4f9156d14a62dc85288f6f0a6c6b68c46827f47943c185b32a4636dc6b08575027d1ece1ff8a948ecf016c3b3429392da0a4a398c1f728150dae1b5932a815b02b4398472b863e1caa056c13d0159153e1cb854e8f5b184491d460b80ca03ba1bfc60b06fd04e691582c5080656c41f581388f1316cc3c441d587fe07523b4c7171ca100de01b87688883070422040218b0e0f6c01044bd8d1e0e2452a916688e719f4ac84131887611cc25e81c302611e560ae808881d70fdc0754791a55e1b44665478581aa28f239bd5ff168903ae189868301d5134e0bb8caa83fb16d414481fd01ce036c08d8269043d07f62da82890e6e07f4134811b09a51d461f9855d17791cde1f8818d04111cc63958c87065e308a395c323062a3142269d1ed077e134c39540ad866e36fc1958c2c80cb019405683a780f2531a192c403058a0e9c7cc83251d25176600087912b61126631e853a891b35748dd40ad891a126403c80ad0b461764398854b21851cc633290cb0ca229b22ecc73123b628d42ec8a268933123499884988dbb064c80e4499891a02b42dc86dd0e6e12642aa4737a0de42043a882850cca127479e46dd9462160c36e4731946a289c33b8a2e8dbb28d440a8a268bb3280c3a789cc891b01e4032948d00ca01e424680ad12e61cc2246c06500f24f544b980ad0b0e168c34985bf14364b544058a4905da45aa0a0d27f1ad60b9a056c06500f2531c05640f7853e0a1489f40ad81ee13ac0568665091a019403c8e5b01ee476cab8908d20f2432c1438140891b03dc27580ad0bb25444083848d0cca21d436e45d980f25622246c0790e6d05062c38d57101a214424695fb0f0902a6054895c815b019403c948d015903de0328079016e02b4a46879521aa42341f58421080a0fd4998907905ea03dc08395e3183e2e4a07bcfe30282050c7da8f49103a075c0f184a4815b01e4846806507d6108420283f50f2a03dc86a933120f20bd42ec8107015a3d241428587183e2dea2eccfe30282050c7da8f49103a02d4990849b094903de032807907d6108420280b70726161c2ec95fb01ed1d9e317845b268a0d82313c7670a811866720862705ea34aa1bcc61906f11ea631b845a8f2b019403c86952ade0fd42c392988f2319d4969478d8da22e9209cc13905c91e1e840906f215e4f7485e44998936) (ReplayFast.packedGroup 6 0x7e00f80f91ae61a8a11ec0cd019630ca07cc0f92c16327a00fc6b301f2007c11e95c9102a297a11ec5a3061e162440a952b1871007eb0580f9047a0fb400f86a2847b4c542d182fb195500462db83ed0fea0044a274121940a0a8450940f9ac160d5c07c8bd514a606942d183ff0e32219c3f981210e6a16ea0d2c6eb199903e61ab960b01f206946b9823c84df01942cf41a594c203e41ff81a50c1616242c041a581f2168ca958c3a81f3511c5a28103008f16e4390834f298a4f8c981818907e2084c28b81af2a5e54c414b83bd2656572c07c8047145609bc8798f6b20524f7c8259151034a301c21d8c0486af582c337835717aa2b54182825f0b46161c2188b5c86af19bcb0586e10e56161c2d183570e6e03ba1abc9fb00ca0d5c557472b8dc21cac5a24357862a0d5a395c3050e8e1a8c032872b06ad1d1e53989cd10c221448ed82a114791cdea999354803f089400f46e18b721c749ea830f0d670194351c0ef0d3b1adc9aa430f8b86202c40691e510a22734592830f0da22dc2112c59b277a0894107466f8cde582c34e83050b462f5457183e72b422ba234ec4ef0cdf19ec2c483ff0cde4a64a9d869b0dd6182c631467b80ca16242d1866f0cf61d3c4e6874d156d19ee40a8c608cdf0ffc2d185890b7e54ac94c880d0d361de453e88f713fd08f607785890479080e8f282028c971bac6744121a3fa531407380db024117de2c18a5089835814260880a8b3f03bc2c0d6052ad2202a260d1e50be90d5e2dc872101a216e4275855522c10d061f686e286331c741d7428da96e1b640be835685031c8c86c427f84fe3d54885828d21cd09fe13f828105323d8213fd13d04fe3e22153c2090b390a56a9e9182851703a472a421f843e130464e83191839087e6428d03063a30220b5c12b05160c22090c2950aca158c110821f077a048408d82a702d5069e0f280a51c09057e0af84010b56581c38c81a70dce0d043b5419988021bac0cc457189e619920b9c67b0ab1001e0b9800681eb12bc07a45578de64f6401944e184722ffa21cc2c509c210e208fc11f025203a404e8158824f0b1409344e187e61924076820909c2060408a443d841206a60c081a8835b03b41f98209030219244d681a982b208b40928024823f2f841a583bf035206b414a8267023d0f3e133815882d3164c0b442c18582155c15b42df8ff60f3c67d412785be101c09381a9035a10f413384e08ac3024c01245578c7e557a270c0a502b1060e0c1818b00491306199832117dd08b6163811e845708ac116876c894f10043d944a387ce0f94541448b89fe160221bc3e70b4e568219ec69b10d904e69aa813885fb174426c852a842b08542ab9240827336dc205815d0222001a06ad2950451034e351864b0bf903065448ae502fa2b2a05fc0c1017e1c72060c0bf15e22bec33e94b3017e2bc457d867d091603041b38ac50d36129a060c0bf059a122cab88a9f15e22bec5488bcd01a502fe56c848b15c2164409c868f0cfa384c27a80d50b3251e41f6833b1cea39c406393031c2a02fc0608fdb05fa0cf41f294f9109e215c8f287a729f62a54b0385af2a4603bca1d90ba867b27cc9208aa885fb0bf433e833d094627c219ed4f9109e100c93a42fd8cfa27cc27888ad1e82050c84240d58cfa04047d680d5019e033454140d593de03544f9413995b22b8433e859109ea04e419e82fd28f20cec06389f124822a5217ec4f5067a04e421b869b13f238c417e8a81020e361a253d0d104ae435221bc9f51c622a1219ec1390cfa164427a833d28f2031c21b9241157510de33e859113ea543c43088510e1a1b444fe433d867a2a148fd89ee867b38c40694139886e04e4253833d1531129e9328a80827319f431080c7027110de27a85d9058a100c33e859124ea213cabe870d094e52443688acf08062fd416283eb27f20d6c21b8aa681a716ac33e83e70a121884ad0884f10b2034c45587830ec236dc205879527d5129e5e68a8689470cbc84243798d6a0f141bc417f82ba05fa245cad50916129c2518ad88917129c24584c115ce2b8ca6b867d0d1e1382260c4a70916130457894d715621a3c33f84e18e3e4342260c3fb0b22582456f94d71559129e096848a893736dc3ca840a89172b642458ae10936128e1fd851313f1122e251848b0b2219f42538a911512523c1fd89ab06422a12253c50910b61f2c56a8adf0f36523c55d44a389ea2bea245c48b15b1126e4fd8e311511122e54c848b15c22a1c56a867d0802164c28487a1135618846b18aad0666031c55d92491549122e5438ac92af62b6a239c473167605e45b2447382ea05dc65a4305860a034401a8cdc815b02b452a43a38746217a233c5b9139100d601a80d1081210be2dc840e869f0da40774035806a01dc182c0d106d101de06880ee806b00d42c280d10b460c141a7812d0b76202c8f28076869f161466682f117590c1601a80d1025a0da42c2881501a216e42648c76806b00d41a78bd50b4216142df880b23ca334403bc9cd24ca31ba01ac34f0b0a03442d184671a022d6421785c1102a31344068c830ef2101c093803505be0b146da8571060a01dc656446797aa0d3e06885a3069e33342d18bb50b0a16fc40591e50802307ca868ce9169a041c34a8815085e31dc97a8c42869f16142dd880d10a2)) (q (ReplayFast.packedGroup 6 0x16fc406877910a21c4c412801c844b16942df880d03e20f9c17d83b1044908063688b4a8377168c03c92652a0a069e5de856f171504863ed95b7171901e603c80d1024210ba0bfc0e715b901e603c84eb0a5104861a480210223100c1f480790841040e2c39269255d03de9e880f7198a4592073c51706d1036e32c865b045d0326313853c806b0fa4152402180321a7402e401f8b06160200cc05d0022007c00c85b90042583407385a507d20324259803515f219f422b8a8f0aba2bd2064c24309de182a010c05d0022007c00c80e707fa07c41f4802101920e5433b8c6305861e845ba8189298a031c06d40c9896600d433b8af88043004402e801f0032039c088839507d200846898c590b0e0b0409080c7298a2d9a010c17f0042318c0818b22804305fc1fe85a500422dd42c481a7019212020d3c5892bf629a2010c39507d200842c495fb14d20f8c2c485a503e21a6c4e687bd2542218419f819b0ef2222c0d3402182fe0082088c05d003e0064088417fa9fa03ba088c111048504861f182c307fa07c4902884f10ae21643b687a70ec20cfc11a938104010446088810319d1044607794fd1699039e5e880e70cee2f1a073cbd101de53f40818b0881b753e41f2868304bd006600f80db096600641ca85b927b5036e00f8121052e017408884ef072a036c2d281c716d61cb468840c9901a1de4405878307c6580410080c70191036e3a48189298a036c07382ff06f6024c0f24111852e017408885872bf6205453d415f82fe085a088c01f052e0484008805d0376070408885890b0657248fd8b7082230b7403283fd0b4a07c440a83632bf6291c21282c307c6307cadc880b0eda04448f2815e86c757ec50941bb80ca16e48fe93e30ace53148bd8e6326824c0438e86db083d048614b81bb003e01742c380d10cf612ac2d980650b4a57ec2df880b101a214423181210b36494437b80e308c2548a16ec06509d6123c53e8a4314ee0c5c221429780ba004416e829686af02742b042dd85ba13bc5d8433d86c607aa16ec065075601949f1821d0b4620545118b912a562c3214bc01f00ba004414b80d129fa114c06894fd043a2052160c2c3062e1894150429780ca0a5c0e38b90852f14840e38bce84bf213c42b876d0f4e0cfc93182dc84870c14577422587ce169460f95b90b7e495c0bf421d8b12160c58341a18cfe0f9419e419fab5e509a0cec0f105d103ae1cb80a5048a385c0c782c080432db42c18814803f01740758011003e0084b0585a5033a2d741f382fb19f906760e3805c8207162440a40eb8022017400f80212c162c0c1f38bc109de11c45dd40218042067412f8d3f060a2b72010c1030b72067c393821d00424f8c34790d10a1e318c0758d1280430ff42d281a100422be20d0c3fd0b4a0c840d0831118bd08762d284fb189906862c1842523d6205c1eb87cb097d067e2d2819f03761d240c494c50b0e039c06d82ff06f6024c2df81e5102e0df43e59392833f16e439385a503761d240c494c5043a161c07380db05fe152c1bd80930b7e07947a4880d072e214452e8665211a0a7c8654103803a040c69f8bad06420fdc5508543179d067669f825f01a1040e081832106262e42081cbc1062e2e2a00fc5b901de019400f405d808e319a003c425101620343c187791b6e102c02e800681f310fcb0240c982da0322023c047020600445c980f90b4a067469f819f165106762d291e10bb60ef40ce830f033f0f9c17d8c74833b0e541f481892c46069c06d80e706f503e607c8011008e2e4c61085a507ca0bec528929d19224f8ca958b2c8207582c0088047033a16942c385bf101a214412181890206320469f8e490c1612d463f419dac162e520bfc05d02fe0802064c39507d2085c10c819b020e07940d38093013a0f142568c0c800f0f8cb0080c9040200c400340778d5225e2023c011008e0684182807729fa2ca42c48b930b4a16fc405880d0f0647943bc885112d2102c6db950d1ac223749f591f9184e02ec0cf819d0cd61b9c37480310d9e15620d0c077094e068454285890b022b0c0ddc4ef01a10686a7e80d12bc61604561407783420c1403b80971529068655d8225052e019430581a10b7206ec81f84eb0aa508961ab8297044a2a521abc2970c1639242d0858702da16fc405880d23ca1fe4b03848b172d0a5e14b8c21062231ea14bcb9d122a2e1207cc0650bb5011e07c804684872caca4d8c8081f313bc068824301f1040e5ca85a50205090e1828ac32bc61302081cc8129a20bea023c0470b72019420740478b72007e0568e6a8023582c00f801117aa31ba008c01f2c160044023810318d1011e02381039ae6176a023c5a31496090c63f8585008e019407785bb101620348f28779020653641d18b2a808f168c5258c232a56011c5954243a88e4f8c12142258b86182c594880d0ef2202c8f294d90c8231d207ccabd006a31fa008c01117aa004400f960b18d22af418285a3157a097c595874d1901004600f80f9044a2ae418285a300222c9c3a68c6a844b08940688305157e2b0c25a8ac0844b176c1f4822500ca0a5c25185a305f62b0214bc065061e0a5c2d1874d2a5630a2187cb1b0a422cb214bc3c114a103e600f960b01f203bc375897d0da2320207cc0651846168c1f282fb1901007e00f8bd501f1) (q (ReplayFast.packedGroup 6 0x49940038079003e5414008960b17590046003801900f1001e04480210b0e168c0dd80110b7e20343bc93eb009e0074003856b2a5630d43a68aaa809f06ec0108c9f14ae08d46534021802206ec59a401d803e182c1f584c71a75004600e82010376004417682c10042476c027819504bd0086010801105da06ec2d182c11756586c8ed8b868043161c0dd801105da0bc430580ef00ba168c2c385c10042202a02eccb1062230c2027c01105da06ec16091db03f6286452d8a390b060442023c46309b500862d98011058212ac2cd813f08c6118437b861a803b004427782c08023007c00881bb003900468ed8010803b499400e4011802204f403280210b721c742334021803200841fd85870b02011a010c00723b6007c003804f00422eb4a828b9e8043007c003804f0b0e011c4e380208033161c07c804680230174008801900f202ec00c80112c161f44572405d80ba06a42d183e1041d017600f8007008e013c071805d2a0a025c50c405d808e16842c385bf00ba202a071c4d1008d01768f285f514c1011e00380110c15007e1008089003d00861c28d331789007e00f8047173a0ffc5e78583004209bc003402180421f2455040478b46007c2c38104803f017402382d507fa007c4ed878b10ce536200fc0e300ba011c16a8a7d07fa007a071c05d038e011a02ec24301c6043410e82970c16001c563805d0896326a14bc4b3193610042d281f10b0613fcae68c1f25321eac37681090549038e121821d021a025c30580ef000e16942c385c1101a1de414b830f0b4a017420085870d620b2c1f6859b25321a5460f8107095616cc18684630dee038a165c05d157a112c6404297800e0174165952b1551090e2c395fb043b0874121860b000e27d4528844b00b9090e2fb80f8843b169410e8a5f0d6e371210ec587102a0872086c243021a019414b809719250a5e03285a901dd0436032810d0d1a47ec6a586eb1a25090e032809714d103465f18a6480cb03440328006803b001c00e8aab15a60c4454b4225a43e00ca10ec4891445083e17d89fc803353f400c41d5a4ee31720d4c07913ed038e071820e82ff28dc624417186460cbc19a8bd282730304269812782ea05e45ab40bbac162b2a044c4ef0033004406882c102fd004600380110b7248a42d180070022049c0d48589038216ec406885103aa00642008224803308740034011802206a42c481c1027a2f5400c8297177100662d18589080256e460f85bf0b02202c40682d50ef2022402e8815194d00460d48589000e070405d801100ba00641ff8224817716242d182dc811347943c1858903de0f7c35095fd045602ec0188171011100662d185bf102e1f2c40591e5027231b42fa8019048504e65e088151729022609c8088843b582c9418ba083ab486c0d4c29b060a001c1f581d5135a03b410481490351075618981d516520874a8d41d586260c142dc805d067a0c9c2d2871d291a02dc1ca867d03a90cf62778b48864f001c0088b0083ab07545884313800e0e9c182c305035a001a182d60b168909662c6825885ff0cdc20a42ed838201e2010c34900410b561a48018808f0d24023422d81ba08b2160c1c106090046093801085430e3c86742978b4604162188b92800f001c6208007020a16943a9801d185d087691889cc820b001c1008b88800f007414b8521043a001c15082c10d2604142c386d3248a422442782ed18e904161f695150dc62fec36981048583161c4c282c0854314841008bb2851b0c9c82940078a42001c533421d8a42001c100801d043a0a342d2952b0b0e23c4160428d803a08040038521043a296cae48486843b288410e8ba5160e5514a9642398b6603220d3c1a71f7e0b547db41a7a20e18048ad4103867a07b203bcb3d124e5272003c297040200742dc800729fa1324347871d291a0d0408185a5034e48fc03b8c00834f16e438e868f003a20bc86841038b721c740818bb10d0620645be407785424a74427956317d1001e00e80770b721c740d393570b4a161c28b81c11246001a0d3c2970b721c74a468201003a2c045cf83e316fa08e49d9828d1765040eaec8ba2800f16942c38b431326001c6604077abb20a5c100807729fa2ec466e831319b501de00e8587052e080403b81030b4a069c16ec5bf245a20320d3c201052e007403b81030b4a0bfc1008297003a01dc16e81038b72040c5e78353025a2dfa081c1a716122c342d0961a80ef161c08185a500ee0f8c2df880d10a252749028cc080ef161c59e8b3f07ca01da081cbab174e2e9433f86d10b42040a189c401003d0bfeb0d8b7085bb16941ee82fa85831694b0d95fb099d0a96336869f095220e214bd60b0b721c9400e86572499097e2b48c3884b31b64a5b92c30a29090e5d589cd00b908d62c483d90e8108be18983908403499400881bb8b0e168c12c41a7aa7e1de4406961e82ab04ac0ac412d8e3a523203bc6d102a900761a480212c1606ec00e80770b4a161c2df880d10a20a84096411187ae1b7c196829a80ef044461d858707f24a646238ad707b601da00ed26500f200740d395052c162e2a0d3c01d00f2069ca82960b163d069e00e960b07ce169403c950505f6312a00ed60b00f2541400e92650b46069a00ec587003a16942df880d10a20804b01401d80f254142c383e30b4a) (ReplayFast.packedGroup 6 0x75c72d928b20ea04ac322856c803b0c4c2b88727003a1bcc8e88f97053e45b2073c4f304a50016277822d000a06c40eb81db06f606ac13384f302b209bc09580e724fe091c99886651ede21d416a40e783ae06ac0d881d30301024e1f7828b049e5204adf407d8a96003e33282532195001604985b309de003c0f3800508c2135426f826f020a167423186f6800b024c00781e7000a13cc2d984ef0a7a1504281929b00fa039c17481530f7d039e27280e70d0e3dbc0ca40e78f5a0aea03ec5b30a7a140c2a0807d04ce055497b407d8b6614f42b28d8f0af215dc2ba81e7024a28cc18683ef072e487408c8270801f00142798093045a0784007826f0302049403e815901da13bc279815704fe1a4c07386932836119213fc39723be0b14998415789ca24ac334815701cf00241cb80e708860a020c0c267004a0ba435c8050801f13cc2d984ef001a00543a485032a2e09fc349877d077a115c272892b0d7a054c2ce873109ae119418587d2800b024c2d984ef000a060400a800f05c60b840ac84d90e5e1bdc0f082a68303024c137818103ce56d47cc804b032e15946c7426f88c2137c1e741819d8613bc2798093045a060400780250cd2093c1238464830313cc092807d02b20a8c9d4815784a611941ca87272195003e27784f324fe024c116800f04ce00940ac828b0096091c09584df03ce506c3498156801f003c38b85b309de140c13781e1030216747cc84d50afd09be2818749001a003c27784f324fe1c5c04985b32a2e1df40f383b5077a0d141758ec302a603b4acd859d0e6250ec26b926b02ae0e64393847d0291055e221825302ae46548d58f8908d609ba142cf89050a44f213fc5032a2e1df41da82e68127029c052822d06ae024c9be85030b66078c29f9517068a3e6422f86f082af094c221916280ef26b4277859d045a0d5c281809d06f6055c0ef8f9909aa1bdc1dd83cd00ee1c5a0abc1570a06027404995170efa0ed403b82ea84df09bc13f831d05a9119612984430e3a473a22bc3b5270d114e00383db08190bc62ca858d05e1001e0038b9a8897001cabf421f800e087a05fc007017d094e0038252859b001c1664443800e54f221fc00718b510c60039548885f001c7744425800e3a1a20fc00713411056003895e881f001c55a43ff800e29aa1fec00718550fc60038c7887c7001c5a743df800e32921eec00719bd0f5e0038af687ab001c67143c1800e32621d8c00719fd0ebe0038bb68757001c5df43a9800e33da1d3c007186d0e8e0038cb88723001c568438f800e32ba1c2c00715bd0da60038afa86c7001c5484343800e2bb21a0c00718890cfe0038b8e867b001c6274327800e3192192c00717bd0c660038b808627001c5ff4311800e3022187c00716b50c160038b6885f7001c5a042f1800e2dba176c007182d0b7e0038c1485bb001c60e42d5800e303a165c00719290b060038b30854b001c64e4297800e321214ac0071a310a4e0038cea84ff001c686426f800e323209dc3e30275097e3ba923a8267001c5a784f50266282a112c225217d096e7a481c32041090e38f94910e3908d6114815186ea405a05ec0bd02a255e2117c2c52b1e488a107c4ed2535080e1ec939b283d071e037846481cf0e6400a80990362157a070c13d01f2039c1cb854f031203bc1a194c50c920384079837b013207920afc5991c4d056e003806516b633fc0038caf24360b7c42a4077814a055caa84065800e0194673820f00ca090c59f87a109da32da032c065041e001c03b815f0b4e178c5b74077800e0fec5a0820329b1019603b820f00ca056c0afc3fb2a85056ea47822f003e2cb203bc20f12ca0f5c03b81ef03820fec37585a729b2056c43088670ef221441d8878b23f2057c0e3407787ae2bfc3758076843b17c4019420f843a083c11a824387f6556400384f516e508d61c183d507f61bac1c894d910c2218c428873b0da61c3c3568702841f001c1fd81c109ea083a10ec4f5043a001c1fd82352ab22dca11ac3fb2a8608ce0038b76843b001c1fd81c1041f330c4c58c3716821bac2d394d902b6218443387790f16057c08f8ba882bf0f9c2ca83fb02be352a100c3fb0a25071e369878c8377123436588091aba46f20d4c0072acd06560038801181d05260038cd6821b001c349829481f303e40a480e701de0fcc08682c50806545422a873301c20dec19280f9021a531c07380ef0a921c72086c0f90292476c07380ef021a152411981b1299a1a4c27884490cca1184a5e9323268612940348f6f217e21d4296410d800e0434349953d217d061e0038318821b001c08686e501f2052407380ef1ae6152c0c386932a7a4e7c3ba825b277e06541be81e304fe2e0420085ab2a010656003828f17fd061e09680f8821b03e40a480e701de0fcc0c3810d030204b40ca80f312da493c31181d329a64fba0cac18701ce52ec0774187800e03e4349953d01ce03bc2a5871d291a001c1298665218d04463078d60821b19241f9820d0412125c3114105830e060414940f9812e038e2cc80e701de16b42a483a88177001c6674097800e1a4ca9e82808113001cace4081800e269203cc0070aad01960ad8ca280bb001c040404f800e32fa010c00712ad007e2d385e28033001c00c401d800e4f6200cc4e1188900461d78007803e))))) (q (q (q (ReplayFast.packedGroup 6 0x6e40928ce102ce13642e781bd0afe14041a380b50cca05c40a54125809e13b4095841b0d1e04940dec04f17c20e2499385b5044206e42e790ba8373013c2da81f505f904960278be1264e16d4110812f02b2033c347810109e249940fa83d1012e02fc0dc8faf1f5a3e8c35484d90afe115409283590cc506e658e80cf0d1e1a0c7e08315065e2cca0b3ca7516be38bc62941598b32179473a412b809e4c9c2da822103ea13640d6815903ea013c2da8221264e13640d6812b0c3a13c49e38be124ca0f4404b84ed017e059c13b81b9016a19940df81630ccd06e612581b90d7e0dda0dcd373056d06be234902c825707d409583d082b31c7c0ac41ad8b9614aa0d5c04f0b6a07d49389291055217742238f6f09b2172c293412b8e3e013c993861d0b6a4f1c110926509da025c0fa8517025600cc0ac851f073a09e4125835b06ba435485b90652042436431682270c1a15cc35d878f0bd64aac335845b21a2019c272927120f105669d185d08257013c2da822117c2499427681f502ce14c436286f109ca1da4056916081bb0564663407780ee1be41c68b4501ba332203bc10700ee29b4670808301ba2ccc5ae831f02990376066822906d63ea203bc0770106027c06e8323210103765958c81039631fa04fc337029901de03b8a4b140e04ac52840778d3642f2027c04f01d2025c217809f073a01da027c04f01ba027c04b926503560fc41eb829508960c8c80841abaaf60f8a027c09f05f6025c1c8936b009d046e0bb804e819f03340678b1c821b0fec05d40dd87fe005c149409f8126005c04b836901262f54044809317aa02ec1fd81fd002e08cc24f8294812f35cc04f8549012d032630181e4813f06bc04f80dd02360284086804b2a620d7c09a861f0b6a137c2a080c90c760aea08dd531035e16d408d410d813e0374a9783bd2a6206bc0f395170219027e278809e81bb54c4529835f035e35cc2da872f04ea037417781aa81bb0b4401f80dc835735cca98952f077e0ecc0d781e71c9a0b94515908082b333646698b4705fe298a08dc72f04e904360508274813f35cc04bc09714a6024a03bc721021901961ec88bb0d490096277843e802f13bc0128bd524ca056c21f868f002d00969328bd509de06b40128077023601940d580be80ef009427781ad1d5e2f549328005017e06ac1d4838f061e14241f0817510b21d841028be10696031c094822d07660efc134815905ca1c1404f954a804b0094116812917c20d2c1df81b3036a09a499c83ce804b2f5493284ef035a046c3918025018e109403b862103174234190810482370a5c1d483b1086e0c3a012cbd509de49941a58723004a0314122821f211903161f782e906f20b92012c3ef02c20094004818b0379009608d80c502b201ac01241ad835a03b41a88129045a0d2c279815904d2027c9b841ad9b1e158c0768351025211720d5ceaf037206b4082867d064206aa0dcc3db1d5e0b0418282fb06420fdc33e8381081906b62ca83db0e26216c3e5879b07e106ae73683a2803b0f9c118801c821f1a6ca8792a128d6043c430401d8b5600720d4d0431e82070c80d41a38de600cc3758bfc832b405c79e81c3207d03761cd81ea818b0b1c06e80c509621d720c0c51d283d01f603e833306520cf20adc15b067a0c841fe416b8e3a1ca20adc317065a0a5a0aac72302a9055e18e83170649055610f916882a712dc7b2414b9eca454c2369158826f13d40a4412b87b211d200ec1ef0cfa0072092cc6118aa291c0e58c5c824747a4613411f84f60b4c11f878f23e6365c075832328f2075208cc2ad1209045633f8b2081bf19f433f8b8c80eb052c5e44073964a1a0c5b5400183ee01cc06f8137000219d40fb81f500124c3c08c81b9008a012496984df09da518c03a8d291dea0d0a06fc07303ee07d408a8123034606e402280df28c602fc03acdb11a52070c6e8407380e6047c1cc80750cca094c7074073823e0e6403a86650c8601cca328983180101ce08f839900ea199432183cb08060c1c66c811f073201d41dc866503ee07e4201807324b200940dc84210092173c49d411f88060ee420d40758772100c20d812b07320e54000867503ee07e41aa83cb077207cc08c802500e601d408f812505ce4c1c25d8a2528460cc46b3412587320e540fb81f906aa09542c7854d2451047e9b0954d12a6350c69682871a6104660008675001206e427592d281ef521c38640eb86460c5419340e986761f52052c03f007a588a04ec13d069d024e02e83fe81130704217407d86220c9419682dc80ef0c1416082331d5e10a200ec3e70a121a9c310884f00621e0c11582170f2a0862002c08900ee06b40ad807d000a13cc00e8e171d1e063ca73401d811201f403b801c80fb022405380a5001f1c9c0074077845a16cc03e83570e9201da03ec0890e4e06a4002809303d6022439380eb00f9024e116800506f60274074808909de024c3938431021902269ed800581ee001404480a50732056c32480ed07e610f2044c005023e03dc04484390e3a004403283ab061e0ec449e838e8113061c393821f01110416152867d059503de1cb83950e4e0c4c08281190ae203da08cc105072e0e541898727045a029c1ab81d70cca094c83a81c922ca1414128816b043d04161ca8397000a08b492c801d06ae) (ReplayFast.packedGroup 6 0xe440be83d68233112c08d82fa822f13b405f40f9826e336408f8117198e052408c8b4701d22ebc1f69479292207cc53191fb18e2118c201922b058a0d6c8f386c701f20e7c13580f2823f05245318c3d19b219fc19784ed0d1e421208cc3e714c60464669885f0f02216c2848cd8823313b40a44117829213b40a484f514c60fec66c851319a504461d39405081d043e002810e813f0facaa793d30c22027a087c08107fd041e49e817a81eb16540d0810e81d71664992820d270a01a411140dd8da6329a06bc3db07ca0cf2061c09701dd006600c83de80f303ac1f8404f809e01e2057c387194d027e71a895080cb0ad4332404b9706044460c40418d260892011c5970956008a013c63127310026027804100964e3c20280090e3e52e2004c04f09da0104057804b271e13d49d884f10012101404b80bf0426145c29885cf00ca00cc01380831fc63d249c287151f69009e01386f914da3f8c86a90b7213e18b4030851f073a116c13c834904961f743ef906524fa1d6c11d8117062e4232032c0bf080a4ad42e7840707ea0ecc032803f008a51dc06b811880cb101c20288a500c9012e0578041080a0fd41e183b3009e13b410d84f10096030c0278129020e025c2da81f509b2172c2bf820d0a4a03742e785cb020e002405f8033013e1be482390b7213e40840e18427073a0e847a487dd04f2092c9c2804324fa41947da90ad28ea423204fc20d017e03d41c6809e81eb2d1466581cb1991027e041809f19c2053410381328187012c027804109e2086c09480af0012101c04b84ed017e187c0ca80b504f21e1c05f81950086150412f86068097013c02084f1043602bc0048405080e13b401f804d0096030c2a0861f01ea097c7b740f58a82025c05f825f256a424c15d83a08187013c02083b3015e0114a3b804b007e13c40948107080a101c1df809709da03742e780c305ca12f2061c65f017d02be02083bd01ea02bc06140f5809e16d427484af0d0902be0208405080e025c02785b50a2e04a409a821b04ea13c428180af0a8a09dc07a8289073a1abc84c909120d23cdc3b3907a81eb16d4020821b04ea140c2a2804f1f3204d420384f109da4a6c04b8129015e101407a411994da283c53b8a6f248e080a07ac5cf0eea13b491d847d00c90106020861d008216d407a84e8818704bc3a1827480ef033c0bf80cb16a9014609c8127166d01060fa804f01860eec2da8221264e13640d684f117c2025c276804100a201dc38f870880ef013c2788be124ca13b404b806480a303a41f483eb03260dd4347810100a23e6c095830080a304041c48a3f1f3d01060049265008249c40fa804f01860eec2da8221264e13640d684f117c2025c27680bf00ee03a41f483eb0326014493f9295008620040ac82bb08823c82028c1010d1e064c05f8693024a199432e86170eea014415a811e80ef002493281f5009e030c1dd85b504424c9c26c81ad033613c45f0809709da0464454938500864c9403b411983ea013c06183bb0b6a088499384d9035a13c4276871f2c2a4a540a08f48808307d402780c3077616d4110932709b206b40cd84f117c2499404b95af02c615fc0dc853709da17742239265017e139438f80e907d20fac20c8193020206fc0208151024a046408fc11f0542069c41781751639047e0808f9d0542409c811902f204a047c1c44151832605420b1c4f109da177422385650b32173429d863b00ee0fa41f58193024a0dd481041258202064c05f81251f52058c067847280ef02fc03b8064824b0494817412b819e28fa092c1af2065019605f812500ca293453c8a6f085a29d2032c12b19da2d7c644859502ee0192095c12b040238c45a94159810615ac80a846d2065050638d91a8824b29dc5b08d051c623422061c04f28c204941e681f5264e13640d680c301ab1c7c86140c383ea013c09283cd264e1364a3081ad0c3a13b427a812f02b2499406184f1036a0f1404b80d50282059c454804102a20e4c1b8416782ce23bc34995af24e20af20b3c16703260e4ca1f4167817e06fc1c98150828302fc0b3929502820e4c0c98234828306fc0c9819f287d035602784ed03ea04941e6932709b251840d680c309e2050406a8167856a106a0a0c04f09da07d409283cd28c24c9c26c81ad0c3a030c27881410086181a0b1c56b25aa40da0a0d265036a0f3404b80bf1ede49fc02681bf03560aea061c04f09e213d4a3081b3024a0f3404b84ed03ea02d4332814107420e7c6c3926508f6041c13a84d9035a030c127816304e63dba0b1c6650379030e08386650186177c2238f6f10ea05c20a0c04f09e2199427a8097016a518409283cd09da02fc0fa816324ca4c9c26c841b028206b4515814a82c7013ca3081b5036604941e684ed058a25b402784f10cca13d404b80b5017e07d499384d9035a06fc0268f6f0283106c95a831a82572d8c67883ad191d0496231804f09da13c40958125009e4c9c30e85b504422f8493281f507a2025c05f84d9035a059c2bf853708aa05048f1824f016a4cc43328f6f039206fc0b181ba8393478c17287691002031c33a8a2d18222f9c10a8c0a837b20040b8ca2d18222f9c1d28c0a824b013c095812502cf17342104125809e13b45f093270b6a08840978159025606cc278926503ea0f4404b841b0d1e)) (q (ReplayFast.packedGroup 6 0x185c13c850b03fa05bc0e081ad03fe3d7c7a581db006e057479641ad872e0e6408287cf06fe072c0d641ffa3e64d3a0fec10505560ad430b86110bc209e47a78f5d1eee15cc0fbc78f23e620c40fa8f7909c63c546cc863524663df20fac6a90cd60bd4318869e82df142c01c810505560ad430b85fb04f205bc22287cf0fb247cc39c85731e96019c31b8d99267a3c442718f5282df196c25981cb09fa05bc15a86171ea2079e2e78f5682df12cc32d81cb09fa041415582b50c2e184413c85730f1e47cc95581f5022a3d7c1698067267a05bc0f341f585560ad432d85cf0aa2145c7b181a180ce1ea206cc6a901b1041615a86150cb6041426f808b0342027439283990aa9068632d8615056a041426f808b0b9e0272045c08b22a5041630b905305560ad430a86110c26196c2fd827903ea0e6408281a109da02fc27a85cb0b9e23440fb914f1ece05d47098e7b03c645520fbc38901063cd2082c2ab056a1854308865b0e3a04120fac2ab056a1854308865b03ea1c94082c09d09ba04120fac1f50b9e42320fac61720a60aac15a86150c22184c32d85fb04f206868af911522b63d948a6802f02ea454c7f881a109ba45720f3cf171ebe3d44b188f7483c750ec2a841ad835a4b520e5c1cb09ea078a0f2c5cd0ce5078e26f82ab09ba0c2421a83f08397072c33e82b50c2a184432d84f5032e1c9c1cc8555022b04547c141d58da61f820e6d10102ea3d520e5c4f5052507262e7805c838705d48d641bf826e4d2c0ded1b9234205ec7c141b99e9242b40d7c175216d065e7c791b102ea46620a2d18b02fe46e209ecf83231604560ba91a080a301440c98657205501ce0398b1d0d02045208cc0c12195041e217930481eb13bc1ff40f1a6d60f02070c0830399033e4e083fe802f005c1f180cf26d62eca06fc0c702da091406240cf87c6033c0bb83d4819f0f8c0e0809f0d4e19fc1a086750cfa0f74078841f027a500407a83f0816753f407685fe813f046422181930d26407204ed15122ae05d47b5409385860c5c315408b9eca05d48a64075a3c201c60cf95f68003024c03c807100020e640d7809f00ea0274019407580ea13c412f407587321bcc36092f70eea1b9409e9281057e022c055936900ba20cc32381e90de213b42f786c50d1202cc3da91e11b4e060c1df807502021b54a8540b3873204f412e80e1032e4fba04fc09f0d7e00ca04fc071000201e437281bf013e0e64046409f87321b0434995af033e49c405585c506de0ada038c00100f2027c01980cf00e20234a65809c80e301e40d7813d072a003c34980b31e8a1d540a280711f61033e04f81b70379027e03c8775269a497404f8667072a105c05990d8813f01e48f08106813b488485f408d8066424c37f90b88003024c2018001245606e48f08079027a02340e48fa8811b1a4c046832f01ba42fa046d22b019e13b41e440018372024c20191e100f20e6400781c307d60b1404f809d0b5a1154349800103ce023443a92c7217d00061f582c5080611541cc81d3146614fc7499467083a000406f41c38732003c0dc840323c21a4c0e18093027a3d140a28fb1039313b408041c38732478405941b98806478403c83ed0d265454083d0bf01674b1c19a80dc81270a4c197810f0681021620a8107074d01e609e80790a960d3a03cc1b90042021409e80930886043c0d783af00f2100c9728bf507a60edc17892430e2102160dc813d012600840f183990166021418941bf8dd606f609e80ee835706ac0de402183720082059c443016506f679c8f3f02e23cea0dcc549013906ce1cb800e834b1bcc2ed8033063e06920d7c13d012e03bc28b809c835b037419b8656835706ac8528175216106ae0bd817f2141041618482cd07fe459c05484ef020906861138631004e19ac3ce87a50c0a4f920cbd583032d06561fd854281671a4c7a2404b818202ca00cd50f0755003e00c81e30cca012c00781952171003e025800f014e0e540ee949106fa03045898bf324361b4ca43404b9802059c05381e303ae003c1ca81ab0096496433284f50d260374add81a122c5012e65386652c32150434980dd0dca012c0b390c68357003c27a866503c603bc37981ab0dd646f20d5c0c102ce300203ac10100e9017602e90b8814f078c06a405da15e05c4851401989e2003e0f1831300320ffc053800f021e0e549f386930886059c8dd890f00b90686385889e80bb442489c827b22bd003e00c83ff014e003a00cc13d00ba0ffc18980bb021e0e541a0801927ce0a3202ec40907fe01741cd40f988ee03e20cac65301f105fe23780f8810b021407c417b88da03e20bac46b01f105c623480f882cf195407c40c18c9e03e2028c0510181017e2499294804f017c0134163827a038a0a9c599264a00fc8ba414b81f2054c94a814a82b3329c4638c5082a30b341ff4127893a0192090c21d207d037e16283eb08060f42041c08301f101d634781211f5a037c03a4125824a049a08dc1e702350536159866481cb03e407290ac80a3070402841498dd629a20a0cdb502ea50c209cc5ed254904de7b780f8826b10ec07c4133a11a1ab4865412f88121c9a095d1c9237e1bec8e54129866e033467041279412033c59d4125847a2962090c12103fe287a08fc0cf16ca032c62b411b832a02fa08cc11906c6) (q (ReplayFast.packedGroup 6 0x51bc04491c2805b00e4022801b0c2e185430886130cb6177413c802d00ae00bc01b9053020a455c04e878f00c20ab48f992ab223609f402d916c806f015c02280390c22184c2ee865b0c2a185c00d802d006e06bc7a44037805e015c022861704f20ab483c90650d921e3c8f98260805f015c022803900aa13b42ee865b0c26184430a8617003600b413c805900f6338425c80630f1e47cc418806709c600bc156836b1f7a07d47e4402f8cb601142ee86130c22185430b801b007200b402a84ed00ae016403d8ce1097209e4031878f23e6019c04382d309c620c40178053069a00dc85b4087a20a3eec0ba808680c7018c36481751fce3eec043c36b1ead01ee32d80450bba184c30886150c2e006c01c802d00aa13b402b805904f21aa403d879d24fa1b247f384e3221d016630b861520a63fd404e836b0efe01647e2407b80ae011401c805509da177432d86130c22185430b801b005a1aa403384e300a6443c1b5877f00b23f22033c0450c2e196c13c90011fce05d43648f1f0f1e0ab49558fef00ce09f402d900e80af011401c80550c2a174a02ac151085e13bc002843e806f006c30886130cd61aa43178293194e056434f84f5031e36fa016c27909be137404382ad1aee01ec01b8f7322a243e47fc919b028600b417c80d8806f135426e84630152015c35491d7221e3e4c8068eff028601548e28037011358a40444057a0a63a0c0828f6b00761e5c3a5916124f658a482582cd00ad02a626a829309da13d4ade8a6d2c521332043c279061202a4043811521d2446c8a39145069a0b4c3548c2d118e329a08ac115025e18c4131412fa2d2098480641158f3a1e7c93e8835020a1b240fa910e820b414ca58916a810f44b48a88ff9233607d441b802680b717742f093490341014e8d981751f2500e632d8463008a006c30b86150c2245bc8bf914b1d3643dc13c86c90f1e20c401c82ad1eda05d48b9917d09ba13546bb91812c521aa41494039a24207d48c084dd09c600e2022c71d0b9e184c308804500361dd415040458afa1c74276801b0c2e1844309804500a6185c30988b080b312e416b8c3e80a71c7c3d8882e808b57dc8f1871e807345cc89090f70d223fda01bc02d10065092017cf95233a05d48da402182ea46a200dc611056a041401c802f0036050c7a0401b805e00e400d81050556184426e802105f20bcc8a040218036137c15584dd0612008432d8037039604d45284037806e13b427a8a4e806f0ffc27782ca805f00e4010801b020a0aac15a861704f201140178f311e661b248fa8052805f011430b802f0afa4192017c039020a050c02a8021008a09e4364802f0f1e07048f9803900360414155827900a641e42e7803680a717742f08d990c6a1e6401940458072006c08282ab0c2e01140a1905b20de0b4c02984dd2179011600d80390042041415582b50c2e09e47988f330d921e3c8f9802709ba3d0a01cc01b00b2011401c84df020a0aac30b8fcd1f9e0b4c029928c80b3137c3088fda808b008400d84df020a0aac15a86170c2209e47898f111e321b243c7883109ba07d478d40398036137c08282b5060601e401b85cf1fc5008600d84df020a185401087590042006c08282ab0c2e185430890a720ae41ac169805309ba42a2017c02d10061822010c2b50c2a3ce200dc0210c2a006c2de871d0043006c15a86151ee6461c30886150036466400d86170c2a43e42f086110c2a185c082801b004209e401686090f1e47cc1b0826d1ff2138c8cd402185560ad413c91271eb6438401686090f1e1e5c955874b225a0aac89182b51eb6449402d82790b9e0a4c35491292466138c8958fe90c6651bc22d81c10a2e139a00dc1050556185c308865b04f2006c0ba802f0072008487191310d921e5c3a58045226644d42e7803709c60704a378fea808b1aa414985cf2269008601c865b003605d408286170c2209e402280210b9e46cc1b0879d24fa018a010c01b00b200e40178279022a1d1401b81c1073200840434115852600e400d865b02ea041430b86110c2609e493e8115235e43f401b857303c240c208ac6c90d5243fa022c039003600bc32d8175020a185c13c84e3008a1e743d1927d0e9604542e7816f0d9204bc7f2416f8072006c017865b02ea041430882791ffa04be01b81c128dd045600d865b02ea041430b861104f2018e88286c923610116271865b003605d4082804500c61dd48db40638c6a207c80040458072006c32d8175020a185c30885e104f2173c919804500c618d440f8fcb03b600da022d103219e3ffc16986c905e6050c3c987af025e0ce201cc65b003605d408282ab056a185c30885e104f2045489790fb0d921e3c8f983612346138c7fd8d990c6a48cc8d3401b820a0aac15a86170c22178413c801b1e9e3d747bb81f70d9100de32d8554803700dc15582b50cb6006c01c8f5f03c2155415a82ab0b9e3d8a00dc037056a185c32d878f00363d440f081e70aa9006e08282b50c22196c2fd8279007609943648241281a0b3c7c183491e1607842aa804509ea13b400d403984f207fa01bc10505560ad430b86110c26196c13c816f007200dc0e68f7b1ec23e34304869125c21e3c78e91f3267a138c7c8416f9e4e3c947918f2900ce00ec30486910f1e3c348f9933d09c63caa01bc2ab056a) (ReplayFast.packedGroup 6 0x11c0208d590a7207a402784d5055200640549081015a17640514041813a02c408f81b30081047e04e80a103d20dec0fc8535015213540514047813a0e6405b8ee103d2021402340b181621404299811f03ba117c091812d0db654540a34123813a07740dd411f815202c42b2809d0e3e021a058c1dd0132027405881830edd02c604e80a909aa07e4051c0052185026e035800f0156023604e805c80d7003c00d80ab013a197431e9185001e02ac00d865d0c7a097c31c809d0222074415682b5056609e48a9912f22e243ec81791a3234e17548fa8282801f003c091809d00d601bc04d811f00b9003e04e800f016200fc0f480a3025e14e404681318c7a00b2097c09d215d02c60228017016104b61b68692824704b40228123001e4242096c3c7013a01140918043233e12448fb87012349048e021806f08fe02c208fc5410c7608e208ec0a9005a097c24c411787b2554a018c0310935045608f86d702490446016825f0e7d043e29c81ba800b0794002410d83920012071c0e30009041e08b8004820b054c002402380460012075c0eb000903e6a60800481ef057c00240f5841e0012079c163000903c62eb800481db174c00240e786d6001206fc70900090366a48800481af58a400240cfa8ee0012062d479000902eea5c800481734c9400240b3a6220012054c5ad0009027e2e38004813b152400240958a8e0012049c5af000902462a68004811f16c4002408989ee0012043c5d1000902162e680048103172c002407d8b92001203dc5990009015e2cb8004809f13b4002404589ea001201ad4db000900965dd867d1781006626e85fc802f13c40024011894204da003c5bd000b00140c38007002e01140e08106800f01f4012801900220fbc003808107fe00d4076804f048a4b7c06286b50cea063414e809504924eac27980450382001c2aa81be809f015c1be801700fa0064149804f043e0f7433e859122ce114c12b82970d36055202bc0170e4100d600b8727002e0a4c1f1807d00320044003908d0266087c31080df0d4d005e01a80450526020400b83fe806b4f6c04083ff02d60efc00883ef01da08241b286bc804b0044040822d07fd006602b8004802302041ff802500f6001c04083ff0e3a01f43478019239a004401a80e680af100c0b540198d1e015c0038293009e0eac1d4872301ae16448b38019239901ee022807b07c603c403e829306821a3c03d83e31322024c11b867880f702ec1a0808107fe53f421f868f00f61c748b3407b85260c5c1f8405788120012022c005008a02041ff94fd017e015c0c4824311d5015e040804507fe53f405f810f0d26110c03d4045870a0014b0683e3009e043c0228085067d01161ef800505260d4c096831280331aac4364007800e18fc00c802d8cca006c32e4019810213cc1ff4007800e006415a808880334d64003c64d01020ffc02b8089000e00641f6802d056202cc04083ff29fa01142c883dc808b0e4c1be808107fe53f421f844301ed00b604083ff29fa0df4326829305be19f42c8804501ed006602b8313000e015c044802d0032043c1c9809e80330f8c1f8864d010e0064149867f0245006600c8324810f0a4c0ab831700330e4c1cc8110800f00b41498721010e0224016837d0526013c0478675013a0f8c613884f23ca001c00c8296800f013c0038090813b184404083ff07e603b4054942d0411023e390808107fe13bc047829303164342047c2931cce0ea2016c08901020ffc047802d0562027468d94ee813b0d0404782930cfe1c74868402d809e015c18c8089011e0df4326829301b2543443088510e3a033c31c809d0322309c1f1836700590276040829307fe19f404e82df0c2e02e2067c081019d036604087e507fd023e30880d9011e1a2c338951d00090366914800481770a4c0ad8e6a817313e433040a981020ffc41482c90d790276040829307fe19f433f82df033a0c92044d3db0009015e38e80b8805b02041ff8723005a0fcc07691db00ae08bc8c0400581020ffc2778004810f056c8464005800a0a4c1ee80bb085e04341ed921917c5001604083ff000a1c84149807d0d1e10fc05d9167065a0d0203ec08101e901ee347843f2199019e00d923a80c329b401cc3e714ca38cc42791e500720184532859307ce19f44368e3310aa1fec03395a10ab6286c6b980bf14ce1b440bb851080c3201453440398d2a1a6c00e806102921bcc01c8a492aaa286a030c01d00c1019e50d9265149101861ff8a1b00c2361a031c38703a9007653284010039018627184df0011016e00d866480b31bcc0a4803280af03b41f9811d026211641044055a70a241a029c50b01f1011636882ec807704d43af403987121a3c867402f81d2286c1ff87b5017e299c5369491030a51e407483e9033229a427895d7018200bc0798461006e02d433281370b9e465c0e18f8a806f0fa41c991e3048a57dc33494a0805f0ffc2cc84f11ce21a3c981838924de4314332801b2476197431c8886805b01f4149402780a6466a00dc045003602dc01c865b08c6011430b86150c22184c13c802d23324754886803b284a1e3c3cb91f30e96009c80484df09c6065c8d891d3055a459c9fa9142804f09e48b38027032e46c415691430c6e3662013ce1304f2137426a91d3004e450c1568d771f1e)))) (q (q (ReplayFast.packedGroup 6 0xc85f4075808a00042b5804500024b543498193207100c6a87803080a30e74028406f821a0392035c01509cd0086000802080cf00040834053800203ca021c0450002038a020c401008a0fec50e4035806a51b4067403f808a01dc08d8a64807b01145328101126a30fa019d40516961b640bc83490d26000436e40299d8e027a010c01501a9002604a8008803f0e3420987c70f8a1fa43b9873b010603040e780530e0d003e007801f008a00a40109047038202d401e80330552070405a827901ca137403788ad219641e4846906521aa18647da403d8382007c0228029004200f401f86cd01c900f601e9046803f01140109047003e003c0e080b5056a00f2007c021001e041a00fc021003e041c0108045003e02d415a82b3007e1b34b09806b005202dc84f90ad216e41e47f1908d20ca58c495b832f0df100f684f81c5204100ce01982af016900a60108043008100860148015007a008403a90ca804300a4040801508c6193403380211aa6078a033c17f01d900f607a810704b6411a014c02900fa46fc01e8f8702f6028c8d4403d815204aa014c03d008a0444077802904be472a01ec131235100a628c904e801b003401e810480130054075800901d21c7a004c02908c601ec0f9943b00120284010406180c2282a001c00321710176022809b01de048402e804500ce02d202ec05b00b901266708049194d02160bc817d150101e636992452916130a034c16d01ed016e00a855080b31dec1c98b49280a4dac65a4057a9020ba2026c3eb0bfd011e9ce93728067075c007401f83a2003a00ac091002a04c40279295008e15f40dc40158122011c00f804d00ae02742be80810162005401981190c95015e6948e0f02fe37fa026c091013a02b200fc57d008e024400f8f48808f076400740159ab20054361401fa19605ec85b400f80021c7c00b804f008e003c861808b01c9003e007801f01a6071a023c00f251e0114077825f00b2048200fc04500d2015c026800f01de020400f84dd0242016c00b8046803f013400f80690102000405381e9002e544c9ad806f271d01a603480ba80b7127431d805b0cc101a6026800f0122199403493a70dea4b0404880e480d3013404886650002029c0078e5b03460a3cadd805980f203ba00fc001009a029c00780ef011e08849d88e5b077a0ecc02c80870166077c3328e4d01920a3c5f98bf9003e2fea02cd3b100d2013400080a7001e03bc04081e92a2612143798120809b0134007c09d001e03e4228857a809b013407780ab0bb61bcc0908d7709ba137c7f6404d81de02ac026932d036d01360558059009a039202cc00101de097c06b81a500b101d6016863d03710136027808a808f4fa402e400180020046022834e800302740088017008a028408e81110cca14d41cc8047009a01d40a6804f0296001c0008a6c809b004400b86650732027408e85790aca044412f80a108c6013c3c4804d01ce040a026c09d0022005c3328399009e026401695af04be01149f7804d22be00041c482a0809b004400b86650732013c04c93ef018a011496a811500023e8a008c01700220134007845101190136027849127d10046008804f010a027406e80d901e201340e984790a81037606e804514da02141ca839900224fc4027810f00c2280a087c6510d264b54885916305223e2206ec001013a4202008c085073202741ca801100021a4c8ac908901ba194496340118d260114008925914da4b545148651050a458a042c10f010a015c08f80f8810b02740f681eb0362043c0c181f908c6005caed808500f9043e04e81eb03da013c34980172536043c008411f809e02740f681eb0362060c0fc8463002e0216aed8011010a136a026c04d0eea113a024c593028100a603d81f3008a00a402480350dde082c480956081d703ac01f88a92c264ec2028c6af00a1046e3c28a0c81f70ba407d40d781ae00ca07dc1a7147501e602c803300f2035a07acdcb0051035e17b903c817314349ba409f808a03ba024c049009a02e202ac07b01b20fb4286805480bf15f47a4402380463d0402f81bd0afa47340bd91b08053020404f929b009a132c26294450ce617840148165013a141a02fc05f004604f42be819680bf42ec027805e805301340b291752be5008e01181311e8205fc8624023809e008c0148ee31d5a185416c40298046384c26a80290c52035c94a91b88053008c0989192804700a40118f708153013c21540a3809e20cc94d811a80473e0c056852f00464a6c0d480a8804702b42918d491c26008a014c0a3217600a405640b1812613543394029805214bc027929b035102b60278628805302b4a1e9107053250f488393e11f8e137c02780f5200610ac81a802901f64702056c04f015302fc04e8628814719340a2857d2331022e24a93e880d701b49e140278d52009a003c08b000e001409e86a900d5028631c802c80fb3e1c8df817f232101ae8d1806b2319008685b802102e205ec7b940219f1605d48cb4007a32200847c340058afa026499f8007000a42e40bf8f3c800b028426a807d1c160014334806f1ab20892050d33f00b9026e43b92a481331394016406b82ea3e12023d3b5078e01340f64019a27644e437e911c801f006400780ab014201060278448803301ac00780ab01320274022809b0162) (ReplayFast.packedGroup 6 0x4002936b1619001e00081c1008a00145d98349070e021436b8693206e40ac3eb903901822ee2002c005000603a40198002800b013c0028003080a478c002827900064b3c07480bd080a329c00383eb083601640488b34800f000c074868f105e02ac7d640058382005c0434003800200145d98195000200140278bb3000e000c581806900021b44012944110aa1fec5dd808b0905001e000804f000a2ecc0038ba1177605e40458258800f001c2198ca6800f0e3473e80b8800b005c002807b000e1c7c05d40078012016a002c003000a2c740038003163a00d4211400780062d745b8838d00ea29fc6dd40058006002c002838d001a001c3b8877310a21f1405c8020801b022400640058016000c5ae81c1002e0012006c003001600341c6800f16ca2dc45f191ff0171003e498885b0f9602e414d400d80062d14005c0770061000e001800b071a02e43e287730e3e005c0408046800b020c38f802b001e3d24332802d000a028c0da80652b5e22b43b180508017000c048936b009e33ca002c00f01863d22001c00326d633f2001c18119c9000600b80010086041c00680010086084c041802b0262013c0018517001600146bd806b00b9002e007809b1e9100162be8f3c80070034015802d0c7e013c332827901060004005887d00060012005c131216e04c40114003808603640628f33003241ba000c0270052005c013800d0002084c041800300561994050802d009e18fc00580b71e91002e04181c1003601cc01b803312a2007c0c98b27086a002c790402b818200aa001c0c1000600ae01590ca8007013c0989295007601f4001802f16a900ee5ab813f005e5212001c00300fa2d52015c0c10afa42e2013c00d020e005c00ac0c1002a013c85c90c30142006c85e86a9210100864988b70801b000414d4007808e066c00340058106001400680078e3e003a002c71f1e9100060028017009e07ec0308007000200840318079187d00860648fb4800f07ec0308007004200fc7da4021800e0fe401081fb013e00f2010c1fb00c202c47da4007800e00840178075188d008661d803519a1001e0fd8007007e00840644007880207c41ec8099022e031c3c191e504561f0c3e38ce1187e102c6db950d1ac21de43b2873d00f202cc047808d02ba1a5c34c86e700a6012c0158172800b005c0278005004202fa002c09d000a3344002809d26d602446794005800a000405f80830426001c79f80c1004e059c28d8c00804f02bc0244007800a013400080bf01063cd40fd866502620284016863f286e13944a88f4101260104257803b048e0adc1be83930092001c2be8026809b0fac02b806f005a13949f7804d05621992037c1ab09be0252002c00107d607ec04380b50196015c0028247015201ba002c00103f602d41f582e905ca00149794057a4fe015a065c14d0099032605f80830afa3ea405a8f3c813b102438f80990f0636dc0cd8017001d02663bb87c10132027467040b780ca02da063c3fb013d007e33e84728007007c001404781c2000a022c045008d030e02281388137011404d4055808a015205cd439000502d602282108097012c00140b38276000a058c1290005020e0418002815b01149b940ab808a0492054c0450d99029e2fc800281470114454409fa5b6000a04ecbed0005026695d8002812b3c24001400b808a002a049c045285d02467188002811f0424001408d8216000a043c045016901e6065800280eb0cac0014063819a000a030c0450201014e0a780028083024c274403b808a03f201cc04501fd00d61978002805f0cdc001400d80060114029800d2549008e2be90ae803b000c1008b0c803700142be90ba8033011405a80b9006e5372001c017008a0064534804f003a000405f8a6514da1644001803900f2006a001c04514da006453480c100b6013c00e8001017e06640308045009e0074074802f0005006600c857d008a0074000804f001e008c06c83ed005e058401a4023808a007402780608033024c0228a6d0032021c2b2811d018246fa00cc045003a013c00080bf14ca29b400c8591018200e4031801b942200bc52d4019808a013c002851714ca29b409a80230712030401d918904be00b40988665033e028400d85e90bce18fc8c28279008221f400c403b803a013c078929504e601d2011c045009e299409a802327d2462a00ec045003a29c4046804f14ca29b433e86d10e1a215442b87fb0fde005c01d408d808a00740278a650b1629c201dc045009e29942c88a6d0cfa00ea045c017026902060cd800e80fb04d407640778012005c02d401d808a29b40278a6517c6216c3e583db003a044c05f4041808a049c0278a6d01b60ac4003844d01f500c638f80de803b011400e80c307f65364022804f14da218442880d0803b01f40228a6d003a1024020804f049a299200ec045003a00c40408a6d009e29941c58077142a492416d8a3a803b0114536804f003900c60228a6d00620c845244031808a022c1ec81ef081201040278a6502d210443e087c30ef20dcc046804523ca1e0c536822b006102360228a1a8117011420480e314da013c5328a01140e543c2f98860810301f4022804f018e29b453283d90b26540caf6407d808a10240718a0a80ef01141c18a56801301140044003808a29a43758a190da6)) (q (ReplayFast.packedGroup 2 0xe00b81c1010e000c00280d9018a029402a91e3015a0e4c009806d000e0ae4122804f0071001e0a68070800b00040028bb30012001c0e0804500160df4015802d029a56bc1bb936b15fd002e00080051766002400381c1010e000c0058aff0da20e4c015819f2135002e0008005176601fc1f389e68013) (q (ReplayFast.packedGroup 1 0x2f0400a8a9a800f000c08383fb0002010c003804f003a2c12003c007014e013c0008bb0800f00045dc400580ce000e00b80830006017c00b80831e7a) (ReplayFast.packedGroup 0 0x88001012e000c0834001800e005c00180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31987 : (runProg 6 (evenMask 217) (s31987,get4 s31987 0) p31987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h44 h60 h62 h63 h64 h80 h88 h91 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s31987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R Z7144 u64 64),(R u1 Z3 1)⟩,⟨(R Z694 u16 16),Z4751,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5359 u27 27) u91 91) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2525 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z158,Z3999,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z158⟩,⟨Z993,Z4904,Z993,Z993⟩,⟨(R u104 Z1849 104),(R Z5535 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2750,(R Z6488 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z297,(R Z4176 u120 120),Z7536,Z297⟩,⟨Z1192,(R (R Z5061 u27 27) u91 91),Z1192,Z1192⟩,⟨(R u109 Z2121 109),(R Z5739 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3067 60),(R Z6700 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z486,Z4427,(R Z7729 u64 64),Z486⟩,⟨Z1425,Z5203,Z1425,Z1425⟩,⟨Z2329,Z6092,Z2329,Z2329⟩,⟨Z3458,(R Z6863 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R Z773 u80 80),(R Z4777 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5419 u27 27) u91 91),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z181,Z4051,(R (R Z7444 u16 16) u80 80),Z181⟩,⟨Z1009,(R Z4933 u120 120),Z1009,Z1009⟩,⟨Z1868,(R (R Z5588 u27 27) u91 91),Z1868,Z1868⟩,⟨(R u103 Z2829 103),Z6536,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z331,Z4231,(R Z7587 u64 64),Z331⟩,⟨Z1210,Z5093,Z1210,Z1210⟩,⟨Z2215,Z5960,Z2215,Z2215⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z6749 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z519,(R (R Z4493 u27 27) u91 91),(R Z7777 u44 44),Z519⟩,⟨(R (R Z1464 u91 91) u124 124),Z5236,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2383 45),Z6146,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3503,(R (R Z6932 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R (R Z7301 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z907,Z4804,Z907,Z907⟩,⟨Z1735,(R (R (R Z5447 u27 27) u91 91) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z6394,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4094 u106 106),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z227 65)⟩,⟨(R Z1041 u88 88),(R Z4972 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1948 u40 40),(R (R Z5634 u106 106) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2928 113),Z6580,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z356,Z4314,Z7623,Z356⟩,⟨(R Z1278 u27 27),Z5122,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2239,(R Z6004 u44 44),Z2239,Z2239⟩,⟨Z3339,(R (R Z6788 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z565,Z4556,(R Z7824 u44 44),Z565⟩,⟨(R u93 Z1491 93),(R Z5264 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6200,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3614,(R Z6977 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R (R Z7408 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z957 u27 27),(R (R Z4838 u27 27) u91 91),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u103 Z1809 103),(R (R Z5490 u106 106) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2677 u120 120),Z6444,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z281,(R (R Z4142 u27 27) u91 91),Z7491,Z281⟩,⟨Z1139,(R (R (R Z4998 u27 27) u91 91) u120 120),Z1139,Z1139⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R (R Z5676 u27 27) u91 91) u120 120),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6654,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4351,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u65 Z434 65)⟩,⟨Z1344,(R Z5150 u106 106),Z1344,Z1344⟩,⟨(R (R u45 Z2312 45) u61 61),Z6046,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3393,Z6815,Z3393,Z3393⟩⟩,⟨⟨Z607,(R Z4608 u120 120),Z607,Z607⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5323 u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2508 113),Z6260,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3649,(R (R Z7080 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7166 u64 64),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),Z4755,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,Z5368,Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z163,Z4011,(R (R (R Z7431 u16 16) u80 80) u88 88),Z163⟩,⟨Z997,Z4910,Z997,Z997⟩,⟨Z1853,Z5542,Z1853,Z1853⟩,⟨(R (R Z2781 u120 120) u126 126),Z6496,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z302,Z4202,(R Z7549 u44 44),Z302⟩,⟨(R Z1197 u88 88),Z5067,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2146,(R (R Z5770 u106 106) u120 120),Z2146,Z2146⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z497,(R Z4443 u106 106),(R Z7748 u44 44),Z497⟩,⟨Z1430,(R (R Z5210 u27 27) u91 91),Z1430,Z1430⟩,⟨(R u45 Z2333 45),Z6108,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,Z6871,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R (R Z7237 u64 64) u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4787 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6354 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z186,Z4064,(R (R Z7449 u16 16) u80 80),Z186⟩,⟨Z1023,Z4952,Z1023,Z1023⟩,⟨(R Z1894 u39 39),Z5599,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2844,Z6548,Z2844,Z2844⟩⟩,⟨⟨(R u103 Z335 103),Z4254,Z7593,(R u103 Z335 103)⟩,⟨Z1214,(R (R Z5103 u27 27) u91 91),Z1214,Z1214⟩,⟨Z2220,(R (R Z5970 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3317,Z6759,Z3317,Z3317⟩⟩,⟨⟨Z539,(R (R (R Z4498 u27 27) u91 91) u120 120),(R (R Z7781 u44 44) u64 64),Z539⟩,⟨(R u29 Z1473 29),Z5242,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),Z6156,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3536,(R (R (R Z6939 u16 16) u44 44) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7323,(R u65 Z68 65)⟩,⟨Z922,(R (R Z4814 u27 27) u91 91),Z922,Z922⟩,⟨(R Z1760 u106 106),Z5455,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2616 113),Z6410,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z255,(R Z4106 u120 120),(R (R Z7477 u16 16) u80 80),Z255⟩,⟨(R u93 Z1077 93),(R (R Z4979 u27 27) u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1962 104),(R (R Z5654 u27 27) u91 91),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2942,Z6588,Z2942,Z2942⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4322 u27 27) u91 91),(R Z7637 u88 88),(R (R Z375 u16 16) u40 40)⟩,⟨Z1307,(R (R Z5129 u27 27) u91 91),Z1307,Z1307⟩,⟨Z2275,Z6012,Z2275,Z2275⟩,⟨Z3355,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z579,Z4572,(R (R Z7831 u44 44) u64 64),Z579⟩,⟨(R u93 Z1495 93),(R Z5281 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u104 Z2469 104),Z6214,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3618,(R Z7033 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R (R Z7412 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z962 u27 27),(R (R Z4843 u27 27) u91 91),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1821,Z5510,Z1821,Z1821⟩,⟨Z2681,(R Z6452 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z285,Z4151,(R Z7500 u64 64),Z285⟩,⟨(R Z1144 u88 88),(R Z5008 u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2029 103),(R (R (R Z5694 u27 27) u91 91) u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6662,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4373 u27 27) u91 91),(R (R Z7684 u64 64) u88 88),(R u65 Z447 65)⟩,⟨Z1349,Z5160,Z1349,Z1349⟩,⟨(R u109 Z2316 109),(R Z6056 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,(R Z6826 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4659 u106 106) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),Z5331,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z6280,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3656,Z7097,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z23 65)⟩,⟨Z722,(R Z4761 u106 106),Z722,Z722⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5378 u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z167,(R Z4022 u106 106),(R (R Z7435 u16 16) u80 80),Z167⟩,⟨Z1001,Z4916,Z1001,Z1001⟩,⟨(R u104 Z1857 104),(R Z5552 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2785 u126 126),Z6512,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z317,Z4210,(R Z7565 u64 64),Z317⟩,⟨Z1202,Z5075,Z1202,Z1202⟩,⟨(R Z2159 u44 44),(R (R Z5798 u106 106) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6734,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z507 u106 106),Z4452,(R (R Z7753 u44 44) u64 64),(R Z507 u106 106)⟩,⟨(R Z1434 u27 27),(R Z5218 u120 120),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6120,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3489,Z6878,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,Z7260,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4792 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z6366,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z190,Z4072,(R (R Z7455 u16 16) u80 80),Z190⟩,⟨Z1030,Z4957,Z1030,Z1030⟩,⟨(R u109 Z1917 109),(R Z5604 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2862 u64 64),Z6558,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4265 u27 27) u91 91),Z7600,(R u103 Z342 103)⟩,⟨Z1218,Z5110,Z1218,Z1218⟩,⟨Z2225,(R Z5982 u88 88),Z2225,Z2225⟩,⟨Z3321,(R (R Z6779 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z547,Z4515,(R Z7790 u64 64),Z547⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5249 u27 27) u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2412 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3550,(R (R Z6943 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,Z3874,(R (R Z7398 u16 16) u80 80),Z87⟩,⟨Z927,(R Z4819 u106 106),Z927,Z927⟩,⟨Z1765,(R Z5460 u120 120),Z1765,Z1765⟩,⟨(R u60 Z2646 60),(R Z6422 u44 44),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z264,Z4124,(R (R (R Z7482 u16 16) u64 64) u80 80),Z264⟩,⟨Z1107,Z4986,Z1107,Z1107⟩,⟨Z1969,(R (R (R Z5659 u27 27) u91 91) u120 120),Z1969,Z1969⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z6600 u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z380,Z4332,(R (R Z7651 u64 64) u88 88),Z380⟩,⟨Z1327,(R (R (R Z5134 u27 27) u91 91) u120 120),Z1327,Z1327⟩,⟨(R (R Z2292 u106 106) u124 124),Z6024,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3373,(R Z6799 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z593,(R Z4594 u106 106),(R Z7842 u64 64),Z593⟩,⟨(R u93 Z1499 93),(R Z5299 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2484 u80 80),(R (R Z6234 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3633,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3978,(R (R Z7417 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z984 u91 91),(R Z4852 u106 106),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5522 u27 27) u91 91),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2714 113),(R (R Z6466 u44 44) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z289,(R Z4161 u106 106),(R Z7509 u88 88),Z289⟩,⟨Z1148,Z5024,Z1148,Z1148⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5713 u120 120),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6674,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z465,Z4384,(R Z7698 u44 44),Z465⟩,⟨Z1354,(R (R Z5174 u106 106) u120 120),Z1354,Z1354⟩,⟨(R u109 Z2320 109),Z6068,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3433,Z6843,Z3433,Z3433⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4734,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),(R Z5336 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3674,(R (R Z7111 u44 44) u88 88),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R (R Z7196 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z4771,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1645,(R (R Z5399 u106 106) u120 120),Z1645,Z1645⟩,⟨(R u113 Z2553 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z175,(R Z4034 u120 120),(R (R Z7440 u16 16) u80 80),Z175⟩,⟨Z1005,(R (R Z4925 u27 27) u91 91),Z1005,Z1005⟩,⟨(R u104 Z1861 104),(R Z5567 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z2792 63),Z6528,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z325 u39 39),Z4220,(R Z7575 u88 88),(R Z325 u39 39)⟩,⟨Z1206,Z5082,Z1206,Z1206⟩,⟨Z2209,(R (R Z5843 u106 106) u120 120),Z2209,Z2209⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6743,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4477 u27 27) u91 91),(R Z7762 u64 64),(R Z511 u106 106)⟩,⟨Z1456,Z5229,Z1456,Z1456⟩,⟨(R u109 Z2359 109),Z6134,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3496,(R (R Z6886 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,Z7280,(R u1 Z44 1)⟩,⟨Z894,Z4800,Z894,Z894⟩,⟨Z1712,(R Z5439 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z6380,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z4083,(R (R (R Z7468 u16 16) u44 44) u80 80),Z194⟩,⟨(R Z1037 u88 88),Z4966,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,Z5620,Z1943,Z1943⟩,⟨Z2893,(R Z6568 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z346 103),Z4276,(R Z7615 u44 44),(R u103 Z346 103)⟩,⟨Z1222,Z5117,Z1222,Z1222⟩,⟨Z2235,Z5992,Z2235,Z2235⟩,⟨Z3328,(R (R Z6783 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z560,(R Z4528 u106 106),(R Z7818 u44 44),Z560⟩,⟨(R u93 Z1487 93),(R (R (R Z5254 u27 27) u91 91) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z6184,Z2435,Z2435⟩,⟨Z3589,Z6956,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R (R Z7402 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z932,Z4829,Z932,Z932⟩,⟨Z1789,Z5475,Z1789,Z1789⟩,⟨Z2664,Z6430,Z2664,Z2664⟩⟩,⟨⟨Z270,Z4134,(R (R (R Z7487 u16 16) u64 64) u80 80),Z270⟩,⟨Z1117,(R (R Z4993 u27 27) u91 91),Z1117,Z1117⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z5668 u27 27) u91 91) u120 120),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u62 Z2965 62),(R Z6638 u44 44),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4342 u106 106),(R (R Z7667 u44 44) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1335,Z5142,Z1335,Z1335⟩,⟨(R u45 Z2298 45),Z6034,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3384,(R Z6806 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z600,Z4603,Z600,Z600⟩,⟨(R u29 Z1503 29),Z5317,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2498 49),(R Z6248 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3641,(R (R Z7076 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z989,(R Z4864 u120 120),Z989,Z989⟩,⟨(R u104 Z1845 104),(R (R Z5527 u27 27) u91 91),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2744,(R Z6474 u88 88),Z2744,Z2744⟩⟩,⟨⟨Z293,Z4167,(R Z7530 u64 64),Z293⟩,⟨Z1158,(R Z5043 u120 120),Z1158,Z1158⟩,⟨(R u104 Z2069 104),(R Z5732 u106 106),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z3051 u91 91) u127 127),(R Z6688 u64 64),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z475,(R Z4408 u120 120),(R Z7715 u44 44),Z475⟩,⟨Z1358,Z5193,Z1358,Z1358⟩,⟨(R u109 Z2324 109),Z6080,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,Z6852,Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4739 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5352 u27 27) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3708,(R Z7136 u64 64),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z7153 u44 44),(R u1 Z4 1)⟩,⟨(R Z695 u16 16),Z4752,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z5363,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z159,(R (R Z4002 u27 27) u91 91),(R (R (R Z7428 u16 16) u80 80) u88 88),Z159⟩,⟨Z994,Z4906,Z994,Z994⟩,⟨(R u104 Z1850 104),Z5536,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u62 Z2754 62),(R (R Z6490 u64 64) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z298,Z4190,Z7537,Z298⟩,⟨Z1193,Z5062,Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R Z5743 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6704,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z488,Z4432,(R Z7731 u64 64),Z488⟩,⟨(R u60 Z1426 60),(R Z5204 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),Z6094,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,(R Z6864 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R Z7208 u44 44),(R u65 Z32 65)⟩,⟨(R Z774 u80 80),(R Z4780 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5420,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z182,Z4055,(R (R (R Z7446 u16 16) u44 44) u80 80),Z182⟩,⟨Z1017,Z4939,Z1017,Z1017⟩,⟨Z1871,(R (R (R Z5591 u27 27) u91 91) u106 106),Z1871,Z1871⟩,⟨(R u103 Z2832 103),(R Z6542 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z332,Z4232,Z7588,Z332⟩,⟨Z1211,Z5096,Z1211,Z1211⟩,⟨Z2217,Z5962,Z2217,Z2217⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),Z6750,(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z525,(R (R Z4495 u27 27) u91 91),(R Z7778 u44 44),Z525⟩,⟨(R u29 Z1468 29),Z5238,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6148,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3505,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R (R Z7302 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z908,(R Z4806 u106 106),Z908,Z908⟩,⟨Z1736,(R (R Z5448 u27 27) u91 91),Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R Z6402 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4095 u106 106),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),Z4973,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1949,Z5638,Z1949,Z1949⟩,⟨(R u113 Z2933 113),Z6582,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z359,Z4316,(R Z7626 u64 64),Z359⟩,⟨(R u93 Z1286 93),(R Z5123 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,Z6006,Z2240,Z2240⟩,⟨Z3351,(R (R Z6789 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z567,(R Z4563 u106 106),(R (R Z7826 u44 44) u64 64),Z567⟩,⟨(R u93 Z1492 93),Z5271,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z6208 u44 44),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3615,(R Z6979 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R (R Z7409 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z958 u27 27),(R (R Z4839 u27 27) u91 91),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u103 Z1810 103),(R Z5495 u120 120),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2678 u124 124),(R Z6446 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z282,(R (R Z4143 u27 27) u91 91),Z7492,Z282⟩,⟨Z1140,Z5003,Z1140,Z1140⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R (R Z5688 u27 27) u91 91) u106 106),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6656,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4354 u120 120),(R Z7675 u88 88),(R u65 Z440 65)⟩,⟨Z1345,(R Z5153 u120 120),Z1345,Z1345⟩,⟨(R u109 Z2313 109),Z6050,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3394,(R Z6817 u64 64),Z3394,Z3394⟩⟩,⟨⟨Z611,(R Z4651 u106 106),Z611,Z611⟩,⟨(R u29 Z1508 29),(R (R Z5328 u27 27) u91 91),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),(R Z6268 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3651,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z7168,(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R (R Z4756 u27 27) u91 91),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1627 u16 16),Z5373,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2530 49),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z164,Z4012,(R (R (R Z7432 u16 16) u80 80) u88 88),Z164⟩,⟨Z998,Z4911,Z998,Z998⟩,⟨Z1854,Z5545,Z1854,Z1854⟩,⟨(R (R Z2782 u120 120) u126 126),Z6500,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z305,Z4203,Z7554,Z305⟩,⟨(R Z1198 u88 88),Z5068,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,(R Z5775 u120 120),Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6726,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z499,Z4449,(R Z7749 u44 44),Z499⟩,⟨(R u60 Z1431 60),Z5211,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2334 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,(R Z6873 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,Z7245,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4788,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5426,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6356 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z187,Z4065,(R (R Z7451 u16 16) u80 80),Z187⟩,⟨Z1024,Z4953,Z1024,Z1024⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5601 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2847,Z6550,Z2847,Z2847⟩⟩,⟨⟨(R u103 Z336 103),Z4256,Z7595,(R u103 Z336 103)⟩,⟨Z1215,Z5104,Z1215,Z1215⟩,⟨Z2222,Z5974,Z2222,Z2222⟩,⟨Z3318,Z6760,Z3318,Z3318⟩⟩,⟨⟨Z542,(R (R (R Z4499 u27 27) u91 91) u120 120),Z7784,Z542⟩,⟨(R u29 Z1474 29),(R Z5243 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6164,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3545,(R (R Z6940 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R (R Z7342 u64 64) u88 88),(R u65 Z69 65)⟩,⟨Z923,Z4815,Z923,Z923⟩,⟨Z1761,(R Z5457 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2617 113),Z6412,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z261,(R Z4108 u120 120),(R (R (R Z7478 u16 16) u64 64) u80 80),Z261⟩,⟨(R u93 Z1082 93),Z4980,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1963 104),(R (R (R Z5656 u27 27) u91 91) u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2946,Z6590,Z2946,Z2946⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4324 u27 27) u91 91),(R (R Z7642 u64 64) u88 88),(R (R Z377 u16 16) u40 40)⟩,⟨Z1321,(R (R (R Z5131 u27 27) u91 91) u106 106),Z1321,Z1321⟩,⟨Z2277,Z6014,Z2277,Z2277⟩,⟨Z3357,Z6793,Z3357,Z3357⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4575 u120 120),(R (R Z7832 u44 44) u64 64),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1496 93),(R Z5292 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u104 Z2472 104),Z6218,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3619,Z7059,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3922,(R (R Z7413 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z968,(R (R Z4844 u27 27) u91 91),Z968,Z968⟩,⟨Z1822,(R Z5514 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R Z6454 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z4152,(R Z7501 u88 88),Z286⟩,⟨(R Z1145 u88 88),(R Z5014 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R (R Z5698 u27 27) u91 91) u120 120),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6666,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z455,(R (R Z4374 u27 27) u91 91),(R (R Z7686 u64 64) u88 88),Z455⟩,⟨Z1351,(R Z5161 u120 120),Z1351,Z1351⟩,⟨(R u109 Z2317 109),Z6058,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3424,(R (R Z6828 u64 64) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4660 u106 106) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5333 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3668,Z7098,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R (R Z7192 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z724,(R Z4764 u120 120),Z724,Z724⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5383 u106 106),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z172,(R Z4023 u106 106),(R (R (R Z7437 u16 16) u44 44) u80 80),Z172⟩,⟨Z1002,Z4922,Z1002,Z1002⟩,⟨Z1858,Z5553,Z1858,Z1858⟩,⟨(R (R Z2786 u120 120) u126 126),Z6518,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z321,Z4212,(R Z7567 u88 88),Z321⟩,⟨Z1203,(R (R Z5076 u27 27) u91 91),Z1203,Z1203⟩,⟨(R Z2160 u44 44),(R Z5803 u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6735,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4453 u120 120),Z7754,(R Z508 u106 106)⟩,⟨Z1450,(R (R Z5223 u27 27) u91 91),Z1450,Z1450⟩,⟨(R u45 Z2338 45),(R Z6122 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3491,(R Z6880 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,(R Z7272 u44 44),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4794,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5434,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),Z6368,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z191,(R (R Z4074 u27 27) u91 91),(R (R Z7458 u16 16) u80 80),Z191⟩,⟨Z1031,Z4960,Z1031,Z1031⟩,⟨Z1924,(R Z5610 u106 106),Z1924,Z1924⟩,⟨(R (R Z2864 u40 40) u64 64),Z6560,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z343,(R (R Z4266 u27 27) u91 91),Z7601,Z343⟩,⟨Z1219,(R Z5111 u120 120),Z1219,Z1219⟩,⟨Z2229,(R Z5984 u88 88),Z2229,Z2229⟩,⟨Z3323,(R (R Z6780 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z551,Z4516,(R Z7793 u64 64),Z551⟩,⟨(R u93 Z1484 93),(R (R (R Z5251 u27 27) u91 91) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6176 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3555,(R (R Z6944 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R (R (R Z7399 u16 16) u80 80) u88 88),Z88⟩,⟨Z929,Z4821,Z929,Z929⟩,⟨(R Z1786 u39 39),Z5464,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2647,(R Z6424 u44 44),Z2647,Z2647⟩⟩,⟨⟨Z265,Z4126,(R (R Z7484 u16 16) u80 80),Z265⟩,⟨Z1108,(R Z4987 u120 120),Z1108,Z1108⟩,⟨Z1975,(R (R Z5663 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z6630 u44 44),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u104 Z383 104),Z4333,(R (R Z7653 u44 44) u88 88),(R u104 Z383 104)⟩,⟨Z1329,Z5138,Z1329,Z1329⟩,⟨(R Z2293 u124 124),(R Z6026 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3375,Z6802,Z3375,Z3375⟩⟩,⟨⟨Z594,(R Z4595 u106 106),(R Z7845 u64 64),Z594⟩,⟨Z1500,Z5313,Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6238,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3635,(R (R Z7072 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3979,(R (R Z7418 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z985,(R Z4855 u120 120),Z985,Z985⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5523 u27 27) u91 91),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2731,(R (R Z6468 u44 44) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z290,(R Z4162 u106 106),(R (R Z7511 u64 64) u88 88),Z290⟩,⟨Z1154,(R Z5025 u120 120),Z1154,Z1154⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5718 u106 106),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6676,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z466,Z4388,(R Z7704 u64 64),Z466⟩,⟨Z1355,Z5178,Z1355,Z1355⟩,⟨(R u109 Z2321 109),(R Z6074 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3434,(R Z6847 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4736,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5340 u27 27) u91 91),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3675,(R Z7116 u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R (R Z7197 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z767,(R (R Z4772 u27 27) u91 91),Z767,Z767⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5404 u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z176,(R Z4035 u120 120),(R (R Z7441 u16 16) u80 80),Z176⟩,⟨Z1006,Z4926,Z1006,Z1006⟩,⟨(R u104 Z1862 104),(R (R Z5568 u106 106) u120 120),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2796 63),(R Z6530 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z328,(R Z4226 u106 106),(R (R Z7577 u64 64) u88 88),Z328⟩,⟨Z1207,Z5088,Z1207,Z1207⟩,⟨(R Z2210 u44 44),Z5954,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6744,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,(R (R (R Z4487 u27 27) u91 91) u106 106),(R Z7765 u64 64),Z512⟩,⟨(R (R Z1461 u91 91) u124 124),Z5230,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2364 109),Z6136,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3498,(R (R Z6902 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R Z7291 u64 64),(R u1 Z45 1)⟩,⟨Z904,(R (R Z4801 u27 27) u91 91),Z904,Z904⟩,⟨Z1723,(R (R Z5443 u27 27) u91 91),Z1723,Z1723⟩,⟨(R u113 Z2603 113),Z6382,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4084,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u1 Z195 1)⟩,⟨(R Z1038 u88 88),(R (R Z4967 u27 27) u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1944,(R Z5621 u120 120),Z1944,Z1944⟩,⟨(R u49 Z2895 49),(R Z6574 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z347,Z4278,(R Z7616 u44 44),Z347⟩,⟨Z1223,Z5118,Z1223,Z1223⟩,⟨Z2236,Z5994,Z2236,Z2236⟩,⟨Z3333,(R (R Z6784 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z561 u91 91),(R Z4538 u120 120),(R Z7820 u44 44),(R Z561 u91 91)⟩,⟨(R u93 Z1488 93),Z5259,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6186 u88 88),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3591,(R Z6958 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R (R (R Z7404 u16 16) u44 44) u80 80),(R u1 Z92 1)⟩,⟨Z933,(R Z4831 u106 106),Z933,Z933⟩,⟨(R Z1791 u39 39),Z5476,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2670,Z6434,Z2670,Z2670⟩⟩,⟨⟨Z275,Z4135,(R (R (R Z7488 u16 16) u64 64) u80 80),Z275⟩,⟨Z1119,(R (R (R Z4995 u27 27) u91 91) u106 106),Z1119,Z1119⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R (R Z5673 u27 27) u91 91) u106 106),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6640 u44 44),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z406,(R Z4343 u106 106),(R (R Z7668 u44 44) u88 88),Z406⟩,⟨Z1336,Z5143,Z1336,Z1336⟩,⟨(R u45 Z2302 45),Z6036,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3385,Z6808,Z3385,Z3385⟩⟩,⟨⟨Z601,Z4604,Z601,Z601⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5318,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2505 49),Z6254,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3642,(R (R Z7077 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨Z990,(R Z4872 u120 120),Z990,Z990⟩,⟨Z1846,(R (R (R Z5528 u27 27) u91 91) u120 120),Z1846,Z1846⟩,⟨Z2747,(R Z6476 u88 88),Z2747,Z2747⟩⟩,⟨⟨Z294,Z4171,(R Z7532 u44 44),Z294⟩,⟨Z1167,(R Z5047 u120 120),Z1167,Z1167⟩,⟨(R u104 Z2071 104),(R Z5733 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u60 Z3054 60),Z6692,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z476,(R (R Z4422 u27 27) u91 91),(R Z7716 u44 44),Z476⟩,⟨Z1359,Z5194,Z1359,Z1359⟩,⟨(R u109 Z2325 109),Z6082,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,Z6853,Z3454,Z3454⟩⟩,⟨⟨Z671,Z4740,Z671,Z671⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5356 u27 27) u91 91) u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2522,(R (R Z6308 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3710,(R Z7138 u44 44),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R Z7154 u44 44),(R u1 Z8 1)⟩,⟨Z696,Z4753,Z696,Z696⟩,⟨(R u93 Z1582 93),Z5364,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z160,Z4006,(R (R (R Z7429 u16 16) u80 80) u88 88),Z160⟩,⟨Z995,Z4907,Z995,Z995⟩,⟨(R u104 Z1851 104),Z5537,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2757,(R (R Z6492 u64 64) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z299,Z4194,(R Z7538 u64 64),Z299⟩,⟨(R Z1195 u88 88),Z5064,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5754 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6708 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z491,(R Z4441 u106 106),(R Z7734 u44 44),Z491⟩,⟨(R u60 Z1428 60),Z5208,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2331 45),Z6102,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,(R Z6865 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7220 u44 44),(R u65 Z34 65)⟩,⟨Z776,Z4784,Z776,Z776⟩,⟨(R (R Z1658 u80 80) u88 88),Z5421,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2575,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z184,Z4056,(R (R Z7447 u16 16) u80 80),Z184⟩,⟨Z1018,(R (R Z4940 u27 27) u91 91),Z1018,Z1018⟩,⟨(R u45 Z1879 45),(R (R Z5593 u27 27) u91 91),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6544 u44 44),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u103 Z333 103),Z4235,(R Z7590 u44 44),(R u103 Z333 103)⟩,⟨Z1212,(R Z5098 u120 120),Z1212,Z1212⟩,⟨Z2218,Z5964,Z2218,Z2218⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6751,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z534,(R (R Z4496 u27 27) u91 91),(R Z7779 u44 44),Z534⟩,⟨(R u29 Z1470 29),(R Z5240 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2386 45),Z6150,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,(R (R Z6936 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R (R Z7305 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z920,Z4808,Z920,Z920⟩,⟨Z1737,(R (R Z5449 u27 27) u91 91),Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R Z6404 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z4103,(R (R Z7474 u16 16) u80 80),Z244⟩,⟨(R u93 Z1070 93),Z4974,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1951 104),(R Z5643 u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2934 113),Z6584,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z365,Z4318,(R Z7629 u64 64),Z365⟩,⟨(R u93 Z1299 93),(R (R Z5127 u27 27) u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z3352,(R (R Z6790 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z568,(R Z4564 u106 106),(R (R Z7829 u44 44) u64 64),Z568⟩,⟨(R u93 Z1493 93),(R Z5278 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z6210,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3616,(R (R Z6981 u64 64) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z959,(R (R Z4840 u27 27) u91 91),Z959,Z959⟩,⟨Z1815,(R Z5499 u120 120),Z1815,Z1815⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6448 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z283,(R (R Z4144 u27 27) u91 91),Z7495,Z283⟩,⟨(R Z1142 u88 88),(R Z5005 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2022 103),(R (R (R (R Z5689 u27 27) u91 91) u106 106) u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2999,Z6658,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),(R Z4356 u120 120),(R (R Z7677 u64 64) u88 88),(R u65 Z441 65)⟩,⟨Z1347,(R Z5158 u106 106),Z1347,Z1347⟩,⟨(R u109 Z2314 109),Z6052,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R (R Z6822 u44 44) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z612 u80 80),(R Z4655 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5329,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2510 113),Z6270,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3653,Z7086,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z7169 u64 64),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),Z4757,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1628 u64 64),(R Z5375 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2531 49),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z165,Z4015,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z165⟩,⟨Z999,Z4912,Z999,Z999⟩,⟨(R u104 Z1855 104),Z5546,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2783 u120 120),(R Z6508 u44 44),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z308,(R (R Z4206 u27 27) u91 91),(R Z7560 u64 64),Z308⟩,⟨(R Z1199 u88 88),(R Z5069 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2157 u44 44),(R Z5779 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6731,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z502,Z4450,(R Z7750 u44 44),Z502⟩,⟨(R u60 Z1432 60),Z5213,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6114,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3467,Z6875,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R Z7250 u44 44),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4789,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5427 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z6358,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z188,Z4068,(R (R (R Z7452 u16 16) u64 64) u80 80),Z188⟩,⟨Z1025,(R (R Z4954 u27 27) u91 91),Z1025,Z1025⟩,⟨(R u109 Z1906 109),Z5602,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2853,Z6552,Z2853,Z2853⟩⟩,⟨⟨Z340,Z4258,(R Z7596 u64 64),Z340⟩,⟨Z1216,(R Z5108 u106 106),Z1216,Z1216⟩,⟨Z2223,Z5978,Z2223,Z2223⟩,⟨Z3319,Z6766,Z3319,Z3319⟩⟩,⟨⟨Z543,(R (R (R Z4500 u27 27) u91 91) u120 120),(R Z7786 u64 64),Z543⟩,⟨(R u29 Z1475 29),(R (R Z5247 u27 27) u91 91),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2409 109),Z6170,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3546,(R (R Z6941 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R Z7381 u44 44),(R u65 Z70 65)⟩,⟨Z924,Z4816,Z924,Z924⟩,⟨(R Z1762 u106 106),Z5458,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2628,Z6414,Z2628,Z2628⟩⟩,⟨⟨Z262,Z4122,(R (R Z7480 u16 16) u80 80),Z262⟩,⟨Z1091,Z4981,Z1091,Z1091⟩,⟨(R u104 Z1964 104),(R (R Z5657 u27 27) u91 91),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u60 Z2950 60),Z6592,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4326,(R (R Z7645 u44 44) u88 88),(R (R Z378 u16 16) u40 40)⟩,⟨Z1322,(R (R Z5132 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2286,Z6016,Z2286,Z2286⟩,⟨Z3359,(R Z6794 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4576 u120 120),(R Z7836 u64 64),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1497 93),(R Z5293 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u104 Z2475 104),Z6222,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3620,(R (R Z7068 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R (R Z7414 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z972,(R (R (R Z4845 u27 27) u91 91) u120 120),Z972,Z972⟩,⟨Z1828,Z5516,Z1828,Z1828⟩,⟨(R u49 Z2693 49),(R Z6458 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z287,Z4155,(R (R Z7505 u44 44) u88 88),Z287⟩,⟨Z1146,Z5016,Z1146,Z1146⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5708,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u63 Z3016 63),Z6668,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z459,(R (R Z4376 u27 27) u91 91),(R (R Z7687 u64 64) u88 88),Z459⟩,⟨Z1352,(R Z5172 u106 106),Z1352,Z1352⟩,⟨(R u109 Z2318 109),Z6062,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,(R Z6838 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z617 u80 80),(R Z4680 u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1529 93),Z5334,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3671,(R Z7100 u44 44),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R (R Z7193 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z746 u16 16),Z4768,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5385,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z173,Z4031,(R (R Z7438 u16 16) u80 80),Z173⟩,⟨Z1003,Z4923,Z1003,Z1003⟩,⟨Z1859,Z5554,Z1859,Z1859⟩,⟨Z2787,Z6520,Z2787,Z2787⟩⟩,⟨⟨(R Z323 u39 39),Z4216,(R (R Z7571 u44 44) u88 88),(R Z323 u39 39)⟩,⟨Z1204,Z5079,Z1204,Z1204⟩,⟨(R Z2162 u44 44),(R Z5807 u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6739,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4471 u27 27) u91 91),Z7756,(R Z509 u106 106)⟩,⟨Z1451,Z5224,Z1451,Z1451⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6128,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3493,(R Z6882 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R Z7273 u44 44),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4795 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6374 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z192,(R (R Z4075 u27 27) u91 91),(R (R Z7459 u16 16) u80 80),Z192⟩,⟨Z1035,Z4961,Z1035,Z1035⟩,⟨Z1930,(R Z5618 u106 106),Z1930,Z1930⟩,⟨(R (R Z2865 u40 40) u64 64),Z6562,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4268 u27 27) u91 91),(R Z7604 u64 64),(R u103 Z344 103)⟩,⟨Z1220,(R (R Z5115 u27 27) u91 91),Z1220,Z1220⟩,⟨Z2230,Z5988,Z2230,Z2230⟩,⟨Z3325,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z556,(R Z4526 u106 106),(R Z7795 u64 64),Z556⟩,⟨(R u93 Z1485 93),(R (R Z5252 u27 27) u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z6178,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3566,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R (R Z7400 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z930,(R Z4822 u120 120),Z930,Z930⟩,⟨(R Z1787 u39 39),(R Z5469 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u60 Z2648 60),Z6426,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z267,Z4130,(R (R (R Z7485 u16 16) u64 64) u80 80),Z267⟩,⟨Z1111,(R (R Z4991 u27 27) u91 91),Z1111,Z1111⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5666 u27 27) u91 91),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u60 Z2961 60),(R Z6632 u44 44),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u104 Z386 104),Z4334,(R Z7655 u88 88),(R u104 Z386 104)⟩,⟨Z1330,Z5139,Z1330,Z1330⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6028 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3378,Z6803,Z3378,Z3378⟩⟩,⟨⟨Z595,(R Z4596 u106 106),(R Z7847 u64 64),Z595⟩,⟨(R u29 Z1501 29),Z5314,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),Z6244,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3637,(R (R Z7073 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R (R Z7419 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z986 u91 91),Z4859,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z5525 u27 27) u91 91) u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2734,(R Z6470 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z291,(R Z4163 u106 106),Z7516,Z291⟩,⟨Z1155,(R Z5036 u106 106),Z1155,Z1155⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5719,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R Z3049 u91 91) u124 124),Z6678,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z471,Z4400,(R Z7712 u44 44),Z471⟩,⟨Z1356,(R Z5179 u120 120),Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R Z6076 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,(R Z6849 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4737,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z5342,Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3677,(R (R Z7117 u64 64) u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R (R Z7199 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z771 u80 80),Z4773,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5408 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z178,(R Z4036 u120 120),(R (R Z7442 u16 16) u80 80),Z178⟩,⟨Z1007,Z4928,Z1007,Z1007⟩,⟨(R u104 Z1863 104),(R Z5577 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2805 63),(R Z6532 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z329,(R Z4227 u106 106),(R Z7581 u44 44),Z329⟩,⟨Z1208,(R (R Z5090 u27 27) u91 91),Z1208,Z1208⟩,⟨(R Z2211 u44 44),Z5956,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),Z6745,(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z513,(R (R Z4490 u27 27) u91 91),(R Z7767 u64 64),Z513⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5231 u120 120),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6142 u44 44),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3500,(R Z6910 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z905,Z4802,Z905,Z905⟩,⟨Z1724,(R (R Z5444 u27 27) u91 91),Z1724,Z1724⟩,⟨(R u113 Z2604 113),Z6386,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4085,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u65 Z221 65)⟩,⟨Z1039,Z4968,Z1039,Z1039⟩,⟨(R Z1945 u40 40),(R Z5632 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2907 49),(R Z6576 u44 44),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z353,Z4296,Z7620,Z353⟩,⟨Z1224,(R Z5120 u106 106),Z1224,Z1224⟩,⟨Z2237,Z5996,Z2237,Z2237⟩,⟨Z3335,(R (R (R Z6786 u16 16) u44 44) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z562 u91 91),(R Z4539 u120 120),(R Z7821 u44 44),(R Z562 u91 91)⟩,⟨(R u93 Z1489 93),(R Z5261 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6194,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3596,(R Z6970 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R (R Z7405 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z934,Z4833,Z934,Z934⟩,⟨(R u103 Z1796 103),(R Z5477 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6436,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z276,Z4136,(R Z7489 u88 88),Z276⟩,⟨Z1120,(R (R Z4996 u27 27) u91 91),Z1120,Z1120⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5674 u27 27) u91 91),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6644 u44 44),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4344 u106 106),(R (R Z7669 u44 44) u88 88),(R u1 Z408 1)⟩,⟨Z1337,(R Z5144 u120 120),Z1337,Z1337⟩,⟨(R u45 Z2303 45),Z6038,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3390,Z6809,Z3390,Z3390⟩⟩,⟨⟨Z605,(R Z4606 u120 120),Z605,Z605⟩,⟨(R u29 Z1505 29),Z5321,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6256,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3644,(R (R Z7078 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,Z3992,(R (R (R Z7424 u16 16) u80 80) u88 88),Z139⟩,⟨Z991,(R (R Z4885 u106 106) u120 120),Z991,Z991⟩,⟨Z1847,Z5532,Z1847,Z1847⟩,⟨(R u62 Z2748 62),(R Z6478 u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z295,(R Z4174 u120 120),Z7534,Z295⟩,⟨Z1172,Z5058,Z1172,Z1172⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z5734 u106 106) u120 120),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u60 Z3056 60),Z6696,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z478,(R (R Z4424 u27 27) u91 91),(R (R Z7717 u44 44) u64 64),Z478⟩,⟨Z1413,(R (R Z5196 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z6086,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,Z6854,Z3455,Z3455⟩⟩,⟨⟨(R Z692 u16 16),(R Z4744 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5357 u27 27) u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3712,Z7140,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R (R Z7157 u44 44) u64 64),(R u1 Z18 1)⟩,⟨Z714,Z4754,Z714,Z714⟩,⟨(R u93 Z1593 93),(R Z5366 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z162,Z4010,(R (R (R Z7430 u16 16) u80 80) u88 88),Z162⟩,⟨Z996,(R (R Z4909 u27 27) u91 91),Z996,Z996⟩,⟨Z1852,(R Z5538 u120 120),Z1852,Z1852⟩,⟨Z2770,Z6494,Z2770,Z2770⟩⟩,⟨⟨Z300,Z4200,(R Z7547 u44 44),Z300⟩,⟨(R Z1196 u88 88),(R Z5066 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2133 u106 106),(R Z5757 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6712 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z496,(R Z4442 u106 106),(R Z7740 u64 64),Z496⟩,⟨(R u60 Z1429 60),Z5209,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6106,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3463,(R (R Z6868 u44 44) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R (R Z7231 u44 44) u88 88),Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z4785,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z5422,Z1659,Z1659⟩,⟨(R u49 Z2576 49),Z6350,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z185,Z4062,(R (R Z7448 u16 16) u80 80),Z185⟩,⟨Z1019,(R Z4945 u106 106),Z1019,Z1019⟩,⟨(R u45 Z1880 45),(R (R (R Z5594 u27 27) u91 91) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2841,Z6546,Z2841,Z2841⟩⟩,⟨⟨Z334,(R Z4240 u120 120),Z7592,Z334⟩,⟨Z1213,Z5102,Z1213,Z1213⟩,⟨Z2219,Z5968,Z2219,Z2219⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z6755,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z536 u27 27),(R (R (R Z4497 u27 27) u91 91) u120 120),(R Z7780 u44 44),(R Z536 u27 27)⟩,⟨(R u29 Z1471 29),Z5241,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6154,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3531,(R (R Z6937 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z921,(R Z4809 u120 120),Z921,Z921⟩,⟨(R Z1759 u106 106),(R (R (R Z5450 u27 27) u91 91) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2615 113),Z6408,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z247,Z4104,(R (R Z7476 u16 16) u80 80),Z247⟩,⟨(R u93 Z1076 93),(R Z4975 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1961 104),(R (R Z5653 u27 27) u91 91),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2939 113),Z6586,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4319,(R Z7631 u64 64),(R Z374 u16 16)⟩,⟨(R Z1304 u91 91),(R (R Z5128 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2273,Z6010,Z2273,Z2273⟩,⟨Z3353,(R (R Z6791 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z573,Z4568,(R Z7830 u44 44),Z573⟩,⟨(R u93 Z1494 93),Z5279,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u104 Z2466 104),Z6212,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3617,(R Z7017 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z104 1)⟩,⟨(R Z960 u27 27),(R (R (R Z4842 u27 27) u91 91) u106 106),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1818,(R (R Z5509 u27 27) u91 91),Z1818,Z1818⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6450 u88 88),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z284,Z4146,Z7498,Z284⟩,⟨(R Z1143 u88 88),Z5007,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2023 103),(R (R Z5693 u27 27) u91 91),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6660,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4370,(R (R Z7681 u64 64) u88 88),(R u65 Z446 65)⟩,⟨Z1348,Z5159,Z1348,Z1348⟩,⟨(R u109 Z2315 109),(R Z6054 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3397,(R Z6824 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R Z613 u80 80),(R Z4656 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5330,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2511 113),Z6272,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3654,(R Z7094 u64 64),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7172 u64 64),(R u65 Z22 65)⟩,⟨(R Z721 u80 80),Z4758,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5377,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z166,Z4016,(R (R Z7434 u16 16) u80 80),Z166⟩,⟨Z1000,Z4915,Z1000,Z1000⟩,⟨(R u104 Z1856 104),(R Z5547 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6510,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z314,(R (R Z4208 u27 27) u91 91),(R Z7563 u64 64),Z314⟩,⟨Z1200,Z5074,Z1200,Z1200⟩,⟨(R Z2158 u44 44),(R Z5796 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6733 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z506,Z4451,(R Z7751 u44 44),Z506⟩,⟨(R u60 Z1433 60),Z5217,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2336 45),Z6118,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3488,(R Z6877 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R Z7258 u44 44),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4790,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5431 u27 27) u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z6362,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z189,Z4070,(R (R (R Z7454 u16 16) u44 44) u80 80),Z189⟩,⟨Z1029,Z4955,Z1029,Z1029⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5603,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6554,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z4262,(R Z7598 u44 44),(R u103 Z341 103)⟩,⟨Z1217,Z5109,Z1217,Z1217⟩,⟨Z2224,Z5980,Z2224,Z2224⟩,⟨Z3320,Z6770,Z3320,Z3320⟩⟩,⟨⟨Z545,Z4514,Z7788,Z545⟩,⟨(R u29 Z1477 29),(R (R Z5248 u27 27) u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6173 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3547,(R (R Z6942 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R (R Z7382 u44 44) u64 64),(R u65 Z71 65)⟩,⟨Z926,Z4817,Z926,Z926⟩,⟨(R Z1763 u106 106),Z5459,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2645 60),Z6416,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z263,Z4123,(R (R Z7481 u16 16) u80 80),Z263⟩,⟨Z1095,(R Z4984 u106 106),Z1095,Z1095⟩,⟨(R u104 Z1966 104),(R (R Z5658 u27 27) u91 91),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6596,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4331,(R Z7647 u88 88),(R (R Z379 u16 16) u40 40)⟩,⟨Z1323,(R (R Z5133 u27 27) u91 91),Z1323,Z1323⟩,⟨(R (R Z2291 u106 106) u124 124),Z6020,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3372,Z6797,Z3372,Z3372⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4593 u106 106),(R Z7841 u64 64),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1498 93),(R (R Z5294 u106 106) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u104 Z2478 104),(R Z6232 u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3632,(R (R Z7069 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R (R (R Z7416 u16 16) u44 44) u80 80),(R u65 Z118 65)⟩,⟨(R Z983 u91 91),Z4849,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1834,(R (R Z5521 u27 27) u91 91),Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z6460 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z288,Z4156,(R Z7506 u88 88),Z288⟩,⟨(R Z1147 u88 88),Z5023,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5711,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6672 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z460,Z4378,(R Z7696 u64 64),Z460⟩,⟨Z1353,(R Z5173 u106 106),Z1353,Z1353⟩,⟨(R u109 Z2319 109),Z6066,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3432,(R Z6841 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4733,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z5335,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3672,(R Z7106 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),Z4769,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1639,(R Z5398 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2552 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z174,Z4032,(R (R Z7439 u16 16) u80 80),Z174⟩,⟨Z1004,Z4924,Z1004,Z1004⟩,⟨Z1860,(R Z5555 u120 120),Z1860,Z1860⟩,⟨(R u63 Z2789 63),Z6524,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z324 u39 39),Z4219,(R Z7572 u88 88),(R Z324 u39 39)⟩,⟨Z1205,(R Z5081 u106 106),Z1205,Z1205⟩,⟨Z2189,(R (R Z5839 u106 106) u120 120),Z2189,Z2189⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6741 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4476 u27 27) u91 91),(R Z7758 u64 64),(R Z510 u106 106)⟩,⟨Z1453,(R Z5228 u106 106),Z1453,Z1453⟩,⟨(R u109 Z2357 109),Z6130,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3495,(R Z6883 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7275 u44 44),(R u1 Z43 1)⟩,⟨Z883,Z4799,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z6378,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z193,Z4078,(R (R (R Z7460 u16 16) u64 64) u80 80),Z193⟩,⟨(R Z1036 u88 88),(R Z4962 u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1934,Z5619,Z1934,Z1934⟩,⟨(R (R Z2866 u40 40) u64 64),Z6564,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z4270,(R Z7614 u44 44),(R u103 Z345 103)⟩,⟨Z1221,Z5116,Z1221,Z1221⟩,⟨Z2231,Z5990,Z2231,Z2231⟩,⟨Z3327,(R (R Z6782 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z559 u91 91),(R Z4527 u106 106),(R Z7796 u64 64),(R Z559 u91 91)⟩,⟨(R u93 Z1486 93),(R (R Z5253 u27 27) u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6182,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3585,(R Z6952 u44 44),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R (R Z7401 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z931,(R (R Z4826 u27 27) u91 91),Z931,Z931⟩,⟨(R Z1788 u39 39),(R Z5474 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2651,Z6428,Z2651,Z2651⟩⟩,⟨⟨Z268,Z4132,(R (R Z7486 u16 16) u80 80),Z268⟩,⟨Z1114,(R (R Z4992 u27 27) u91 91),Z1114,Z1114⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5667 u27 27) u91 91),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u60 Z2962 60),(R Z6636 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u104 Z392 104),Z4336,(R (R Z7659 u64 64) u88 88),(R u104 Z392 104)⟩,⟨Z1333,(R Z5141 u106 106),Z1333,Z1333⟩,⟨(R u45 Z2297 45),Z6030,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R Z6805 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z599,Z4602,(R Z7850 u64 64),Z599⟩,⟨(R u29 Z1502 29),Z5316,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),(R Z6246 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3639,(R (R (R Z7075 u16 16) u44 44) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R (R Z7421 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z988 u91 91),(R Z4861 u106 106),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5526 u27 27) u91 91),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u62 Z2743 62),(R Z6472 u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z292,(R Z4164 u106 106),(R Z7521 u64 64),Z292⟩,⟨Z1157,(R Z5037 u106 106),Z1157,Z1157⟩,⟨(R u104 Z2067 104),Z5720,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6680,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z472,(R Z4406 u120 120),(R Z7713 u44 44),Z472⟩,⟨Z1357,(R Z5183 u120 120),Z1357,Z1357⟩,⟨(R u109 Z2323 109),Z6078,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,Z6851,Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4738,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5345 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3707,(R Z7127 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R (R Z7200 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z772 u80 80),Z4775,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),Z5418,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2556 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z179,Z4050,(R (R (R Z7443 u16 16) u64 64) u80 80),Z179⟩,⟨Z1008,Z4932,Z1008,Z1008⟩,⟨Z1864,(R (R Z5587 u27 27) u91 91),Z1864,Z1864⟩,⟨(R Z2810 u39 39),Z6534,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4228 u106 106),Z7582,(R u103 Z330 103)⟩,⟨Z1209,Z5091,Z1209,Z1209⟩,⟨(R Z2212 u44 44),Z5958,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R Z6747 u64 64),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z517,(R (R Z4492 u27 27) u91 91),(R Z7776 u44 44),Z517⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z5235 u27 27) u91 91),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨Z2382,(R Z6144 u44 44),Z2382,Z2382⟩,⟨Z3501,Z6912,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R (R (R Z7300 u16 16) u44 44) u80 80),(R u65 Z63 65)⟩,⟨Z906,Z4803,Z906,Z906⟩,⟨Z1725,(R (R Z5445 u27 27) u91 91),Z1725,Z1725⟩,⟨(R u113 Z2605 113),Z6390,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4087,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z226 65)⟩,⟨(R Z1040 u88 88),Z4970,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1946 u40 40),(R Z5633 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2921 113),Z6578,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z354,(R Z4298 u120 120),(R Z7622 u64 64),Z354⟩,⟨Z1254,Z5121,Z1254,Z1254⟩,⟨Z2238,(R Z6002 u44 44),Z2238,Z2238⟩,⟨Z3337,(R (R Z6787 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z563 u91 91),Z4555,(R (R Z7822 u44 44) u64 64),(R Z563 u91 91)⟩,⟨(R u93 Z1490 93),Z5263,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6198,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3613,(R (R Z6975 u44 44) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R (R Z7406 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z936,(R Z4834 u120 120),Z936,Z936⟩,⟨(R u103 Z1808 103),(R Z5488 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6440,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z277,Z4138,Z7490,Z277⟩,⟨Z1138,(R (R Z4997 u27 27) u91 91),Z1138,Z1138⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5675 u27 27) u91 91),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z6648 u44 44),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z420 1),Z4349,(R (R Z7670 u44 44) u88 88),(R u1 Z420 1)⟩,⟨Z1343,Z5148,Z1343,Z1343⟩,⟨(R u45 Z2306 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3392,(R Z6811 u44 44),Z3392,Z3392⟩⟩,⟨⟨Z606,(R Z4607 u120 120),Z606,Z606⟩,⟨(R u29 Z1506 29),Z5322,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z6258,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3645,(R (R Z7079 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3996,(R (R (R Z7425 u16 16) u80 80) u88 88),Z141⟩,⟨Z992,(R Z4894 u120 120),Z992,Z992⟩,⟨Z1848,Z5533,Z1848,Z1848⟩,⟨(R u62 Z2749 62),(R Z6484 u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z296,(R Z4175 u120 120),Z7535,Z296⟩,⟨Z1187,Z5060,Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z5738,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3061 60),(R Z6698 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z483,Z4426,(R Z7726 u64 64),Z483⟩,⟨Z1424,(R Z5201 u106 106),Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z6090,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,(R Z6855 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z693 u16 16),(R Z4747 u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5358 u27 27) u91 91),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3719,Z7143,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31987 ok31987)
