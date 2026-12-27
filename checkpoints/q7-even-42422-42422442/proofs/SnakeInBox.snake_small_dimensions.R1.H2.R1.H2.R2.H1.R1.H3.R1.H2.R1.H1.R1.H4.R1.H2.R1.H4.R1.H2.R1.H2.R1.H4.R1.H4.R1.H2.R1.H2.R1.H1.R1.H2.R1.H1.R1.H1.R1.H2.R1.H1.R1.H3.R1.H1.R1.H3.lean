import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s31805 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 936838887815643172) (lf 57349)) (node (lf 10773348927598900822020) (lf 116557896908878) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441922748) (lf 9298167906335885885470) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 1135024762163953750) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217674757) (lf 3473789) (lf 140753461166128) (lf 42334217674757)) (node (lf 1062944631225090188) (lf 783709903281045528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 810742498443296812) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407344877742) (lf 140754333909014) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626131) (lf 1135006070465912884) (lf 1153049062452035672) (lf 99516339626131)) (node (lf 134702591025301) (lf 7895918118056491204636) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 100067638165556) (lf 48934106603593) (lf 48934106603593)) (node (lf 1024123) (lf 1071965571220619334) (lf 1024123) (lf 1024123))) (node (node (lf 5973155865) (lf 774706006990356510) (lf 5973155865) (lf 5973155865)) (node (lf 499739) (lf 92369580572702) (lf 499739) (lf 499739)) (node (lf 16980386013) (lf 963875879145553984) (lf 16980386013) (lf 16980386013)) (node (lf 3260709) (lf 972855590743572494) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3539287) (lf 8707908128071660404772) (lf 106501)) (node (lf 96218610196615) (lf 6346382606463792283672) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217785703672605851654) (lf 11678318638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 828747552983023628) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750411) (lf 9664593987) (lf 1153049060304551992) (lf 25840603750411)) (node (lf 131404458746023) (lf 819738700300075032) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544200349672429731860) (lf 1135001672419442732) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13577312605488242360368) (lf 1130534359360454692) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7822230220957683957892) (lf 138546787188803) (lf 1153056760107286632) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 774704905331245084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288921) (lf 1135006070465986612) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513900345000124) (lf 1044953871208480856) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269907) (lf 11275468872) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 7822203200455068467230) (lf 1466539) (lf 1466539)) (node (lf 6510338137) (lf 5235114056) (lf 6510338137) (lf 6510338137)) (node (lf 3457327) (lf 7674584206371291693076) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3195235) (lf 1044936275599491120) (lf 1543626759)) (node (lf 101166412513444) (lf 711652309108768792) (lf 101166412513444) (lf 101166412513444)) (node (lf 7047094345) (lf 11274911816) (lf 7047094345) (lf 7047094345)) (node (lf 7315742763) (lf 747682759824424974) (lf 7315742763) (lf 7315742763))) (node (node (lf 783713206245908618) (lf 1134992876326379548) (lf 8781623065464292442182) (lf 783713206245908618)) (node (lf 1466419) (lf 83570400493592) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 123156845821996) (lf 14832803989) (lf 14832803989)) (node (lf 1135041812513980628) (lf 101163324604464) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615582834835) (lf 14362001475) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 105563585773596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 8265006136212335362102) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 1099008059235991579) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572064459407374) (lf 1008901983707070510) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107741) (lf 100066161770526) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214430691536) (lf 917576) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522871) (lf 9076843000750429503508) (lf 3522871) (lf 3522871)))) (node (node (node (lf 145140366753796) (lf 3539313) (lf 140751447654448) (lf 145140366753796)) (node (lf 26941055131685) (lf 1008898685709058072) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523106831) (lf 14228455508) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639725) (lf 891797948303196180) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161436819) (lf 783720897659125804) (lf 8707836094666878156880) (lf 14161436819)) (node (lf 64325255864357) (lf 963853890657894424) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653084887) (lf 1008901980485648430) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986913385) (lf 138005084799024) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026205551489900690) (lf 83572548026392) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 7896161312436369653788) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 138550679928886) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 972854491231944716) (lf 3195157) (lf 3195157))) (node (node (lf 1297071879068287000) (lf 105562780581952) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4228309023) (lf 86868935409694) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 14227767374) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 1153030366324899862) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 7674737337554715590692) (lf 155659)) (node (lf 99517413499013) (lf 1179726) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 138549069316126) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 15033303136) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743115) (lf 85771571191836) (lf 1153030368606601272) (lf 95117487743115)) (node (lf 1433647) (lf 6715425574329711493144) (lf 1433647) (lf 1433647)) (node (lf 1712272) (lf 100067101294636) (lf 1712272) (lf 1712272)) (node (lf 62129856946281) (lf 137999715532836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525703317) (lf 1135007169977540662) (lf 1153051261475323992) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 86871887822876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288983) (lf 7822284277342989189172) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 1107994370387132486) (lf 2056435) (lf 2056435))) (node (node (lf 119309428007061) (lf 86871082860574) (lf 119309428007061) (lf 119309428007061)) (node (lf 417835) (lf 11275583518) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 12885540928) (lf 16980353181) (lf 16980353181)) (node (lf 3227943) (lf 9076626824669780443150) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 1153055656032239652) (lf 2483200005)) (node (lf 127004935774343) (lf 702645109854011416) (lf 127004935774343) (lf 127004935774343)) (node (lf 15436792007) (lf 1008905283852566580) (lf 15436792007) (lf 15436792007)) (node (lf 7584161893) (lf 1044920335097200652) (lf 7584161893) (lf 7584161893))) (node (node (lf 9961448981879698046982) (lf 92369177567256) (lf 9076870042139403075640) (lf 9961448981879698046982)) (node (lf 1071952929991475342) (lf 9297978751853001097240) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262711230484) (lf 94565516804140) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16443662547) (lf 891803996086911014) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 123151745384515) (lf 1153055660864077932) (lf 47830836387863)) (node (lf 101717107957927) (lf 783712104586002460) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509721) (lf 8265096207105371308084) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249042656) (lf 1130534362850115672) (lf 17249042656) (lf 17249042656))) (node (node (lf 6241361941) (lf 138549740568700) (lf 6241361941) (lf 6241361941)) (node (lf 2056363) (lf 95668115193886) (lf 2056363) (lf 2056363)) (node (lf 123710025179345) (lf 7516831816) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 1062930883168043028) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 1107986671322202160) (lf 4764917767)) (node (lf 127555698237604) (lf 8264852997332330070040) (lf 127555698237604) (lf 127555698237604)) (node (lf 5302231115) (lf 11275206728) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 972862741193359374) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731948684) (lf 864777994370547742) (lf 8781695123058330501190) (lf 9731948684)) (node (lf 7717969971) (lf 963853888912982040) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254343) (lf 98967723868206) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041811574325428) (lf 118757658394672) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118208171548823) (lf 917571) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 1134992876326420508) (lf 1515577) (lf 1515577)) (node (lf 614427) (lf 1135007169977581622) (lf 614427) (lf 614427)) (node (lf 3211529) (lf 1108015258960576620) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552459918) (lf 98965710766132) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980123837) (lf 7822284265248361283614) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 639052) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 1153051256911921172) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3375481) (lf 1108004263508508720) (lf 1138699)) (node (lf 59926672416781) (lf 6715389545532692463640) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 123156577517664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233580) (lf 1071938082556829716) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004465171) (lf 954857684640227372) (lf 9076843033735778336848) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 9298167903037351002136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 963865983540903982) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815033) (lf 891813891691561016) (lf 7986815033) (lf 7986815033))) (node (node (lf 1253401) (lf 1134990678645768216) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 963856089681149980) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 1008911876090298432) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 8707754992490189996044) (lf 3391773) (lf 3391773))) (node (node (lf 319523) (lf 1135012668878323776) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 86868935426078) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 15033172046) (lf 16443580645) (lf 16443580645)) (node (lf 3342663) (lf 8781623039076013375510) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 8560226089090658467876) (lf 1204357)) (node (lf 8412526037914533249156) (lf 14362476630) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1736836) (lf 94569274900524) (lf 1736836) (lf 1736836)) (node (lf 16577798375) (lf 129752774959212) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 105562780491840) (lf 8560262128882793775160) (lf 95118293082253)) (node (lf 61026184060943) (lf 810731501045317656) (lf 61026184060943) (lf 61026184060943)) (node (lf 7718215763) (lf 7896071249239915102252) (lf 7718215763) (lf 7718215763)) (node (lf 62129856913457) (lf 936838887815544859) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626117) (lf 1008911876090257472) (lf 1153056759033544792) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 92369446338588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 98961147363380) (lf 5973401625) (lf 5973401625)) (node (lf 14020088513050675347516) (lf 140754334302278) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118759605084310) (lf 1008893187614048286) (lf 118759605084310) (lf 118759605084310)) (node (lf 1548467) (lf 7822194193255813709854) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 116561118134336) (lf 6510338079) (lf 6510338079)) (node (lf 3375405) (lf 9076770939857856561166) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 702645112269930520) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 126458200121478) (lf 864791195288076342) (lf 126458200121478) (lf 126458200121478)) (node (lf 128108541542568) (lf 1071941932861472780) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96216999387275) (lf 83567715835928) (lf 7969930297422576746566) (lf 96216999387275)) (node (lf 35737416622125) (lf 864774696573861912) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443416787) (lf 11543363628) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 1044926383417786406) (lf 2007157) (lf 2007157))) (node (node (lf 47832446984211) (lf 116553870327875) (lf 1153056760912593012) (lf 47832446984211)) (node (lf 135802102669479) (lf 810733702350274588) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311374647448) (lf 9298167918430513791028) (lf 119311374647448) (lf 119311374647448)) (node (lf 17248813248) (lf 1071984265065775208) (lf 17248813248) (lf 17248813248))) (node (node (lf 103914386137229) (lf 864785696119324716) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575917) (lf 7822230222052832739358) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474265) (lf 1135023662652096584) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391797) (lf 7969885233938512265236) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3162479) (lf 1062958370958917680) (lf 13355835527)) (node (lf 7181033515) (lf 783718704340123672) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162573) (lf 11275206732) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 1071941932995690510) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1204243) (lf 954849988058832926) (lf 9076861042636729712710) (lf 1204243)) (node (lf 12282388627) (lf 963853888912998424) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 864786791067549742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 65428660084791) (lf 129752774836272) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100615985488019) (lf 92369178460184) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 963856087936237596) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 12214452278) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 1130538762373087342) (lf 3326217) (lf 3326217))) (node (node (lf 6509813789) (lf 12080775220) (lf 6509813789) (lf 6509813789)) (node (lf 12684992669) (lf 9298023791147809767454) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 14227767372) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1153056754470141972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3506553) (lf 1108013059601662000) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 774702704026288152) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412365) (lf 1376368) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1130537656821645332) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 11543273516) (lf 1153051260938453072) (lf 46732801155093)) (node (lf 101716973740197) (lf 138548666662936) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 9298122879135705120814) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852466233) (lf 1130517868967493702) (lf 7852466233) (lf 7852466233))) (node (node (lf 204823) (lf 783712106733486108) (lf 204823) (lf 204823)) (node (lf 106115288604825) (lf 123155772080156) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321693) (lf 105558351380544) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 9002983962463372509196) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 117657408553032) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 954849989938020382) (lf 1581121) (lf 1581121)) (node (lf 1941733) (lf 117661971955796) (lf 1941733) (lf 1941733)) (node (lf 3457353) (lf 1153049058022850582) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 9076734923155465437220) (lf 1335431)) (node (lf 10846928735012479320070) (lf 1179760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 11544100908) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 738675560435449868) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907479523466) (lf 9664315459) (lf 9076770962947600744504) (lf 774704907479523466)) (node (lf 91276186993368266130636814) (lf 98966247473176) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134419) (lf 94563235069996) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 1130531060825522212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6641530511650192507012) (lf 5100863555) (lf 9076870068527682142312) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 11275567132) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385289) (lf 1135006070465953844) (lf 5973385289) (lf 5973385289)) (node (lf 141304224719085) (lf 1130533262801600592) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 253979) (lf 94569275457580) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 94568603549726) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 123158187999296) (lf 15101321431) (lf 15101321431)) (node (lf 3506477) (lf 6789077440436839301140) (lf 3506477) (lf 3506477)))) (node (node (node (lf 122887) (lf 3490145) (lf 1153052357631524902) (lf 122887)) (node (lf 101716168335525) (lf 6420178589958019465240) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973286983) (lf 105564391194688) (lf 5973286983) (lf 5973286983)) (node (lf 15638233256) (lf 698139315632504846) (lf 15638233256) (lf 15638233256))) (node (node (lf 96217938911371) (lf 85766739353628) (lf 9076734941847163109446) (lf 96217938911371)) (node (lf 1369129474381430828) (lf 105563317338136) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16443449557) (lf 116559775957036) (lf 16443449557) (lf 16443449557)) (node (lf 7852433461) (lf 1130534359494672422) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517438318590189256710) (lf 1008922871206674499) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 864776895462899740) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 138550545711156) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 140753058619496) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873420) (lf 94567664582700) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 98966650126366) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714764496) (lf 14362001480) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 9002947938064399990804) (lf 3359031) (lf 3359031)))) (node (node (node (lf 891803995751956615) (lf 3441009) (lf 1062963868517138480) (lf 891803995751956615)) (node (lf 11745452171) (lf 92369177870360) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1376334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 738675560972320788) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 10603749406) (lf 9076897071433748742214) (lf 12013707411)) (node (lf 31339638579237) (lf 8265096191712208519192) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215052822) (lf 864786793483468846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805928128694) (lf 130850138996784) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782210711) (lf 819738704729260056) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 10469605404) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 117659958689846) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 8707529812508821061644) (lf 3195149) (lf 3195149))) (node (node (lf 4362313753) (lf 1008906381753581622) (lf 4362313753) (lf 4362313753)) (node (lf 4362592311) (lf 10603790366) (lf 4362592311) (lf 4362592311)) (node (lf 1089999768121016482) (lf 15033172044) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3473729) (lf 1071939182068629526) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7453250302387237781643) (lf 3375485) (lf 1108015258624950320) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 94568200896536) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 95669054717996) (lf 62128917192783) (lf 62128917192783)) (node (lf 61029808201775) (lf 85222217875478) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 83418980840614172431630340) (lf 11677491246) (lf 8707908156658962727000) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 711654507863588892) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 11677859886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872483031964266987576) (lf 1130531063107223622) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 3825410069) (lf 954848892573876252) (lf 3825410069) (lf 3825410069)) (node (lf 833265998702641304) (lf 774711505488019486) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369933) (lf 105560633081920) (lf 8389369933) (lf 8389369933)) (node (lf 3277089) (lf 7674584203072756809742) (lf 3277089) (lf 3277089))) (node (node (lf 29140078338053) (lf 116557896908876) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197728441) (lf 963857189192777758) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876133) (lf 14227996756) (lf 1876133) (lf 1876133)) (node (lf 3457357) (lf 9076897045045469675542) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 972867685371478052) (lf 90117)) (node (lf 99517413531813) (lf 123154966773838) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922744) (lf 123155906297886) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 14362214486) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3506557) (lf 140753863868464) (lf 42334217805837)) (node (lf 1062952877763674252) (lf 7895990173451506008088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716473473078771784) (lf 9297969755648862617644) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16040935598) (lf 747687708499165220) (lf 16040935598) (lf 16040935598))) (node (node (lf 117108525670547) (lf 12080144436) (lf 8781713147352444665944) (lf 117108525670547)) (node (lf 103915996881045) (lf 8264852999531353325596) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 864790089333997620) (lf 5973401685) (lf 5973401685)) (node (lf 1007731) (lf 1130534361642156102) (lf 1007731) (lf 1007731))) (node (node (lf 101715094462613) (lf 783713206245113886) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007677) (lf 954855490583167006) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 1008911876090347584) (lf 15101304989) (lf 15101304989)) (node (lf 3309861) (lf 1071934784022118414) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3359067) (lf 9076861023945032040484) (lf 172037)) (node (lf 127005338443943) (lf 6420169582758764707864) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 819754099502661684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 891797947766325260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789794827) (lf 138548129792067) (lf 9003074058645175894072) (lf 43432789794827)) (node (lf 131403384938639) (lf 7896026202248525037592) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 11543314476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 140754334023716) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7822230220957885309060) (lf 1335368) (lf 9076870070726705397868) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 94568469331996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 12080218164) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513899808129212) (lf 1130531064315183192) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269899) (lf 11275468876) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 8264925058224903012382) (lf 1466523) (lf 1466523)) (node (lf 6510321745) (lf 7516815432) (lf 6510321745) (lf 6510321745)) (node (lf 3506479) (lf 8781388850795878055956) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 1062950674377408560) (lf 2617368583)) (node (lf 127554691580068) (lf 711652309242986520) (lf 127554691580068) (lf 127554691580068)) (node (lf 7047159881) (lf 116559507521608) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133265261412394) (lf 85221681004558) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 783713206245908614) (lf 10469531676) (lf 9076770970644182138950) (lf 783713206245908614)) (node (lf 3691421747) (lf 10201137176) (lf 3691421747) (lf 3691421747)) (node (lf 16443416725) (lf 11543642156) (lf 16443416725) (lf 16443416725)) (node (lf 1135041812513980596) (lf 108862053597232) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118207768879251) (lf 1135030259721961539) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 954848888547246108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007699) (lf 105565330604086) (lf 1007699) (lf 1007699)) (node (lf 3514795) (lf 1099008061853302892) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 95667176210478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 864777994706092062) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 16912449608) (lf 843877) (lf 843877)) (node (lf 3277113) (lf 1153049057888632852) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1188989885655072772) (lf 3178869) (lf 1044953867785797680) (lf 1188989885655072772)) (node (lf 24741897609229) (lf 92369178198040) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 117659019378774) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 1130517865612050452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7748434236364146507923) (lf 810742495423397932) (lf 1153040265822011472) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 9298122867041077215256) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881943) (lf 11677532206) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913369) (lf 135250333057072) (lf 7986913369) (lf 7986913369))) (node (node (lf 7896026202252887867526) (lf 954846693550620696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 954848890426392604) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 105558217130048) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 1071933684510490636) (lf 3277077) (lf 3277077))) (node (node (lf 1297089471254331416) (lf 954868683783176256) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4228243487) (lf 1134993975838081054) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 117655261069390) (lf 7315693605) (lf 7315693605)) (node (lf 3211591) (lf 9076734915458884042774) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 8707755005684329529380) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 1008922874427998292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 783720904437121068) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 138553498501216) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049483) (lf 86871082819614) (lf 8781587028970692018232) (lf 95118293049483)) (node (lf 26941189349415) (lf 7084360455804573614104) (lf 26941189349415) (lf 26941189349415)) (node (lf 15034097808) (lf 864785691287486508) (lf 15034097808) (lf 15034097808)) (node (lf 62129856946257) (lf 828752501791981604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190661) (lf 12214362166) (lf 9076870059731589120088) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 783718704608559132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 864790092018352180) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056427) (lf 1107994368239648838) (lf 2056427) (lf 2056427))) (node (node (lf 101165338640532) (lf 86871082893342) (lf 101165338640532) (lf 101165338640532)) (node (lf 1007667) (lf 6420241643651337650206) (lf 1007667) (lf 1007667)) (node (lf 1826911) (lf 7896161332227578953792) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8560262105793049591822) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 828753594659766310) (lf 10000375941)) (node (lf 100617059360903) (lf 702645109988229144) (lf 100617059360903) (lf 100617059360903)) (node (lf 14362927238) (lf 98967321706548) (lf 14362927238) (lf 14362927238)) (node (lf 7584161865) (lf 1130531059214909452) (lf 7584161865) (lf 7584161865))) (node (node (lf 9961593105863866925062) (lf 92369177829400) (lf 9076897063737167347768) (lf 9961593105863866925062)) (node (lf 1071961176664260750) (lf 100065759117336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564368595) (lf 11543347244) (lf 14564368595) (lf 14564368595)) (node (lf 16443662515) (lf 1130512369261789222) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 7516815427) (lf 1153056760375722092) (lf 47832447000599)) (node (lf 101717107957911) (lf 95667980976156) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622493337) (lf 116560312827956) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249042624) (lf 140754334449752) (lf 17249042624) (lf 17249042624))) (node (node (lf 4093878285) (lf 1376400) (lf 4093878285) (lf 4093878285)) (node (lf 9224227824150015983770) (lf 7084360459103108497438) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490649) (lf 639048) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244337) (lf 1071938082557001748) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 140749836845104) (lf 4765048839)) (node (lf 1400875) (lf 711652311524687896) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 138549740404808) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 1044920335231418382) (lf 16040943819) (lf 16040943819))) (node (node (lf 114358941237388) (lf 86866250981406) (lf 9076843028238220197958) (lf 114358941237388)) (node (lf 12282405043) (lf 83570400526360) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 7896026214343152943150) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 138003205521456) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 16912449603) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 10469572636) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 12214403126) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227913) (lf 1130538762238869612) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140077751713934) (lf 98965710815284) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 7896071241543333707806) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1008922871206674508) (lf 1925349) (lf 1925349)) (node (lf 3473723) (lf 9003083046053221351444) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006739467) (lf 3408249) (lf 140751984590896) (lf 1006739467)) (node (lf 59926403915789) (lf 7084324427007554584600) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644899552838074382) (lf 1135030262674980960) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138554371817644) (lf 1071941933398343700) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 46732801122323) (lf 1008900880973979692) (lf 1153049061915164752) (lf 46732801122323)) (node (lf 93091568025198314593337364) (lf 123155503644696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 11677581358) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986683961) (lf 1062950677531951160) (lf 7986683961) (lf 7986683961))) (node (node (lf 1677910037) (lf 10201727000) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703145) (lf 117658213859356) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 105560633049152) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 9002902897670079692812) (lf 3440925) (lf 3440925))) (node (node (lf 352291) (lf 12886081600) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 1134993975838097438) (lf 12819292335) (lf 12819292335)) (node (lf 1908965) (lf 138546787516494) (lf 1908965) (lf 1908965)) (node (lf 3375433) (lf 9076770944255903072278) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 8707800041680603316260) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1135030261064368224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1867908) (lf 1008900885806055468) (lf 1867908) (lf 1867908)) (node (lf 15638257863) (lf 698136016963354636) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 10939924552) (lf 8707836081472738623544) (lf 95118293049477)) (node (lf 25841409253391) (lf 7822230218754297856024) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430150867) (lf 864785693971841068) (lf 14430150867) (lf 14430150867)) (node (lf 62129856716849) (lf 936838892849070116) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670533) (lf 1135012667535679552) (lf 8781713156148537688168) (lf 117108525670533)) (node (lf 1499191) (lf 954855490448949276) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 954862082686779444) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675216444) (lf 972891874627551259) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118759605084308) (lf 86871083188254) (lf 118759605084308) (lf 118759605084308)) (node (lf 1548459) (lf 7895981169550786134046) (lf 1548459) (lf 1548459)) (node (lf 6376054863) (lf 9298122889031309770816) (lf 6376054863) (lf 6376054863)) (node (lf 3391789) (lf 9076861011850404134926) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1220741) (lf 3408225) (lf 8707836071577133973542) (lf 1220741)) (node (lf 8486285992611741450374) (lf 85772107743256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 100066833006646) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541542568) (lf 1098955282677194764) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 87420906365063) (lf 83567716098072) (lf 8560226107782356140102) (lf 87420906365063)) (node (lf 62125695688749) (lf 7896071238244798824472) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916693) (lf 7896161321232462676012) (lf 14295916693) (lf 14295916693)) (node (lf 68727329415221) (lf 1130531060959739942) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47830836371463) (lf 117653516173379) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669463) (lf 98966515908636) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866671256) (lf 123157382692916) (lf 123159866671256) (lf 123159866671256)) (node (lf 141304157438144) (lf 1130534363923857512) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 846763051944411276) (lf 94567664287788) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575901) (lf 8264952079822667284510) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474257) (lf 14227767368) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424565) (lf 8707754996888236507156) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 1071965570347876400) (lf 11208417415)) (node (lf 11745468587) (lf 810740302104395800) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285802504266) (lf 138549740404812) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 59930564993069) (lf 1071934784895041550) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1543675923) (lf 1008893184392585246) (lf 1153051260267364422) (lf 1543675923)) (node (lf 16308953267) (lf 83570400542744) (lf 16308953267) (lf 16308953267)) (node (lf 103366625961301253300994070) (lf 864786791201767470) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805189939383) (lf 129750627352624) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532435) (lf 774702708455473176) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543159) (lf 1008892084881031196) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 8265096208204882935862) (lf 2056413) (lf 2056413)) (node (lf 3391755) (lf 140754334629998) (lf 3391755) (lf 3391755))) (node (node (lf 4362330137) (lf 100065222393910) (lf 4362330137) (lf 4362330137)) (node (lf 16980091053) (lf 105563719991326) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 14362001484) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 7674584207470803320854) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624254603) (lf 3539321) (lf 140753058463792) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 7895981166252251250712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434573) (lf 16912810108) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929839) (lf 140754333892628) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801187861) (lf 95662612267043) (lf 9003083079038570184784) (lf 46732801187861)) (node (lf 101716973740181) (lf 756691609286066204) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 117659421818926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7047159865) (lf 972886381565771846) (lf 7047159865) (lf 7047159865))) (node (node (lf 3825410071) (lf 864776900026302492) (lf 3825410071) (lf 3825410071)) (node (lf 7084382990303170461848) (lf 1134992876326748188) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6241820749) (lf 954868679756578880) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 9003074034455920082956) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 123154966773832) (lf 1400995) (lf 1400995)) (node (lf 4362575921) (lf 9298113863140357341214) (lf 4362575921) (lf 4362575921)) (node (lf 15906676901) (lf 1008922872280514644) (lf 15906676901) (lf 15906676901)) (node (lf 3375437) (lf 9003074039953478221846) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 8560262117887677497380) (lf 1204363)) (node (lf 10847144907794593103878) (lf 16912613500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 95668786495534) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 1130493675819008012) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 116557896908867) (lf 1153040264211398712) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 7084369463003828371480) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089988771796639890) (lf 954857684640268332) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129454063665) (lf 1062939682415673380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822122132367603810436) (lf 5235081283) (lf 1153052362060709992) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 6641602571436743295004) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385241) (lf 12080185396) (lf 5973385241) (lf 5973385241)) (node (lf 141304224719037) (lf 1130534362313244752) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221195) (lf 95668787085358) (lf 221195) (lf 221195)) (node (lf 1564843) (lf 7084333437505344225310) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 1135012667536048192) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 7305586274501646270484) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3514795) (lf 9076897053841562697766) (lf 188423)) (node (lf 128104447402149) (lf 6641539518842936737816) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028807) (lf 1008911880922333248) (lf 7047028807) (lf 7047028807)) (node (lf 1925227) (lf 698140415144149006) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911367) (lf 85767007789084) (lf 1153035867104346182) (lf 96217938911367)) (node (lf 1369155862660497452) (lf 954846689523990552) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14564368533) (lf 117659287601196) (lf 14564368533) (lf 14564368533)) (node (lf 68727329169461) (lf 1130538757541249062) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84023517546404981246148614) (lf 116555749425219) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 7896071240443822080028) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 864791188845625398) (lf 761883) (lf 761883)) (node (lf 3219847) (lf 140754334580840) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 1135001673762045996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 7822239229252087496734) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 1135030259721961544) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 8781623037976501747732) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899151877) (lf 3457393) (lf 1071971067906097200) (lf 4899151877)) (node (lf 15772016811) (lf 92369177903128) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153036) (lf 1008922876038611028) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722466349) (lf 1130493676355878932) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 11275624520) (lf 1153055658313941062) (lf 14161191059)) (node (lf 29140480991253) (lf 954846691403137048) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748167) (lf 9298023799943902789678) (lf 119311441748167) (lf 119311441748167)) (node (lf 1112522164304265398) (lf 138004682096688) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145159) (lf 864774701003046936) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 954848888547295260) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 9298167919530025418806) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 7305649320498383061004) (lf 3244301) (lf 3244301))) (node (node (lf 6509797401) (lf 12214992950) (lf 6509797401) (lf 6509797401)) (node (lf 4362592303) (lf 954849988058906654) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 917580) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 1107967979624464406) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155085) (lf 3391869) (lf 140753326932016) (lf 1155085)) (node (lf 130303739076749) (lf 7084333434206809341976) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 810742495758942252) (lf 53331750395977) (lf 53331750395977)) (node (lf 110620845065368920025317422) (lf 891797948437413910) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657363) (lf 864790088998453300) (lf 8781695132953935151192) (lf 86321931657363)) (node (lf 134702859493557) (lf 711654508132024348) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061472918) (lf 138550143057966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693418338057388088) (lf 1062958374113345606) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5972893717) (lf 1008892088102420508) (lf 5972893717) (lf 5972893717)) (node (lf 864792845495894168) (lf 783718704742776862) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6241755165) (lf 1135012667535753280) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 7969741115451901263886) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 9664593996) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624304824) (lf 9298122870339612098590) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 138552693194836) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 1153055655092715542) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 1071946878650023972) (lf 286725)) (node (lf 95119098552453) (lf 9664593998) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441906360) (lf 1134993975838375966) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927751) (lf 138552827412566) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887652997285959254020) (lf 3539325) (lf 140753998102576) (lf 9887652997285959254020)) (node (lf 8707709974640019669132) (lf 783709905562746904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1835217) (lf 98967589650476) (lf 1835217) (lf 1835217)) (node (lf 16040902830) (lf 1130494776941264932) (lf 16040902830) (lf 16040902830))) (node (node (lf 86321931657349) (lf 100060658950198) (lf 9003074076237361938520) (lf 86321931657349)) (node (lf 134702322458773) (lf 711654510547943452) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 864790089602433076) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007723) (lf 1098987171132375110) (lf 1007723) (lf 1007723))) (node (node (lf 119307280507029) (lf 810734804009386014) (lf 119307280507029) (lf 119307280507029)) (node (lf 516147) (lf 1008898686111711262) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 105560633098304) (lf 16980353237) (lf 16980353237)) (node (lf 3162407) (lf 140747018207246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 303109) (lf 3391835) (lf 1153051257985663012) (lf 303109)) (node (lf 100616656707719) (lf 7084252369413516525592) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821735768159698950) (lf 864790095776448564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 1130517865075179532) (lf 1908841) (lf 1908841))) (node (node (lf 43433863536651) (lf 1179715) (lf 9076861034940148318264) (lf 43433863536651)) (node (lf 855780147877691534) (lf 8264961083723387158552) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308436063486623764) (lf 954857684640301100) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1990771) (lf 91269867372582) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 589891) (lf 1153052362329145452) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 7084333436405832597532) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509781) (lf 1008905279020580916) (lf 123709622509781) (lf 123709622509781)) (node (lf 9335178535360133824700) (lf 1062968269717995608) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286173) (lf 116559508013140) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 783713204097630238) (lf 2056371) (lf 2056371)) (node (lf 6510288977) (lf 138546787221576) (lf 6510288977) (lf 6510288977)) (node (lf 3522863) (lf 8781397857995132813332) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 1071957873766367280) (lf 4764852231)) (node (lf 1044936279962468516) (lf 7822131139562495524888) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101532535098593321030) (lf 117659019165768) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040960235) (lf 891797947900542990) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 774706001822973982) (lf 1153040265150922822) (lf 783713206178758790)) (node (lf 3557187603) (lf 83568118824984) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406036) (lf 138550008840236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 138001997414448) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 87421443301511) (lf 15033172035) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651826838) (lf 1008892084880998428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679963) (lf 1008906378532159542) (lf 679963) (lf 679963)) (node (lf 3547567) (lf 1108015258624950299) (lf 3547567) (lf 3547567))) (node (node (lf 999886538786652302) (lf 11678122030) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 864777994974527518) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 123151745400908) (lf 843843) (lf 843843)) (node (lf 3309881) (lf 9003074038853966594068) (lf 3309881) (lf 3309881)))) (node (node (node (lf 145140366901254) (lf 3277173) (lf 1062968266563715120) (lf 145140366901254)) (node (lf 26941055082509) (lf 1134999475275661336) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 1135024765116842070) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554371817700) (lf 1044920335634071572) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1220629) (lf 819749694678155308) (lf 8707908152260916215888) (lf 1220629)) (node (lf 64324987297813) (lf 117657945423896) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 963865983540887598) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913337) (lf 138005219033136) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551489900678) (lf 1008889889079164952) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719529) (lf 116558702215196) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 954868679756546112) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 1098955282677366796) (lf 3162391) (lf 3162391))) (node (node (lf 1297089473536049176) (lf 1008911879311720512) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953575607) (lf 10603823134) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 14362001486) (lf 7852564517) (lf 7852564517)) (node (lf 3227975) (lf 1153035863883120662) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1153030367264423972) (lf 1106053)) (node (lf 8412526040113757855906) (lf 1135023663994601556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369674885) (lf 864785697729937452) (lf 15369674885) (lf 15369674885)) (node (lf 6912794663) (lf 16912449648) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 94567664214060) (lf 9076734934150581715000) (lf 86321394720901)) (node (lf 26941189316623) (lf 810731500642664472) (lf 26941189316623) (lf 26941189316623)) (node (lf 15034097808) (lf 864785691555921964) (lf 15034097808) (lf 15034097808)) (node (lf 62129856946225) (lf 891802896575283236) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235077) (lf 105558217089088) (lf 9076897081329353392216) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 810740302372831260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401673) (lf 9298023803242437673012) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 1130538759688732742) (lf 2072701) (lf 2072701))) (node (node (lf 118757524684948) (lf 86871082909726) (lf 118757524684948) (lf 118757524684948)) (node (lf 94905178124558540946620442) (lf 7084324430306089467934) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 954868681635692608) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 8707836058382994440206) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 972868784883105830) (lf 11074117765)) (node (lf 127005875364007) (lf 7895909108658213191704) (lf 127005875364007) (lf 127005875364007)) (node (lf 15436669062) (lf 1135006073419169844) (lf 15436669062) (lf 15436669062)) (node (lf 13282160193960349040712) (lf 1062934733606715404) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961593105864873598982) (lf 783709901133471768) (lf 1153055657374416952) (lf 9961593105864873598982)) (node (lf 1071961176664227982) (lf 864774696171208728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771155) (lf 1008900880974069804) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 1130517866820010022) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327059) (lf 138546787221571) (lf 1153055660998295662) (lf 30238650327059)) (node (lf 105015777091735) (lf 810733699665920028) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687700) (lf 8265105214304626065460) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304157438144) (lf 1062977065811017832) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 6241361933) (lf 783720902826508332) (lf 6241361933) (lf 6241361933)) (node (lf 1548349) (lf 810734799445983262) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 1008922871206674504) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 1098959680723877908) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 972886377069330480) (lf 10134610055)) (node (lf 3154485291) (lf 9297870665461944008728) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 1376328) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 1130531059349127182) (lf 1941613) (lf 1941613))) (node (node (lf 13959831694) (lf 86866519416862) (lf 1153049061244076102) (lf 13959831694)) (node (lf 12148170899) (lf 1134990677303197720) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 100067235512366) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 127553751547952) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879239) (lf 702645114417414168) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 85767142080540) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 1008906378532192310) (lf 1827037) (lf 1827037)) (node (lf 3260681) (lf 140754334613612) (lf 3260681) (lf 3260681))) (node (node (lf 2080612377) (lf 954862086713409588) (lf 2080612377) (lf 2080612377)) (node (lf 12685058205) (lf 8265006123018195828766) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 116555749425228) (lf 1990885) (lf 1990885)) (node (lf 3506491) (lf 9076870022348193775636) (lf 3506491) (lf 3506491)))) (node (node (node (lf 80396297311661228071944203) (lf 3424633) (lf 1062977062656868400) (lf 80396297311661228071944203)) (node (lf 90671650296583557193433100) (lf 774702703623634968) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1712209) (lf 15033761888) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 1071938083429924884) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 29139004497941) (lf 94565516730412) (lf 8781713142954398154832) (lf 29139004497941)) (node (lf 93091568025196665124454420) (lf 1134990677303492632) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 116559910174766) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852597337) (lf 1107986671658254392) (lf 7852597337) (lf 7852597337))) (node (node (lf 1677910037) (lf 711654512695427100) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703129) (lf 1008892085954936860) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 1135012667535720512) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 1153030365653811212) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 9664299080) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 10603839518) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 917582) (lf 15638241445) (lf 15638241445)) (node (lf 3408201) (lf 1153040261929697302) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 8781587017975575740452) (lf 1138823)) (node (lf 1368103) (lf 15033565280) (lf 1368103) (lf 1368103)) (node (lf 15302557828) (lf 94569275195436) (lf 15302557828) (lf 15302557828)) (node (lf 15638257831) (lf 698139315498287116) (lf 15638257831) (lf 15638257831))) (node (node (lf 702640716170477700) (lf 9664266307) (lf 8781623057767711047736) (lf 702640716170477700)) (node (lf 34637770711055) (lf 810731503327019032) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309199059) (lf 105564659515436) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695761) (lf 972867689868099620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136348821) (lf 12885426211) (lf 9076861061328427384936) (lf 117110136348821)) (node (lf 31339772796967) (lf 1008898685977493532) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 1008905279020531764) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050138345532) (lf 972891876976427088) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269787) (lf 1134993977180651550) (lf 1269787) (lf 1269787)) (node (lf 1548443) (lf 774706004842872862) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 117660629778496) (lf 6376054815) (lf 6376054815)) (node (lf 3440941) (lf 1153052356020912142) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3440993) (lf 8781623047872106397734) (lf 1351813)) (node (lf 8486322021408760414342) (lf 756691609017630744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416071) (lf 105564391145536) (lf 5436416071) (lf 5436416071)) (node (lf 128108541542568) (lf 1098963530625744908) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96216999387271) (lf 1134990677303123992) (lf 8707800060372300988486) (lf 96216999387271)) (node (lf 62126769446959) (lf 8265006119719660945432) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832836821) (lf 8265096202707324796972) (lf 14832836821) (lf 14832836821)) (node (lf 8389566549) (lf 1062940781927301158) (lf 8389566549) (lf 8389566549))) (node (node (lf 47832447049751) (lf 138546787237955) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 100066027552796) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 1135006070466281524) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 1099005862830047336) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 954857688666898476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389140541) (lf 810734801861902366) (lf 8389140541) (lf 8389140541)) (node (lf 141302345441489) (lf 117655261069384) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506485) (lf 8781541973183208931348) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 140750776483888) (lf 13355901063)) (node (lf 11611234443) (lf 819747501359153176) (lf 11611234443) (lf 11611234443)) (node (lf 12249052440094493458444) (lf 1376332) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129722662989) (lf 1130534357884059662) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3422740499) (lf 1134993975837745182) (lf 9076870049835984470086) (lf 3422740499)) (node (lf 8929043885775664726162) (lf 10201186328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 7822284274044454305838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259798) (lf 138004547862576) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985488007) (lf 783709907710230552) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655833) (lf 85769423781916) (lf 3825655833) (lf 3825655833)) (node (lf 1810587) (lf 116560447045686) (lf 1810587) (lf 1810587)) (node (lf 3490059) (lf 140754334679156) (lf 3490059) (lf 3490059))) (node (node (lf 6509813785) (lf 100065222426678) (lf 6509813785) (lf 6509813785)) (node (lf 16980091037) (lf 86866519457822) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 123152819290188) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 828744798566744086) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11476787339) (lf 3187075) (lf 1071986461069115440) (lf 11476787339)) (node (lf 130303739125925) (lf 774702706307989528) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 6641611587432091074604) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856700463) (lf 738675561106538518) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 83417800140907063963435012) (lf 95662612439086) (lf 9076870055333542608976) (lf 83417800140907063963435012)) (node (lf 134702591025331) (lf 6420178592157042720796) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191327264458147414166) (lf 9298167915131978907694) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338862825528) (lf 1130522267014070342) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5972893719) (lf 85771571265564) (lf 5972893719) (lf 5972893719)) (node (lf 864792845495992488) (lf 10469900316) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369941) (lf 963875879145537600) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 9076861010750892507148) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 9664593992) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 116558836432926) (lf 4362543153) (lf 4362543153)) (node (lf 2007269) (lf 9298167936022699835476) (lf 2007269) (lf 2007269)) (node (lf 3391821) (lf 9076861016248450646038) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 729663413244969092) (lf 3473751) (lf 8707836070477622345764) (lf 729663413244969092)) (node (lf 10847144912192639614982) (lf 5829873772398985314328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43435608825863) (lf 1008901985317683246) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577781959) (lf 747682759690207244) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907479523460) (lf 123154966773795) (lf 9003056044246666379320) (lf 774704907479523460)) (node (lf 131403384971431) (lf 819738699897421848) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 963864884029227052) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 1130533259848810532) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7822230220957885309074) (lf 116553870278723) (lf 9076897090125446414440) (lf 7822230220957885309074)) (node (lf 30239992635415) (lf 774704902646890524) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 1008905279020564532) (lf 6510288969) (lf 6510288969)) (node (lf 141304224653533) (lf 1130537660848177232) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1286299) (lf 98967321968692) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 783713201681711134) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 12885819456) (lf 14967038111) (lf 14967038111)) (node (lf 3359023) (lf 7969669061156398088212) (lf 3359023) (lf 3359023)))) (node (node (node (lf 319495) (lf 3539297) (lf 1153055656166457382) (lf 319495)) (node (lf 128105521160359) (lf 7084261376612771282968) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333810761) (lf 105564391473216) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 738675560569667598) (lf 7449976939) (lf 7449976939))) (node (node (lf 711647915559436422) (lf 85767142006812) (lf 8560262136579375169606) (lf 711647915559436422)) (node (lf 1369155863667154990) (lf 963853888912949272) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 134704738771093) (lf 1008900882047959084) (lf 134704738771093) (lf 134704738771093)) (node (lf 112434676543674628493180980) (lf 140754334040102) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 84023517546408279781031942) (lf 1135023662652096579) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 8265006121918684200988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 864791189114060854) (lf 778323) (lf 778323)) (node (lf 3293443) (lf 1071986461069115419) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 11543904300) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 8264961087021922041886) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 15033172040) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 9002983966861419020308) (lf 3424567) (lf 3424567)))) (node (node (node (lf 145137145528324) (lf 3482023) (lf 1098992666072973360) (lf 145137145528324)) (node (lf 8633859947400709554314) (lf 92369177919512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285802504204) (lf 116559507750996) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 59930162339885) (lf 85222083657748) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12013723795) (lf 1376419) (lf 1153056757825585222) (lf 12013723795)) (node (lf 64324987412517) (lf 9298113859841822457880) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 105564793733166) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805122822326) (lf 134148203610139) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 6715326495144419672198) (lf 83572547977240) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543129) (lf 85769423798300) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 123157516910646) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 7969732107153134878732) (lf 3162383) (lf 3162383))) (node (node (lf 6510092317) (lf 105562780532800) (lf 6510092317) (lf 6510092317)) (node (lf 4362592287) (lf 963857187447865374) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 16912449612) (lf 7315726437) (lf 7315726437)) (node (lf 3522881) (lf 9076626829067826954262) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42333143932939) (lf 3416479) (lf 1099009158747635760) (lf 42333143932939)) (node (lf 846771849111306380) (lf 783709902878392344) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843418185) (lf 810742496027377708) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040935654) (lf 1062934734277804054) (lf 16040935654) (lf 16040935654))) (node (node (lf 99516071190675) (lf 98961147322420) (lf 9003056061838852423768) (lf 99516071190675)) (node (lf 101716973625493) (lf 711654508266242076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 7084369478396991160372) (lf 1777753) (lf 1777753)) (node (lf 1693417238545760312) (lf 1130533262130511942) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 466969) (lf 1134992877669023772) (lf 466969) (lf 466969)) (node (lf 864792845361676440) (lf 810740302507048990) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369885) (lf 12885524544) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 1153012773601722382) (lf 3195173) (lf 3195173))) (node (node (lf 10773132750418740527108) (lf 138548129792076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231151800) (lf 117658348077086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 9298167937122211463254) (lf 7449944167) (lf 7449944167)) (node (lf 3539277) (lf 7674593222366639472676) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 548869) (lf 3539279) (lf 7674674287159932289060) (lf 548869)) (node (lf 99517145063557) (lf 138548129792078) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 10604118046) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1135030259722092640) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720907) (lf 3383707) (lf 9076689898154307928120) (lf 86321394720907)) (node (lf 1062952877763625100) (lf 95667712540696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15034097808) (lf 819749695013699628) (lf 15034097808) (lf 15034097808)) (node (lf 131407344877742) (lf 90170355744804) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339658901) (lf 954863182198366262) (lf 9076861052532334362712) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 9297870667660967264284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 864790089736650804) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 1130537660177088582) (lf 2072827) (lf 2072827))) (node (node (lf 119309428007063) (lf 864777999537930270) (lf 119309428007063) (lf 119309428007063)) (node (lf 516139) (lf 92369580851230) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 1135012667535769664) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 9002839848374808018958) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 1153052357497307172) (lf 2483134469)) (node (lf 127005875314855) (lf 702645109585575960) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044231) (lf 954862088324022324) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584161895) (lf 972862741059141644) (lf 7584161895) (lf 7584161895))) (node (node (lf 43433863667727) (lf 711652308504789016) (lf 1153051259327840312) (lf 43433863667727)) (node (lf 1071961176664260774) (lf 819738702581776408) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509879316) (lf 1008900880974053420) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577896691) (lf 137999849750566) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 116553870311491) (lf 9076897092324469669996) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 7895990175650529263644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441764505) (lf 12080234548) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224555201) (lf 1130533263338471512) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1946329101) (lf 123156577779808) (lf 1946329101) (lf 1946329101)) (node (lf 1400987) (lf 9297942726354516951070) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 622664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 828743699055116308) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 1098979471933243440) (lf 2617434119)) (node (lf 127555698237606) (lf 7895918115857467949080) (lf 127555698237606) (lf 127555698237606)) (node (lf 1663051) (lf 123156577386568) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1130517865209397262) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 810734798842003486) (lf 8707908146763358076998) (lf 114908697059469)) (node (lf 7717953587) (lf 954846689524023320) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 810743595539005486) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 138002668585008) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985504407) (lf 138546787516483) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 85769423749148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007691) (lf 100063074910262) (lf 1007691) (lf 1007691)) (node (lf 3178761) (lf 1108015261108060268) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459926) (lf 864790094165835828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559197) (lf 864777995108745246) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 7516831820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 9076861015148939018260) (lf 3359035) (lf 3359035)))) (node (node (node (lf 145140366901252) (lf 3252619) (lf 1071975465952673840) (lf 145140366901252)) (node (lf 59926672416805) (lf 11275534360) (lf 59926672416805) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 14362673238) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930598572) (lf 1062934734143586324) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 15944596496403) (lf 864785690951942188) (lf 8781695128555888640080) (lf 15944596496403)) (node (lf 93089501971846011145191444) (lf 1008889886931681304) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441649815) (lf 11677564974) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815065) (lf 17181925424) (lf 7986815065) (lf 7986815065))) (node (node (lf 7896026205551422750854) (lf 83572548304920) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 8265105201110486532124) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956932425629850) (lf 963875879145504832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 8707691942095406694412) (lf 3277079) (lf 3277079))) (node (node (lf 303139) (lf 105562780860480) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 954849988058923038) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 123152819290190) (lf 15906709733) (lf 15906709733)) (node (lf 3293511) (lf 8560262110191096102934) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 7969930278730879074340) (lf 1138821)) (node (lf 8412490009117514285188) (lf 14228258900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1867988) (lf 94569274867756) (lf 1867988) (lf 1867988)) (node (lf 16040927463) (lf 16844718107) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 98965710725172) (lf 1153035866164822072) (lf 95117487743109)) (node (lf 61026184060967) (lf 810731500911099928) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 864785691690139692) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 1130512369127571492) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136316053) (lf 954868679756505152) (lf 1153055659521900632) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 92369446305820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106505241) (lf 105565196386356) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020088513050675347548) (lf 140750776918086) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 972878684850667668) (lf 954849992085504030) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564861) (lf 774706002426953758) (lf 1564861) (lf 1564861)) (node (lf 6510338127) (lf 9298113881832055013440) (lf 6510338127) (lf 6510338127)) (node (lf 3326247) (lf 8781623034677966864398) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1155205) (lf 3318163) (lf 140748628820006) (lf 1155205)) (node (lf 6715398561535624495238) (lf 8264843990133075312664) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 126458200121478) (lf 12080971828) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638249700) (lf 1130533258238197772) (lf 15638249700) (lf 15638249700))) (node (node (lf 87420906365067) (lf 819744752580083736) (lf 1153056756886061112) (lf 87420906365067)) (node (lf 8781505959233624260750) (lf 864774696439644184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 94565516820524) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 1130522264866586662) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836371475) (lf 622659) (lf 1153056760509939822) (lf 47830836371475)) (node (lf 101717107859607) (lf 8264952078723155656732) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905638552) (lf 117659824472116) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304157438144) (lf 1130533264412213352) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 85837127663780156267462668) (lf 819749699845537836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 810734799580200990) (lf 4362575925) (lf 4362575925)) (node (lf 123709890961617) (lf 116555749425224) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375413) (lf 7969822183543728963604) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3359083) (lf 1044943972181000240) (lf 11208351879)) (node (lf 3154468875) (lf 86871619387416) (lf 3154468875) (lf 3154468875)) (node (lf 15705137290) (lf 123156577386572) (lf 15705137290) (lf 15705137290)) (node (lf 62129722712141) (lf 1062934733740933134) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13959831692) (lf 86866653634590) (lf 9003074066341757288518) (lf 13959831692)) (node (lf 16308936883) (lf 10201169944) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 864786790799114286) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 138004279394352) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782161559) (lf 711652313672171544) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 954848888547278876) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 12214435894) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 1108016358472204398) (lf 3293449) (lf 3293449))) (node (node (lf 4362330141) (lf 1135006071808557108) (lf 4362330141) (lf 4362330141)) (node (lf 16980091061) (lf 864777997390446622) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 1135023662652096588) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 1153055654958497812) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597722763) (lf 3449251) (lf 1071984262045827120) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 774702703892070424) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523156041) (lf 138549740404848) (lf 44535523156041) (lf 44535523156041)) (node (lf 138554371768492) (lf 1098963531162615828) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 46731190542357) (lf 1135001672419401772) (lf 9076861048134287851600) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 10201464856) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068487) (lf 8265105211006091182126) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852597305) (lf 140754334187576) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759301653) (lf 774704907478728732) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973658265) (lf 9298167905236374257692) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389402717) (lf 12885491776) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 8707836057283482812428) (lf 3359007) (lf 3359007))) (node (node (lf 1351843) (lf 116557896908872) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 7896161313535881281566) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 16912449614) (lf 16443613413) (lf 16443613413)) (node (lf 3424585) (lf 9076843001849941131286) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 9002947946860493013028) (lf 1204359)) (node (lf 56628540203047) (lf 138548129792112) (lf 56628540203047) (lf 56628540203047)) (node (lf 15302557828) (lf 1135001675372658732) (lf 15302557828) (lf 15302557828)) (node (lf 16577847527) (lf 698140415009931276) (lf 16577847527) (lf 16577847527))) (node (node (lf 774698310208405636) (lf 9664299075) (lf 9002983986652628320312) (lf 774698310208405636)) (node (lf 61026049777679) (lf 9297969744653746339864) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 94563100852268) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695729) (lf 1044925283906158628) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283269) (lf 12885450816) (lf 1153051262549065832) (lf 117110136283269)) (node (lf 31339772796951) (lf 92369446633500) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287332377) (lf 98963563282484) (lf 53332287332377) (lf 53332287332377)) (node (lf 114852565098911132447113276) (lf 1130531063778312272) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 237595) (lf 10604380190) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 9297933719155262193694) (lf 2056381) (lf 2056381)) (node (lf 6375989279) (lf 9298167925027583557696) (lf 6375989279) (lf 6375989279)) (node (lf 3457325) (lf 1153056754067488782) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3473761) (lf 9076861025044543668262) (lf 1105927)) (node (lf 8486322024707295297670) (lf 6346391613663047041048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 105564391178304) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638249640) (lf 140754333827084) (lf 15638249640) (lf 15638249640))) (node (node (lf 96217938927759) (lf 10201096216) (lf 8781587036667273412678) (lf 96217938927759)) (node (lf 62126769446957) (lf 864774698855563288) (lf 62126769446957) (lf 62126769446957)) (node (lf 134705007239381) (lf 954857686519414828) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566517) (lf 1071947981182058534) (lf 8389566517) (lf 8389566517))) (node (node (lf 84022336846697872777953286) (lf 639043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418967) (lf 864776895194464284) (lf 135801968418967) (lf 135801968418967)) (node (lf 761939) (lf 12080513076) (lf 761939) (lf 761939)) (node (lf 3187075) (lf 1130538761970434152) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873428) (lf 1008900884195442732) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 9297969747952281223198) (lf 4094074925) (lf 4094074925)) (node (lf 9445746397716005191888) (lf 1135024762163740744) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522869) (lf 8707800032884510294036) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13356032135) (lf 3408241) (lf 1044949469739221040) (lf 13356032135)) (node (lf 15772000427) (lf 864783497632940056) (lf 15772000427) (lf 15772000427)) (node (lf 12249124497688531386380) (lf 11275206734) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 68727060930637) (lf 698140415546802196) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 1134993975838007326) (lf 1153052359779008582) (lf 10134659219)) (node (lf 1482805) (lf 7896161310237346398232) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 8265006131814288850990) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 135805928259766) (lf 130852286480432) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171532423) (lf 810731505474502680) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542169) (lf 1134992876326453276) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 8265105215404137693238) (lf 1827027) (lf 1827027)) (node (lf 3522827) (lf 140754334695542) (lf 3522827) (lf 3522827))) (node (node (lf 6510092319) (lf 100065222443062) (lf 6510092319) (lf 6510092319)) (node (lf 1564735) (lf 86868935376926) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1135030259721961548) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 1062931982679670806) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624270987) (lf 3219847) (lf 1099008059235991600) (lf 13624270987)) (node (lf 130303739125901) (lf 9297933715856727310360) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 7084333445201925619756) (lf 62127843434569) (lf 62127843434569)) (node (lf 61030076637231) (lf 1130493676490096662) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 83418980732527781374738436) (lf 1008901980485607470) (lf 1153052360450097232) (lf 83418980732527781374738436)) (node (lf 134702322573461) (lf 7084261378811794538524) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 123156980039726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862694456) (lf 1044943975603830854) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 204821) (lf 85771571281948) (lf 204821) (lf 204821)) (node (lf 864792845495992472) (lf 138548935098396) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820701) (lf 1008911876090331200) (lf 6241820701) (lf 6241820701)) (node (lf 3244321) (lf 1153051256375050252) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 1179720) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 8265105202209998159902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 123159530176596) (lf 16443547813) (lf 16443547813)) (node (lf 3440973) (lf 9076870023447705403414) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 9002983975657512042532) (lf 1089541)) (node (lf 100617059377319) (lf 756690509505986584) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687948871) (lf 95668786823214) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 85221546786828) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 123154966773827) (lf 9076843020541638803512) (lf 1171471)) (node (lf 131403384971407) (lf 819738700165857304) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262711230546) (lf 94565516771372) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13577312605488510795824) (lf 1071946881670430756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7822230218758660702340) (lf 7516782659) (lf 1153055660595642472) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 774704902915325980) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287234073) (lf 98963563315252) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445872513900345131228) (lf 1130538760359821392) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302683) (lf 105564391735360) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 783713201815928862) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 138551351017536) (lf 1843297) (lf 1843297)) (node (lf 3408175) (lf 8707538824106122330132) (lf 3408175) (lf 3408175)))) (node (node (node (lf 581639) (lf 3162467) (lf 972878680487821360) (lf 581639)) (node (lf 128105521160357) (lf 711652308840333336) (lf 128105521160357) (lf 128105521160357)) (node (lf 5973352521) (lf 12886278208) (lf 5973352521) (lf 5973352521)) (node (lf 7315742795) (lf 1130493675953225742) (lf 7315742795) (lf 7315742795))) (node (node (lf 783705509597364358) (lf 954848888547205148) (lf 8707836089169320017990) (lf 783705509597364358)) (node (lf 1369155863667154988) (lf 1008889885857742872) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16443482325) (lf 9298167914032467279916) (lf 16443482325) (lf 16443482325)) (node (lf 139104664330421) (lf 101165472088112) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421443301523) (lf 14227767363) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 864776897878818844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 864791189248278582) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 1130534364192292972) (lf 3449251) (lf 3449251))) (node (node (lf 2080563215) (lf 864786795630952494) (lf 2080563215) (lf 2080563215)) (node (lf 8389107757) (lf 819742001116659742) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564909264) (lf 138546787516488) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506487) (lf 8781695095570539806740) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188989885655072772) (lf 3506545) (lf 1107999865461932080) (lf 1188989885655072772)) (node (lf 1417261) (lf 963862689435271192) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 1135023665605214292) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792233005) (lf 137998641790996) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 783720896249823267) (lf 8560262142076933308496) (lf 14161207443)) (node (lf 31339638464533) (lf 116558433779736) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 954858784151896110) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 134150821412912) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7895918115861830975622) (lf 83572548010008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511056563710617616408) (lf 10469621788) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1728715) (lf 12214730806) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 891789696731316236) (lf 3244303) (lf 3244303))) (node (node (lf 6510092313) (lf 105562780565568) (lf 6510092313) (lf 6510092313)) (node (lf 4228309039) (lf 1008893184392658974) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 116555749425230) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 9076689879462610255894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217674763) (lf 3441021) (lf 1108016358136594480) (lf 42334217674763)) (node (lf 1062952877763674276) (lf 783709903146827800) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192781) (lf 8264952087519248678956) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407344877742) (lf 1107967979960582166) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235091) (lf 1008905279020490804) (lf 9076843038133824847960) (lf 117108257235091)) (node (lf 134702591025317) (lf 7822131141761518780444) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 819754093060210740) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 1071965573368102982) (lf 2056315) (lf 2056315))) (node (node (lf 729113) (lf 10470162460) (lf 729113) (lf 729113)) (node (lf 499763) (lf 864783498035593246) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 954868679756595264) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 828740400520232974) (lf 3227941) (lf 3227941))) (node (node (lf 10773348923200854310916) (lf 1179724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 1008893185466564638) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 123159664394326) (lf 7986815079) (lf 7986815079)) (node (lf 3359055) (lf 891802890870849572) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p31805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57294fc00d02bd4a760f4821b247a018a023c603008e087294dc13b0f16214c3b3431180a210b2186c31107220c3294cc57f0b3216e28dbc057236d4a5e0a4859d09ed4a56084858709894a4e2f5862e82cb0ed41d783b1190505860b2801702c11b260f7802d04151b1606b81188cdf1b242e686c48cd719bc2e5866aa52309c4947c8810f2f21743cb528d8d6e1ae46c7528b8e5616fa944c88522ce1e6e3ef879aa50f093414d52858bf2084a941c4b30acd21ee14d887b10fa1e7a940c6450cfd49fe35386c283930e541c7859b039149f62c0872a846f0fb41f78236a4f70fac19e527981ae057a93bc5c90b9619fa93ac7d1109907fe0f3802704d607fa939c6a7232949c606b811ea4df01bc04b505980de007236ec7070e591b6636c85d30db9415e82c905b0d12415a8bac19f22ea159a932c10324c949b60f8926b8c3e08da934c3e7238117061cd827e8b7f17042a685be8f9f0e343ef87ce8f7b21bc3de52678d9e2aaa20bc5f5082e161c2619132a4cb161c89952638dae1b5419d84f4a4c30ccc27a41b9833a06e292fc06f012941760d1819d012902f603780bca093417482b5041a092410292ec1f304aa007292dd23100c948d601f9234a4b3183c33e52578636087292ac3e707f5006600c85d8a4a71834210c40708414946209800f089d493e92786ef0dda4262927d0ab0de64432926c6190cf9492e203804b084521964298864a4930b2c1d552478dca1b8c84852458066046a921c1f10c361762920c1e902e20c7c02e923f843a48f63418746a477037c26e849aa47310d491749cda472273c35a89cca4731adc35c8a0ca46f01843bec77d10ee1d223d5c8670f551e9e43a87a6a45f489c9178060901348744045235880e1084919c06124631f84917c8750e8d48b612982a4a457127c914c87f101f21bc40751458e02451282ed05d0dc2417a913c40703d21e143f0821d0d9e108a912c60f0c61488e1ed83f690db21fc37b873f8e7e21b2910c3b50e21487e2b7870ea43b21d43f0521b83ce07fa57ccb3715f2074c51347118e021c427ccc17702e205f47cc5219929e073c4ad470f8e021c3a72bc17702e2395a90bc70107761c4290ac60f0c5d1aa638486a90acd484e16f85e100520802908c6bf0e41483e0e383ef01850276224856d08a9026604c800f0139453e1f6914ea41b0efc32f871488bb20e441d87da838f067c0e3445788ae14e422e44058ad6144c2d341238af2195c8a2411d823a00440914403880a0e3c201520b80661042904c499002e13dc27a92078c3a10b239dc00b0e761ce2838c05509e218742185041a0c641043759070a093412481f86e920d1412637986e7209148162f5840e8c6717b411d8632a40707c4197823d046948062f081fe897f12f429744b1896212fc2b342d385a60eaa8ffc613085d47f6019811ea3f700cc261811ea3f3006c0af51f781ae058a3e1c8530f8547d60f78035003947ce129827c9cab21dc3b0485190ea2142728ce551ca2159a8f8c5f9006a104a8f7c8770ef947b635386daa3d7139c21551e98c2610b28f3c4e7085d479606c83aaa3c700c4182811e80f3068c03c51e18c32477e31082a6a3bb081400e51db8036059a8ecc4670e821dd28ebc6450cf9475623391d3a37221e28e8c6210859473e0f88236a39b03740ae51cb81ae05723b6c5830ed947261e881b68fff1ffc4438830a38f044c081801ca38b03fc086801ca387081413e51c184a60aaa0dbc587036d46fe3108430a37b07c43108236a3770f1c200475b90ce1d6a8d6c19d235946e644387fe8ec7214c3b147b78d4e1b023a2c7450f6d1c8e3838722a36f188411a48179062200e44388168e831d04401479390fa1e4a8dad141106546ce40b888710f1207e41d881ea3631cfc40d51af903e20ec3df51a9833a46a28d6c3c7037146ae1e291868ed71ecc437876aa35316241ea81b8a34f1adc1dd8712a34b191433351a38f6621bc43f51a184a60a9a8cfc6110c5d46762f486c30ba618ba6d7c5c90dad18e628d8dae8c6f18dc2e48638a337174c2eb867ca33317242e5867ca32f1d0c44151958c2e1b5a42dc74110b545961de9164a327090c6265191878a0fea8bfc3b922fd463e1e2918d86e20fea8c5c36d227146260f981f50755461e1298282a30b053c0c6518386b2346a8c0c393054d454e3809152a2ff1c042be86b70e2545f61ec91568ed321f43b4517ba2ba0fda8bcc203079609f28bbc0bb039145d606f81c6a2e71f543d8c87d0f6145c616182eaa2df140c24784a2a2db123c26a516ba2861a8a8b4c2b70cb2457a8b3c65904e145962be86590e29458e165916184a60f2c1d5515f8e020d6435b83f70e2245768a087d4a2b70f340839132a2b306e40da83cd023d455e1618322a2ab0da40c851538afa1c4a8a8c10f0325453e0cf8147038d20fe2f4862e8d0b17d420a468390ea1e12061c6830ba21a12060c0c1002a030a3eec7450fb91e963a287a48e6f1cdc41f85c6a29b052c0c847a190ba1e823cec8870f39452e06b801ca293067c0e45147892613128a2c69f0e2a450e42b914190fa21ea3b7c8870edd44fe1c8833ea27b14e4234513b86d644e61e183faa26f171c4238875107d44d61c382708edb0f440dc47438e861db20dbc19d021206da899c19d036d1a8615a86750d41) (ReplayFast.packedGroup 6 0x28436fc23d0c6d138680c83310db1028680484e10142403c96490068143401c01b80a100a601347fe8f790da205f43068e9281431b4480380371fa61b7c0508ffc8dbf05cc91f40a1a00e3f4c0b986d1006e003400b804f1ef206fc02f874b0142219c3bb84bb023606940f083f520010b8e30284630841028620380370e921d443a388770fa221d439c87e90eca4aa480c8fa101a6013c7bc8615006e22c4171800b254e1a9c11282210db629f426380a102711386804803709c2014c026814d02963ff48038f79253a403c97190190c1a07a40b480010ea21d3c3e8882f0fd21e3492986df04354a7630681690da23a4e94e828d20011386803900909c23a4a91fc063247a4bca749cfd3006e3a4c7fe861524053a4e306923e89c3064401b90071fa605a436880630e9e20bc3c692f31ffa013c7bc84070ea21f443f492a920323a4c97880cd09c206fc0e28988a5e70c6431d52f1844a1b62977c6a70dad4bb60f891b6a5c7012c97142e39f42401c80b830d05c62a32975c61123d91f9636c90188ebf02ac3af87e4a5d3161c0da52e784360af43d3c7a70f094b9631a85cd0da90be643a876485e70be417983aaa5c74b0495b806783d2019a970c0d302754b7e30991e6a5bb175400e52db86560eaa96cc289017d4ade95b87e6a5af00bc209522f89d6159a304d011245e1822969c14f03214b469188000a58f00fc960522f8bb648bc959c6130c5d48be2e19009007e48bc95952c3a3ae4052959c5db0c5d48be30a86111ffa406495986d1245d210643b88410b8d495e0f88234a40717ac31a46a582ee3e82304d01123d21822033c60b24ad019632286688003019400080668cff131c2658fd30c7f060c8fb4609a02218fc304467780f6033a31fd009007e4b0c80392d11ffa07a430692d30c76086c189863f0da24acc308867f240518fe30681e9007e4b4c10d8289080e018491a87490ea21d1c43b87d110ea21043f492272032184496385d70d4a171c33b863ea5a700fc203878f0f0a1f4443a87e90e8e108c03280610a221b4480752d18bce185411e8630a58700fc20392c9201e1b4403087490ea21d3c3a388770fa220bc43a88410fd21e349618ffd03d21834929863b0436489c18990190c224b1c35285c70cee19fc80a44fb89f61992966c5e70c5d4b0e2f392d28c1340448f48608a407405414790009d23096c1d547c583620482304d01320224024203803f25861b4403087510e9e1f4441787e90f1a1824189863b1ffa1f148038331065e40649548fd28f8b404401f86d100c21d3c417878d0c120c4c31d8ffd0c2a1f1430290150186087c8cc86308f8b00fc80886d100c21d443e887e9080e3a447e992a902e61d3c417878d0c120c4c31d8ffd0f8a108c26390192022185418990012406405c95ec6a70da9480e90183f506bd480e1718fa1232b12ec2f5803308293a4601f86d100c21d3c417878d0c120c4c31d8ffd25a2406437292d68c7f1a0480a463b83d2183410e4609807e1b4403087510fa21fa420386091fa64aa480c91951ffa183495e46098e8e21d43049007030e18fc31d8ffd0c831854901463f8e9e20bc3c687510fa21fa43a488770e7221042038e910c224b442748ffd0db6058c0f4860d24a61a9400d80d10b8e108c10d9001001618f431f86410b260a241468f7908d202fc40080cf10fa01ec3a9c75300d9182696690190c12489c3728ffd25af405c96ac5e925a7185431751958c2a4654969860523364052969c407257b4af421152d186764b3627486d88da3007c01192cc8c77406430681e9080e1d243a8874f10ee1f4441788410fd21e34211821d04361b4414485c70c7618f480a92cf8c1e1a1a966cfa109764b162f58414a47f07a40b98319247e0192961d009007e404c80792c9200e4b0c7fe81f10c2a08f490182351fa60cc40ba901900ca48c496052c3a01e402401f84070c1a4acc96292c9200e0ccc308803f02fe4b0c03252cb851a086a964c03f080e060437586f100ca406480b87510e9e18442f486a70fa220bc3f4878d258e3ff48ca833b1fa6132c2118605202a18c410f80c2a32b101c36d9195098e40543028422a58f101c0f4860d043a108c18984c70db54b167e984cb02ea496e92d8422a58718340f484070e921d443a788770fa220bc42087e90f1a108c10d84c705124b0a959d009201e00fc80c92c10fc221d43a392b28cff18340f48407232a1b642eb84c70cfe108c14487e7256e086a961c6db0bae1a9434085c70c7a405236fc28908c61b7c80a52c1880e18242648422808f101c0f48fd30f0a1f8402392ab08460c4c95fd019257b131c36c52bb801a17d425c8414a57312ec08d52b7905e1e3295ac1e90c1a10e42038f7902fe01943a8874f0fa220bc3f4878d0842108c10d846309920a2480a90190dbf185c36f84e38bae1a1a003c4e309ba159a002d21d108d000e0298ffd00aa4024306804d1ef2000c0008005000e0a34951821b037a1e3c3e887e90846131c264816106664062959c17f00c94ac6147821a89f7175c36044f989f2155c27d52af80ae4742956c49309ed4aae18f92a4957b05d42658abca55318242678422868b20bc3a7434386860e641a252a78bd218d2909c1e724254a960f48046a54707a4146821b01521e263c4875f90ce1d7a950c011001a)) (q (ReplayFast.packedGroup 6 0x14316423183e20cc430f82308bff20cc278c87d1019138e20385fe8983138c36a442f89824a0a10ec1e904390af61e783aa808f014c0f8833b24d5000e8008047057a10bc3a886db1fa6000c263867f201213c43f046db8006131c33f9009188a3ff436d844302ea0004001860303d21d3c417878d254a086c9558313051e406480a86ed24e6405a3a8c42f008e0af400186250486000c3f084c70cfe40243a8862100061bb497790168ea32134001467f8006110c2038601007e108c0bf8766857b000c02384430cfe10bc3b286db0fd23f4c02a86a51ffa0af43c288750e8e1d447d0863f06661f82352c1f10d491fa636d8003088605d46228ffd057a3a4c3c242bd8006180c3f482bd0861311600181f1236e213619887e18dce40623b2c67f00061894121876180ae46fa3a8c02302f6018a33fc003008e110c31290090c0200fc21787611ffa090c0f48c45099613247e99019066619fc7d0802302f6018c3a8874f0fa220bc426878d04360a3c80a8617202519fe0018443188a132480c84cb1fa60ccc3b08ffd007e19fc02692b48ec300fc001860108861d847d0802302f6018c3b3875125821f4480c884d25911d8600184430ec22af47e98053065e47da3b0c03f00061804203844302d2060c3b38fd30bff132c211442f8006011c3799006857b188430c8ffd202a04ee0f492b0808f011c8078761057a10bc26384e509ce40647e981710db61f847d0802301a6000c2ff924100ba3ff43a381f1236e21d4189876502751f8600184bb006610542fa87e0885f0af48078cff1f4205dc80782bd19fe3e840118761008e1b6c2178fd310370154215442f80ba1d3c417878d0fd210bc2fd861d0c4240649208ffc8fd3000c02b80511ffa13847bc42bd8006011c8079007057a011c807900700061fa4217861d257d1fa600192bb0dde405a36dc03d0db607c47fe47e58a96206c43788268fc31b8480b46db807a00ec7fe8fd30d4b0cbc8db44e18c0648fa267c0730acd0af627292be846b01442184047a01e402401f8003087618042038761008e08d47fe82bd200e133c26384230fce1f843b3882f10ea1e343a3863b06260de40b88fd309d24064370901706023e840118060899f08d47fe9009099e1a9480480470fd1133e001843b000200fc001843b0c021d3c3a3882f10ea1e34913863b20320c4c36c42bda012011c3b08003087605f452c4235a012011c01f800308761804203876103e2133c80384e1098e108c3f3882f0f5a1b6c7e98053065e08d41bd822f0c360fc414490150d220af236dc00320121804203843b007e1384263842302e21d9a270c4cf200e402427086db1fa513860b884cf200e402401f80030876101c3b392a909c1133e804803f000610ec3008407253a131c211817d0ecd011e01f80030876180420381690ece108c26392b30ea21d3c3a387d1105e21d4426878d099e3ff431d83130fca401c0c380468fcb019c3f244cf800618042038423098e4b0c80381871fa6133c80c92c98c3e0cc4809d01323da18b42ef9016a587000c30084070846131c94e52bf8dd24062959c169000610ec000501380061a5c34892c320254a7600186ef0dd2405c80c86a70c3e1b5254ec6470acd1d86001862504861d847e98053153a49d631091e6953b000c31282490ec23f4c12190090db700fc001843b0c02101c19780530db62a7426384230fc221d43a381771f42018400f84bb08212a760c3816301ae1a9236dc03f000610ec3008407065e061c0298767153a108c26386cf02c64064008861f0db61734209476182e21d82917c75124ea18b23b0c0030c4a0924121876106264a7401d8003080e180421d876725524afc2114cff83121fa625d85308ecf000c21d92d08ec300ec9598fa10046034c3b0900900ae188421784c702761d9c429874d00b91d869598fa101a6008c01d8003080e180421d922f00c60dbc1b883690e921d443a38d3b19fe21dc3e888750ec21fa43b292a9084604dc80c84c7039e187c8f680f70d72405a959c189245e4a769579008a45f00ec001840708762a74198901925a24aa2808d23d00b913be277922e800740442f58002a537015496f525382e20172001d0112566000a3e3c6130da3015c2164003a012000c36887c68ebb21d43ae46d1a002404401f86d1232a3e8492985fb0c2a183c7fe901503d20a3c10d878510ea1d1c92dc17700b922c601f816d01a622c2929d293202129f600d80c491630c7c267929b0c751f1e21c900e8e7307a49734609910e1f1c1c64003a022000c050c6132525000e808860901421ce47fe90090c1a22c453e9001009a3de401b923f0f0a21d43a380610da2000c807523f83d24b2a53ecfd302e21ce47e990091ffa1834203803714fa403c265925a9d2721d43a3800094fb1b4401b80630ea21d3c3e8882f0fd21e3401b8fd32012101c39c8ffd0c1a108c02c88b10c7604d44ae80b3147d22c60b49009014200dc4588187029a052c0c1900f1f42008c02f87510fa21fa496087e49163402439c8ffd014200dc7e988b120121834203900f0996108c3f088750e8e05a400048b182d21b440318fd30c1a101c3a8874f0fa220bc3f4878d2552108c80c84c70c2222c431d83130db6173431a48b19fa6101c3a887d10fd24aa480c860d0846131c1b486d88e73) (ReplayFast.packedGroup 6 0xa2431092a6a5f700b492090790072448c02091150bfa1a4414880610e960d143d5884b057618b412f85df1ef20c1489352f9852e2022979d1d1206d490601291f1204547de2fc91f68987448c02091150bfa4904261846308be3e4c06390eea48300bc92052c7808244543199122a54f202481b5241a246010488a85fd24823e4c23184c3898648d2920c4c3007e010488a92411f8e05dc031874923de497c937825f07a2210c89990230b0e17e420a52418d0a010488a91270c82213e37691068c8312ec90546338d2241e2261c025204617e496b40ab89864902002c5fd0d1e117c0024041808241e48918f4b1e8e02ac868803f109e4b2c21c8f75220e00848ca8fc7254e1d243a391ef0d0604ec81b8615009e18cc8118265004e07f42f282df0c814a9e8ca8fc71eea008492d484fa24602ac8688605007e41e42f5884f206e0a3c10d878d068a4b5c94ec06100423dd2427c0ab21a200fc0208f4b1e8e013c4278633806a18ca427c5eb25ae3dd483c9023004a01843a491ef0502099401381fd181e179411e9127214a0b7c7e387c780661a12320d0a5224e08f4953463384764a7209dc607027502ae96c8041a0f2448c7c982910c66429405586830eba213c81b86411fea010423187c6815718cc85292f320f200e4891874700ba4b2c7ba806b25ee3f1c963816d21a23fd430284630c8202ac81b52f78bd64bd60198412a5e7007c012802320463f1c978c23f0bda4b9e17e82108c6718cc00f8025204617b420947c78f8e4342319d079224600e497387490e8e47bc341884f206e1854319902325d320fc9719126909f181c42752e385c24b8a973c05d030205e488391951f8d4b8e2f28200a5bf0b2c1a052d98c260c423b1c76301f14b460bf9106a59700bc8be420f803e00941079022a593184c31a52c782da05ec7fa929b220d4b0e0b9816d214a0bf47e352c18d3610cc31652bf89ce3ff2002c00508414af61fa82be804f009c132921aa56f203c41152b58bee0842959c54d09ed4ac62e4842ca557043c8a352a98286038a920d241220d4a968f788490c5925be2ab85b88e73069c4b7404380860a343018738a5471a6c877529d8c2a17b494cd257046608443c7820ea50b17e41085283878a0fec939c39b050549ae2fc820e8f031bbc85247638ec61e02931c6f3220d491e34d9078a4831bb4893523f8e921d1c8f786830402486c10d821d076e0b6c12683df0eaa48e63dd8322a44f1834025868325b2086a8b2c6010866108490e884722c9221e151861b239d138e151888682df034c0b7813680930124271521186ce0fea906c2770c9201c23afc3e507f90b8e02282e305221d7a900c2cb060d47de2618414815b1744332407180e20972020c041015947ae1f48400815b06fc0564785835606b43c251e78b020b528dec393037146de1958162825f04bc39d51a78256108a8b2d1650c5945f62f5841281570a340555177878e44ca8b3c3e9038545962ed8412a2c70b3407151598c224af28a9c59b03891a162618684a0433a3474785669883311c620847f1891406630084209013180c10d44839012120a80bd2b70c7540562f88412a0271a6c34c9020a01f021c00e5009a3324852803d19b0db52af62cd9148956b46643174a498c1e475a517c583079a06e23c4c583036902ae05587890435221e30d823290fb2ad452481cf145d21de305923890eb187c931486f80864a8a091c7010245219e0ce91588cff067c33f44c18c2e130242ec4391579214e1df916689c300e4270484f807a48fa422c6e1248d210e0f3920090771c0490648398e0e484204ec47101391c5e380871683fb079c0fe420183ce08020d7c197035d20be1a5917c838306640e0421983d20862211c4070845086e0f4821a905b0fbc8bb48298e0245923efc701234d1c4e3808712884b101c21247158e021c52036c7df00d91f063ef87c08e6b20ec39a4827907620e2409c83b1025201641d88048ff720ec3fd473d905e1cf23f3c82f0fcd1fe642e87f88fe321743f847ef90de1fba3d9c86f0f651f2643e87c88eab21f43aa475390fa1d4a3fac87d0fe9190e44386428f97221c3e547b9910e1ee23bcc8530ef11dde43387768eb321dc3ac400b90ea002a321c84f0c85171e42285c6904b210c2e3454b905a152a411c8270a951f36414854a8f97208c2a547c9904a152a1c6c7cd07191d5e3e5838c8eab1f241c6406d8eae01b239ac75500d9002e39a800a8e7b1cf40055001833a4ba27fec61908510b8e02282e29fa7149494c463b809618ea7d0c439258d08de0f882369ef307bc94241ff8bc607fa749c3e7232133fe02a91ea8edb01548f346338c2a18ca390c19d0ed9038e0d080e284bb07cc12e423383e208ca0d9c19d036506d60ce81b4837706740dd421383de084a108c1ef042108360f7820c841f07bc107422f83e208ba38fc7070e410b56383871e83eb07d416a420b83de082a0e2c19f0389072e0cf81ca8387067c0e147258e0e1c92622c3c122a519060298640909b015c8de482b86f20f0c1bd480d892613ca143c13f00390a061408393050d1e162a5838d0f0a20aa3f4c61908591f8632286648fa317c496b478f87d6458a3c2c83b0f991d9e12f80848ecb06fc51a47518fa21e3a3a7c54f09e51b6e30b86d48cff07c411b81c2800b))) (q (q (ReplayFast.packedGroup 6 0x1a0242ec0410c320c4400447cd85361e843ab44e38f9a47c481185e110ba138c877485d90ba491c62444e390ba47c48118025008200242719037007a268403080c70e9241e47ba91ef004d21760048041109e434421d87cd8f9a4452427c0510fd11f36020860f24051f160be90a48f2305dc7e347818e821f32271c04f09c508ce01582330242462480746ab8bae1b1a342c3c707f519fe304879104e1002600480330cfe44543429127109e1904004467fa5ee0022181c2df03f900267e38303222a002483c45dba35e1352004c009206e008c7c98039008213843c6834500ba01840b6817b08763fd488392bf21a10c0e8048040827b1794172805d0efa0802051c03125e10026004911501461b7c85240a382fa002488a80a320463e4c020861b02790a862ce91488147002488a80a30081083e35581f4827b009401c805d0e9247bc97440a38bda08ec9124009a0f20024051813d041d08ce01587c4841f083c020861b0bb605a4000874923de3d2c7a382332046178410091231eea4b5c2fa91270dde0b9437690a51f8e062488342338bf200d494c420f8082186c7a58f47003e009481185f9041e08cc108413d801a04f40129023053b17e4209413d80ae434430085db014605a40008747243a014c7fa8049027a441a119c2330f1e495a051c0090082186c7a58f4706063f1c33f90230146014c3b2823324ae4294150829d066a05e41d5907912a203241fa802d04f2295c1e1820a8147176c7c9803906063f1c01180610e9200240208ff502da034c45488ab0e76297405180a5146a294415081c28cff176c7c9803920f20c0c7e3802300c21d248f780090082186c2f092130402210c85282d70eca3fd40b68a63056629441bc822b0cfd1d96029832f24ad0c0e2ed80091f26010430d80391e963d1c3b2805301ae08cc92b82a1053a0cbc19a83ab214a0c0c81180250bc201843a491ef25c6080489382d723f50c0e018830304160f4436247658bb600247c980391fea1d943c0885d003e0094942902290bb3e4c01c90790012176c7fa87650f0201843a4874b23de1ddc42e90230066210c33f8171037e005c5318119056e06940f0485d8bb63e4c01c80091fea1d943c0803125091e0689385df05ae21743a491ef24a208043c05251a24e00943c0d02305fa1e0242ec0610002009496190228bb7010430d85da8ecb3fd40048f930072494481180250bc21d9416b8301040242943c18173068a01723b2c0330eca3fd408f867f097a015c88390d109f22172928c0310bee0c141084765802e19fe7fa80090082186c7c9867f02e21d92920cad308e22b9a25ac81909a10026020861b001212d291ac02f082100260049107248204f621d86011f2648d423090ef225603de2da8484801310ec3008f93007241e409e8747243a01247fa80530846131c3ae874923de101c020861b0de6429411c832f2046473c31f81e7004a210c89182891f8e097c7ba817b0a0600bc07b80d1001202a40de816681ef395439d80f700d2069404d413d80c200040128181027a408a891c5e1004d1d8e2fc92508da30f948c544318862139c93146818c0210ec01285e109bd18ce12e83aa8bb710ec25ac6d121a10bfe02086f3220e1a0425e81398bae172c3634041a246010488a81391eea12d417f902320f217842fe8691254a009a26dc0210072018217fd1230082445431982ff220e136c1a2884b24a50bfe26d87470d06448c17f9037007a04ec83c42ffa58e136c1a2884b096a448c02091150bfa18b42ed85df0de600d489390a505fe08e410846a584721a9226dc4db1fea12d43b18037007a00fc81b800121a249d49684763896a04e494e44db896a04e47ba802100761d8c1a2884b0e8e1a0c26d9023007612d48918041222a17f49539107258e18b42ed85df0de6449c852803505fe084411c9079027640da953c3451096136c8118041222a448c3199253896a448c02091150bfa18b42ed85df224e12e4928c03508291d8e0b8806289bf48bc03044db808244542f0803b096a04e47ba802100c21d248f7802720f112d6020911509b63fd48f890230bc212d226dc041222a10ec868844319fe441a25ac1391eea008401d92530082445422191070876434409c8f7500423d2c7a387490e8e47bc341820109be1d8c25a84db085a17242e89250896b12d4207920b0bea3f1c172912689bf010488a912300ae014426f47638082445421d842b21a1137e81b92f91f25136e26f84db0acd04e60209115027210ec22190d1220e00bc96b91f10822176c2e485f52046127425d876d224e00947e38ff505ca05b406984c38ec6080209cd123008244542fe81392046178426190790d2218b442591f7868a0002261c4c321a205fc0b8910719fe3fd209cd24102723e4c01c80612246010488a85fd068a212c83c86910c5a176c96b413989864344028813920f247dc01e92f2a3ef448c7e3817700021d1c341813b25e504f611c90a4827300b40f79241098643448918041222a17f497d8f9300de014400e80d71fea00ec0308345109604e406390ef0d1e18b42ef91f7224d04e601684c321a207bc97d8f9300a201bc00e80d71fea00ec92080610e8e0be434180d10082445405e80bf254e06f414484c70272202409e8173206e0c4c852823925d94a9e02880bf0862) (ReplayFast.packedGroup 6 0x37b46e08e0308521b3c51c4ac1901e127a53ec41b21a929761f384009473106c7848a390b52294628690c2947316ec256c4ad0acd201e4038dda92a3160c8bb4807900e3832456c12b0645201e6f68cc31a6e0efc32f8579089211b440386b70e2e22043fc835f86be1162454c2c30c11201e1df865f0af211b42c183c7037201ec22c87f911021adc38b44478b32111a3e2c3b70ae6020c3e1c0f3035d1e9605b8abc8e3714ac2bf85ba889b0dc420144478a4a16ea1f9c0b705550c763d2880680871bd439f887e80130f941f98abd001216d42008403078e0d9c1b284cc80130f941f98abd086211b422687270b6616b43e183fb072a0e5c1e283c71bb619ac223800900861c6c18e8cc28e370d6c69b431da126197c60281cd16e5010e38d8aec801311b41f2831d07e62af422687270b6616b43e183fb072a0e5c1e283c71bb6111c33583f11c1a330c32f909321f241947c686e900860024819833b0321111e3e28447115236fc576850d25a63802454ccc30af2197c41d88871151111e22384490ace36a428685191bc6124c6ef48a988b201ec064471b8af22a545698a7514621f7c224865f0e35221e3fd88828f8b148c3e247c387e611341fc836506ce16cc1f28abd0f8618e4266485d90fe1cfc37e47c5968e07345eb47c387e611341fc836506ce16cc39383e5157a11b426681b900f630546288c6f0f2315e432f883b0f0b22043fc8456899b2e1c53181cd162d11361f28abd0802100c1e283c707920d9c1b2844d0b7615fc2668785170d1d9e7c581bf1fcd11363358abd0b3211343c28be10ece30123c2c66b0f0a1d9c6ed478596e607345764767a212197c60a4735889e159a38dc0830d4b22043fc84588c7302440dc43f387ca0fcc1e283fb06ca31c22efc27d0b47095c332454b898a138e0199014899b1334560851915b513362918638889b1134560850d15c1113628885231b6910862f786c30bae19921f9c31d018e376c21085b508620fcc1b291f1049110c61f2836122710fce21087270cd607841f983670322053c58b8c49182a31bc63180830cbe14347b7442183c20f94200840307860f141e4836706ca19ac1f9cb1714c631246158c1518de1adc07685230106197c7b78f731eb20e3625e866e841700c4105431d87ca093c20183fb0b6a1c9c1e183c5078e0c7406392d91bb64674335838d1986020c5a38b731662197c35b91050872433a1c6c38d1c1a197c64f8c810d6e3dc421c8f6a871b3d9c7b786f11ee50d7e0418b74863b4b2c0644305843e0a9217fc65f057b15e441d82b991021fe4229424f86ca18da0f0c583235906a66578dc701062d720b7c583037104de1f2836707fd04c601e84390c1a018c9188422809300e402e404180824024024412f8bda485207ac04d22950346306821a81571b1c36082cb057901d63e5880b094d012602091151152408c0248037007600f401f8ff5206e4344352861b08624292036c0d903e90126024885d21a101264549023222a012400f80231f8e17e420a84bb0155012688a843b0c02101c454902309c6002402080610e921d1c3a58683243a0be43d584230f2203d40928049220e01b44049037009e0a8c11c80f920f2429418986ef224e17dc03a818b00620c141fa821304be0ae203ac009025e06f40b781371f8e034403a412f915a031451c8069025d03e6027888680eb12f48f1406d851222a48119115087601843a3921d0c0203d402491070d06108c3c8874d0f861d2c3bb82f909c60024020806d206e013c4438239062641e485286ef07ea449c1af85f705ae44ac07c81bd018a0304007806f00ea033c10982830b6a1c6c1e2873281f305bc09b81e11f8e03440d28031097a0482036d1150c0210ec0308747243a108c07a84cd0d061e442108593068a212c3a58777080e002404f80410ce23d147a481e90c760f7c18e81350262002c226824f20f201b43c287c480db11340368735100e152c1c684690b460fcc0f240f580124454300843b1152408c0308747243a108c2638ff50d060bfc81b863b0626202414488ab037a01343a48e550e961ddc1a2884b0f221d9c852863f1f8e41e44a88f7501ea01bc8fa40f59eea1a0c404828b1fea180421d921d0846131c31d831300120134852863f1f8e0f7c0f48421080e027c7a2801b01a2489c005844d00da1cd406388150f7e43bc19192c10586177c07a80f90352140c247849e92a3069c3e248ab809a29f40b347c5a22a10ec30088a9204607840f182b50c5a177c2849127220e12e43b1476789c60d2412342ff801201344549023222a10ec03087470d06180490e84230f221d343e1874b0eee1d243ac84e30082221c151823920f2429417f8fc70ece006c0a880c48ecf22a481191150dde449c2fb8313001201340f783f506be0b5c3b38f75005a41623b3c3f5034e07840de80c5001e01a43b3821285ff22a4811911509c608e485286ef224e010400482a30c360c1417f4791898e22a481184e3115625447fa879104721f123c8c4e3206e091c31d83130c7e1e424a8c4e302e604ac852863b047240da455c009009e013481b8ff5025618ea454c4e3001207dc454804f048522a688a885d21a222a47ba803f087641e40129237224522a642e90d1007e07dc88a84e300120104037907904860a8c05f80c72546)) (q (ReplayFast.packedGroup 6 0x1e5c9528ce3189a0f9c1fd834906ca0dac6a58aad1a354bee5ec8b4b039a2b0a97cc0a722294bde03d92e8a5e7014c1175197a546465c0d744478afe111a978c4590a7e169a976c38905d14ba607281b2a5ab087c15352d18ad64b1e28a85a6a58717dc2f98724a57f030c88d454585d61ebc3da86091026151425152a78a2a128a952c24d056609c2951c65f0af21c5a94ec3d50e454a662bc883aa4c70f540db52538d721e561d892250faa0fdc1c3838504e20bac3d98794a44b1e4c3d8922484c30e2413082e8a4a30394250524788921162918c48f0a061352913c5990b794896138838905d5484e2de85bf0b3212f429852118e8a21ca8d7c80f094544ae115927a831f063c5ec512787ca4842556c6b7224d27c61b283fa93db169c41388708df30b0c1a79078831f063c37c8d6e9393023c4e449d384060c1a4e4c0890039262610182409127140c3379096900f17c420a46f9986a201c1e889dd1662160c4c4889313da44cc8e489c9225603944f783af0ae61ae437c89d305860d2c55682eb024a05343d789f1229b1ee46ddc6cf105d1be640389dd166226244e483d10b0644cc8e489ef0d7227b42b9889322560ebc072814b1b7613f429489f1091e0d64251881509e21d1443582ef03ee26841128343048a1b2c31286f89b7745344c44d45a2f61c4a556c191075e13f429489f1091e1ae41ac84a305d627ce3a2881493bb075c6de4807831e27741a48aad1a8a073c0eb91af100e27cc55f83d1239206e48d481b31b5a15a46dd80e5020e34548fdc2c30d7641e24e4c3d11662160c89981071391478e32b91d987ee457438a51af9a8a27dc5988c34a2d71124229514b8b0644aa89cc4fd0a5214ac6b38d650b2a04d4367916ca2571c84899802b011603ec00e5127858641e61dd9078a22b0f842ca81350d9e070419187bd0ee5441629485bea1a317d42094aad831e35bc556898913a60da44d050cf891216e2688c4730d412cc61e88b30955b063c5568d6f07a230d2556c18f13ba2ab46888d44a127125c0714f45845602d41524d45831e35ba688cb31186b073c5a54b458fba21ca598c5830c712ab65988aad03ae2afa403c807166e075c5a24b31966235141b48c469663075c69d836918692be604881b3050609f408290d0831f27dc7a290cf1b8644146de9093078a2be474983fb19c60e641cd83d707ca37046a5818f189a3fd4101824925aa09020c7c57d0782346c68882c30d6e0d3c43c887f16621dbc3d98db305d614ac072818f1b560494883c597014e0702882d0cf1b860f140e8856f169606dc0488db3036603940838d1b07761aec389887f0f6644141fd839b07ca09f46a581f705860bb2882c34906ce0bac1618d4aa1df09f4868c5f30421433e8678dbd03a23e4c5a550cf8e4e4296201909386e2313283cc2eb0f6621fc3895059a2d61c3a81bc047048d40ce1018ff520471c6413f4ff584060c227f3c3c514b93f1e24984f49f2702448d44f8d8d721bda7bac091036527ce5a2809113e53dce00485be9ee3166429485ba9a230f042be917f0e2a195c6884f6b889211a27b3c10f06153d66027801c9e971ad435b8d1285170a2c1904f4593ba2b0a6b4c8831787209c2d349dd82d2074c0e681d513ee2f0c4ee4a3f8aea1f7a4eeca3f13ba160c6b44bc39b7a2be65a5809103c1277657c8a3f0c7227744c4c98903a6257257cc3c507a228fe57c8bc303b2073c51f4bc3955a07345e14a398b36453a403c1d1039e35a23d2c3c914b913361f787a48353187421440098012357c51c8df903520f1426688071e9611b452e91eb08020f5c6ed84471bda11246038f45014e33e27a2cdc11e8a380a51cc1a9078a133451c84011e971c9c7064a39893a201c26681a9078a11b41eb83e707d2376c7068dc11bda301c67c84490e4e1c7c39180a70d6219347a28a391c05395635486c6900f13342c08e0c899b06a41e28009100e15a42d9857f0b06100c20083490736133469b8b751abe37e41618b3187761aec07982eb0f6a1ecc3a1887f035e1c5c03d864d050513360d488070b66100c1e291eb0b061332403c1a9078a11b431c8b311caa34dc6ed8ded0fbe11244034f49839a2bba7a2c597026a106c8ec81c09cab15e42be8b549c030b0c1dd86b70fbe03b46dad1a305d52f5e8a087de966306a41e286391662100c1b68aef03520f148f58b75039a301a598cddb03520f1431c846d0b5a2cc46f684490af22dd46fc86b517ad2cc65988dec988b0c3c1d0827e966311242bc83c50c722dd41e08b310d622f5e622880791021fe44034b31889215e48f888070ff2220438a864d050209fc04483a1074e0ea412b844f085e0c3a2e0c5c107f5201e403864d08a5201e8f8845500f60a021afc07b035d06a6236880717ae1c9c2d98e0d0352376a17fc5750d6a1c4a0d4c3c30af206a46158cc3107622043fc8ded0cbe15e4224835e835306a49059132835306a422482ff198506a66578ddf0352197c1df8b3098c71ad46224c2b822a44ca5ebc80708060dac63844cd86da0dac2664adb95b607345f84b738cbe2dca598c5790d6a1e1438b4a398b3216ec27e85291bda376c6fc8aef089215cc22987f7101e12a407280ef22662dd2403c0091abe002440385810e4e0f2438f87230bde19a42eb86470ba21c1c36386d7088e) (ReplayFast.packedGroup 6 0xa4415d4e319d3e38c400f81ff0f060d140198e6b1ca315942ae85550ac6068c0cf81770092031472853118342068c8fa47a7851e302a303c28f0c0e00f415d87a704354a7614880c51c253ade75b929d1c593ade13282691d3539067208291051a3ada720c5650aba15542b18e41051e3942987c1a3033e0312721c0c51c854c360d081a3261300742e78412a47b48f4030529d84ce386241cc585079e20e2929c7bd0fad48962c3807700de159c1cb81b8a34746a40158c86a307054c0ab801ca2d3089c121513984b20aaa89bc56d248d345e32e86531a2d44561f6859d02b2071a7c6c58d1b291b1e2e985c90d8d36de1f68147038536962ce81490389352623387411039351e2ce8149038d2c761f68155038525ce4b981d1130d0bbe8af826505dd0896112834282cb2f6458e81d302ca2b0a4eec5750d761c5c91489dc9a2f44dc3164d038c8e113a667c3d50e3d2776247850509450c762bc86a52545059618e8bd902ca27746b74ca18b124a72643c589190d326e1ac925291270ec415888929933468c17745f78bee084a5a4c58916910ab61b4822504810aa6156839b055131ee0849000986b0f34984483b8ada35a441d4165863a2f6461a8164912709341384165863a05946b7418f891e1f2a0b2c18f17b22d2c2c18c7b2616325c0cc8c9b1946346c6dc83b10b2a05941ea8c87036e03946d38db30ae61ae424785030946202c40a874505d60e2c3e584491b5505962c18c7b261636e464b8d1b02ca326c6e186b71942326408488931b6532860c78c7b192e346c6e186b70b064c2c6dc8ca3076213f42958db30aea123c91582fe9937325c8c14c7b9b5611b45ec83dd192e063c6518d1b1b8231ec6d383b106b2196c1fb844922be1f546e187f507aa46a40db807b1b6615cc22c45ed8bda084a64cc16503252cde1ac8f8c82cb0c745ec8165166e325e2c1915a9693041c6434165863a2f640c781651692328c6d3865b1b812d265a48d6e990f0f548994b49839e160468d8b4918f7370415b8ca296930ebc1ee83491696328c1ea91a9036e44cc1fb807b1b6603943ea86b924492c7618e8d6e82cb05941b48c4c82cb0c745ec818f163a2d24667816507ba160c1a48c9b251611b43358dc31942321c63d8c9719320b0c35b86570af2112490b9079110203943fc81b500f61162650c46d056e19641fb87d50fb2450442d87110d461bb48324c9b82ca0d242958529030e19bc3358c9b1a3232846a48db71b4a36c409a865b1fe5326e1ee8d03190e31ec64d8c9d192e1ae409a86571fe5340e15b865907ee1f548a08f4b0e21333e0c78bd9063a2d240b283dd0692066464f8d171b7e351c38082c325f6368a5a4cb1d1916340c69d82c307c235ac6b686590e020efc2c1834903321adc90b887910fe220440186090f66216c89c824b049a0984175928b199e039423691330d3e0e3c33882ab013e44546b385990e5616ea58ecd6f039e0f740b28b1d168e2cb48b48b48a617166429485b8a5f71adc32f92a322be21e443f86090f66098259bcb37186b073c6b74b37986a2cda6d8c6b70d7236c27c3c0a71f0d4b1e16191148f5f1ee43d752138b024bea18ec31d1b8146be1f382a6a14b01ec0d950478ade1f7a7c1c6bb05d534561f3918c863b0c744fb4ce187921c9c09b431d9f062f640c7831d1945337e027822e863b0c748524c438566093432d808304e10c7618e8c4c955b46bc43f431d863a1c9c6e1865919c20dc492a831d0e4e370c671824d05660efc5568c431052064444085b50f2e19dc1384c43824a33841b883fb07ae2ab4414857d10f222043b787f91886027c66f81c0955b338418e8b4b0b06078489980e51559338618e8391071e0eb41c983c7079231341b884031b862d2c32c88290afa21e444088830ede1fe43a18ce10322062c2da80e506bf0d7c0674ce1824a310c04f8cdf03820f841f18d4b19c6087c0a782a7200e0cfa66fc5971b55310e06680c908da01ec6d392471b553106335907a863b0c741e38c4106e22c3c0e88c4698830f24619c72908050c7665192131b4e0c746198c410b1244cc0838d1a988306dc620807b1b860efc2bc883b1102220c3cb8827254a33846218d13260e337a670cce1260e3452621c59108fe4b1a620c1b7036606e408385691a32344c68a83bf05fe164423f85151ad130ce0db82d7188246a40d9866b0cde03946198c431b62337c35b82b320ed310e16b866f0cd6310a620c2d7036e01ec62080e522661624335866f208e310e35c8c42a08f0b5c3378db10d6e310e394912898830edc619930b254a1e644138db3056615cc35c8c4106e2100c893872918860d3c6a54c43a0861c648234c33a4aa449c1a48371188e310c2b686b9188230cc4194c41988e31042c892c698670edc3d882eb058630ca985cce119be164423f856d0a2a1ae42d388330fea13c422c8541254d4c2608381b2863b2d2c0e88dbc8537029c14d831d08d14c1e1f3918aa60b1c9c38f87230d5717bc3558668a5f71c9c3914f83a5f6063c5ec8dc1158607547c153038af21c52980c24d0cfd4bfe110822b06f13e0e7c192fd9946484e32d8da69f0736f44fb83c70b0644cc07281e119463e0c5568dc29f071c9c38f8a5d242636ac0618ce3018e19d405382b31f052ab603d8ca31b4e0efc2bc87151102)))) (q (q (q (ReplayFast.packedGroup 6 0x10e417180c51c95009e7328e9704ca079c01f840700420e540ce83a31e6a0c3c2f282e5027a009c63e8b1b01ce1dec03e800a884b03a402381fd1e62019c71483a703420e540d18eb123ea09f474b824304ca1e9a0fec049074e0e542f3842504fa18bc0fe82050c6d109621280488acb15942fd89b10566279a2fdc2b1056a26e22b2c9ad13860adc4df44258bce19a42e8929281d3012434083a7072a4c4413e4085807e48cc7d0404780920e9c0d083950346011c8fa827d0d01011e0bc806700920e9c1ca931104fa110c21d80471c4e386471180250be2138c207876d1c2a12e47098e35007204f40b4816d0849011e1d3839d0042011c3b682ab010a3a7c89184e30f0639ac1a28e50810b1db434880851d2a03a472440858d221db41ca83a30be24054019840f09720c3c0428e591c7203a613291230c0e4c4a042c3a7073a1db415580210c4a067404282651c7a01ac01c82910aca020c66380e901da1d6a2b2c5fb161503a604180e911e623d439d40858d2200842b2875923de448c71e806b00720a4404288df11c231d4074873a8acb00843a487a906064c4c15d8e3b24ea3902023c0210aca15742aa856320423bfc7798265224617c480a8033081e1a443bf87831cc212e43d583451e0a0aec18186e105120a3c73d8f09008e3aa23b6c3a7073a068c0cf80c523be0c423adc74900b91a062f880648bf7474412144db8972103a212c5fb1c2d108e01f868085c701ac23182e2866318648eb42f9807e108a0c0c6452485019e0c080671d9a067c221816483ff0cc436b418180ce3b340ff842505f2007c7648049074e0e540bc843b1d8600d4019827d1d0e3974207818104021e0c1a284db0cdb174433445fb8342067c273815e884b178401a8e868637082413e42f98be201220ffd0150091060625d84b91cba0b9476f4131807e0604031406780ce04c40fec1a103464b720bdc5d10cd904c6966804880cf01242f380350066019c3178e5d074e0e740d1819f0bf6183c30a86130c223b5c75282a71d863b8c01e88b11cf204c4263817b030e4a84189863b0f1a1f9c21284631c8505ee7718ea51cba3a1c1ca839d07463afc1838241067e0b7c18d8c22826306841ce83a3033e057c0b38187067d019e0198e5d003e3b240bd92930c2a184c3088ea51d863b8c264813080930e541d38283261a01247688e1f03fa00d40198e5d003e019c7668e8703fe1e0c1a282f909b63b0c01f843b00c1136e3b684da85f33b34743826b05f210ec76186210486306217cce8704d606840cf82f9181e05a40b6916902ba39e2033c0351d0e3b4470f81ff0f060d143bd86830066397400f819f0eb64a4c76186150c2200fc7528ee30c7622c403383131cf23afc0c392a08eb74a6c26dc3031cf107f676484db0872110c0fe45c38efa017226dc0331cba3b240bd80351d0e0be670e81fe83fb3b348f48ec282f3067c0b2404985f20e541d38283261a007c01a80331d6e3a6c73381fd00923c941818e7d09b63cb4421877b0d0605e4000805d087600f477d92751d6905e60d0819f02d205e4950815f1dd60c4c273832f1df618ec75a44db803e0c0c73e929b1df600fc92d4303807605b402e404982f6000402484390886393c77d92d91e5907f671687490e8e47bc90e921b03fa448c18185c30bca0b5c7968eeb1e861d6c79284db01423bea3adc4b90d8e4a4a26dc03f087205ec7d08c0f084629b47a38369098e4baa17cc2f909b61d6c3f48e228eb7136c17c930d003e137c8048e2889b70be4986801f0f5a388401f84db09be392c987828905463ac4306821b0f0e47bc0ff80351d2d137e01f86970bba10ec30084de89b700fc2038269003e01ac26d803500663a5c73281e703fe1dec3bf878300161d6c1a2808501ce017226dc6970bba10ec300922f09b5388600f87e904d23bdc34b8e210e921e1c3d482bb051200cc730930f1c8a13840248ea902da05e430d91cf1cf60cbc7744e218aca06842ae85550ac6068c8f781ff23ea408270ed1f70f051eb680482f88c0f47bc3d442f9874e0e7417c82a705560a24986801f26223adc30385e324361dfc3d582bb0d2e1a3479887398c2a4a4a303c01f0aca15742aa85631d6e3a7c3468e1d05761eb41a280331cb2181c02e803f1c41181e0d0819f02d205e40b68e8b1cea0cbc0ae42f9a61a4c4475b8e310d1a0be439c86071d051ce698882f9072a0e9c141930d1c621a3475b801f0e7238748e78e8d047a3a2c8df874b0f564af28dfc01f0aca15742aa8563237e012402e8e3d007e4b6481051bf82f246fa746c01f0d1a38741248e97065e39d401d8e8d00ba05b48dfc0331cb13a362fe85dd0d1a15942ae85550ac61d2c1a287ab10964c4c3168e3d0876388618890209c3b17ec31086151d1a3a5c01f85dd0876137a39cc1a3033e302c14880c51c790be617c930d262238c475b868d03fe1dfc3d593131d6e4c3401981a3033e03141ca83a70506067471c80c90e710be61ca83a705064c349888e311d6e007c70c85e324361dec341929d05f2387401e813a85f31a3470c85e3003e486c8f788490ef60be48df8e29047a388470c8395074600cc70a830705be32128dfc5fd0c5a10ec2218e231c4e00cc93a91bf109a385470b84c7062600ec0b692e0a53b0e541d382830346067c94e8c0aa627) (ReplayFast.packedGroup 6 0x140c59b415987da0562363c6a70d8e1b5a82ec2d1074540861b284028f9f1f3c4428710a02308ac1524ff585a20eaa7d0c1f705d13e0e2f486310ba61b0a7bcc0f31f053d662e486c29e8f03740fa4035806a4a127a1c5e90d851dae3b582ea9e6b15f483c4f31850609fc01692b49e5b00b401583069e4b3574790c6cf1bfd3c2636790689ceb397473a80969dff0ec41384efb801a046a05ec2ab054e013c05e4e5d802a003404b4dad8db242ba6a0c2071cb92b661e786bf0b0a1c9255fcabf0a46146c6d64abf95b2146455f4aa59df62a946a04efb9b320d445754ef787864952775c65f1ba93ba629b84d49dc719647584edf8f8221ca0f9c1f303e20a9a748c70b1d213b5e3cd886082ab05540a8801c9da33afc02982a49d87124c0b14ebf85560a9430d92569d6f1a9c6d786c0915b1b3c45642ff90f20bfa75ac05502c53ac61df8271251e1c5a33fc2710cfe1e642a487fb08b13aa6026815c8397150426a41598b3a05640e54ea58c3a1b5a3bac3df1ab91dc6367848f0a0604d426a427b8ee21dd43aa87a104f53a7e1f4918a9d371cc43914e958b12321c18087249d1b052c8954e8b8ab2022c03c4e8785960cf2741c1c7009a452273ec3cb0222024c0d94e7b8c221b5a73cc6751bd139d600881629cd70f9c89d4e67a0ce418c344906498eb161c63a4e65876a1c4a730c64d04e1397608583069cb301340c64e51830e071a727c62b0d45392e3858257075539263fd8456850f05141434e458cb209341374e43827e424a720c52709264a5271ec1a1059a4582710c0bb1c4138ee0fb83069c73082492f4d49a29201bc6a44e35900a1f6a718c10102220072552c35d06a62a92716c3db07ba2e8a714d183038d389e03d88929c470e841c983089c4302e400e4e1f81fa007270ec1c722ea058a70cc85b0fb1385e32c8ca69c2b0a9c70a82aa9c2744cc70981b89c2b013c92b4e138056025a708c1b9226600ac93742f187960bc26a4c1c72292013405f4d17805e1052667c01b02c5331e104828085e309fc17883aa98eb04540dd44258b0e1092615c7971125237e1e688de9847195c9814c0f88b22c6e3fd879896170f348994a6d84a609fa512c19d244904c621c8130810b10e404249dd8ad64a9a130c3b704c1001621980049387180496049ad8bea103a172c58d05c9039e1dd80e691eb02d406648f388e244da3a9c3cb1fe91c1606e91b68c871c14321419b83361d4a068c04b01a123861df92a28c730f4431c48df8b0e30aa458c3e9157920b61da915e8cf745ec90b446388c61a3430282910c7a19ea404d24f0dc21ba437390968fd3067c41642f7878e06da11dc5f3047507a617b81e88e770f2490946358b12333a2fcc0351ef115561f48d4684db4bb413644fb8b3614ac2dd44dba3e21f4413e44c38372468c04b4425a26606e403791c686170f3c08786bf06150e8e10f927a873b196c68b432787a2452a192c09118690c561cd838f04fd0c161e681b686070ad491142e589fe45b214ec3eb06090a668a48164852b0a9c155806f1eb10a4e1da82fe84f70c5414c423b805a09ec1094237864e0e141924219846e071a107c593091e352426941e981b2083a0d6c03d101101760d081a300b906ae2f784fa832b07340ea897a82f317c426d413d809a0312074c1cf1aed0356017802681a707740eb8a1c80d70744512405780161f4402b405d83de00b400e4057804e003480a800a809348644a640378342068c074400b809200340bc800b1c9e01440268efb1cfa10ec21c8f2d1e4a4b2c2f59195257638b420a8e671e8600dc010849d01a605b474d85e505ca130a005c0571d6a05e4024800d074e0e541ce83a3013e002c73e80551df610ec21c8f2d1e4a4b2c8ca92bb1cce3d0c01b8e9b050a0c3c1728ed1054a0a3475b8c74806f465496583a7072a00dc141926a806f0e9c1ca83a3047e0a0c1858f7880170124006800b004a0a7474d400b80ae3ad40f48049006e38440ca8395033a15540cf813d0f5238b403581bf111625b40d581a7035a399c3e38725132a01743a487470e76002c06a829505261f3c442871480bb012401b800d00b904f609e80570092003411d821880bb0174181816902ea399c2128f2484774b2c20985f90485086604f80c8827b027c02b8eb5074e0e740cf8ed1054a0a340df8b7a80af05e4024803700ae014c77d8e7d087610e47968f25259617ac30a9195257638b47338f43004205b431a823b027a3a6a024c21900911eb62fa84da84330e9c0d08395033a068c8fa802f04311ea6017905c81330e9c1ca819d0346025404c802d04fd1716015809a843309fc04d412da46e486a005c1e90eba1a0c10d821901521714096800a8f4f0034062477d83a22f123adc04f01891d664c881cd12f5181e2be83c10e2917ee3cb87d8884b06840ce92b885c7448c0fec607057503a62e7801c81cf03c44ee407d86de0902033c23d2591011e01e90110275009e013804703fa019c71480e91e620e9c0d08395073a068c3b682ab1c960a448fa827d1d2e099406489ac804f011c0fe80671c5203a402483a703420e541ce81a31dee01f415381f10be247d400e827d0066009c26d8f21087205e203ec04703fa03a4798842503e2019c7148049074e06841ca81a3033e17c48fa801d04fa00cc01384db1e42)) (q (ReplayFast.packedGroup 6 0x371a9b8c57f0b714dbe20183fb07921ca2623cc690c56311a9a2c58126891bce77786f31e7513267818f5109923ca29b6cec51dca1324765536b8b3e1ca2783c6e11e0d40663859258808b011423090189d77132475d41ff8e12187c0ff5369898e1b641999350a6cf0044006832f02c54d963708ee0a5cf00c4973524d9e761b847aa524b9b5619d46e04e63886a398c7568f1b24963b1a4b2c5b50e0e1ca23acc1950eb22592778c44108763bc2752c31907ea30c260fc28f183d188638587090c411b5638486d49c8f1c2475246d58c3a139436a44e19d8e138409d8f1b1de2213c723524b804605dc02350178e121b5436b84c70626405c925512b8e161c248954e7b851e338a360c4b90d812cf6385924c96070fec395497b8e1239ea432c4bd0d811e2e432878a92e725cc4c889e5039e25ea43ec06b10fa2c0c0e981cd16792c0e5e681d916054d8e77786e91ead4d8630e8310a6bf213c153535d9db61a3c763535b8b921b529a2c3c926894d66133921a9ebb099c7ae53578bea451a10cc32f0431285e9ab8a170cbe27ea9abc65b0cb227f29aac3c703654d4e307861b04854d460e38164a69f166c1f481c680bf009403040218042017a925c60d24954d361e392b8a69732dc32f8dcca69316647e35347959629d40418a309df7005c77d4c178cb6305a3e7c3e90f9d19ee1d782b70cb219ea9a2c7270e3d4d0e2c181baa28f15fc2929146953b17c4332870b15394d061e4872708014cfe1b68c329ecf0b2c1b18f669ccb21b473250b18a2a1ad42bc848f0b1a4b448588832a6270f14893530590b620da97dc2b707ed4b761a583f6a47f207c438505d8c2610a2556ca3f0d762ab23b8c5950ee11db6427876c82630094098503587c24b72819c36920b9390e07f8e4289f715fc27d502d874e015c3268395050500a6014923e9f1f0efc97d42958b024c120f9c1f3052909b61db826c95f30f2c8194af387a22be243bc04b10ed287e50f8a3503b62bca7c0c3db07b2333250fc1d103aa287a184c3090f8e0c1a7bdd02d1ef63e3c1478f80a05b40d4989902ca67b0efc389533b802a003404d44b781fa12da99cc5910b1a2ff299bc591132d4cd694c89b08c4318842ec495d8a421474561451f8a3e2572999c55f0aa21312998c3cf0e494cbe1cc838f06114cb60838192a657006c00880969c730f2c13f8e3905054ca62c4872498eb0f3463a41958b3e0652981c49702cd2576981895ca64f38c489953258ada15ac6b9451f8a3e144c4b1532393fe11ec4fb44b7893212da990c56d0ad627e286fd1f1081e482c2fa830c898716248d4806f09853a5686f8410969f0f3c74a496d8d9e3faa4a6c5710ada15ac5a74195832a253c0ed896c832b06540e8894c97df142428a8beea63f1cfc37d531d932e4c6e0ea896aa553142428a8df0a1bf0f34088802f0365359e28e8d66896f0b34954417b8b9205ea256c4b7095942c6278849e9c3f1ad418e4c458056387a57bd0b10876437a3becaf70efa2ce257bc1d703ba2bea069c3cb188901ae069806b01a628f40ed8af681a7077c069406b83aa01aa68bc5f1081d2dfe2f88d1696f72dec5bf4a57804e159a52ac5210a12145456b498794aa0d4c52b49839306261a98cc3a107260c3a6c5c5090a2a362a743c04d009e3a1a4b9c97303ba075c4b653178ade15b45f1499f88f620ea4cdc99b133d4c562b7856d1af527be28a851d13dd40d6148828d20694c4e14b9066a623174c2e486c0948b148428a8a44a61f14545f9407d840601f2801c24d0d6a197c758498393020ac44c14f619ec209ac8014d658a3a14546b24dcf8ade15b42b58dcea5db153c0714b7b96f60ac45bc499ba5da266a986c5210df54c0e28b89ee89a316342684ccf802a333a18ec65f077e0c72976c2b113314bae2c38638a5c3005c0068120a5bb165409a81c0a59311f472747af8f5e0baa960cee90fbd4af61b38402a3db300c0e68b709e6b1adc79a51a58cde0b64841432987560ca41524df58bce4692353c6a70d8617248f642d985b237d469842d98d6e0b6295cc58703714ad61b2836b03e91ab6049810503650cde19b80dd0d59081e1b7820704811ab635681f48f870ee43e1526b990e03ec9358db68f8715dc3e152a7832e0664581505d828241728aec3b5069628fc714d15d24451f3e2ce8e2885b31ad46944263876e098c17082d90f9d4a8e03d91a8a44b1964912502f852e40ba94ec3af05d54a16092882ea4f719644165275806209f2935d1a31c41496e1da8714a49f46a48d184c324de44e2921c02f24dd36d66da8716a46f0f846ae5233849a0edc3aa522f878e47aa912c6b70e211c5e1dd8716a43317cc1244eeb801e006c08f42dd990e468c08f426f8f261d5416e826e9c2f46643f04dd79c2e375c65f865b1c0d385e77586571c2d3bae7758cbca4270f4c1d5428b851618228fbc27d0c8a17cc33251f58d9e140c37b51df8b961b0a6fac6b91be922a61ef88a885d30b0c17451d1843e0fac8d051bf8036004404a50798d7615d40789078a36f1ca47f349f187ca27c2420c3bb18451ace3598840a0d341a467b476b81e61daa8c6c3e9231945b61688340a2d3180c10e516187d20f14200515f87ce27c21fec3e506ca0ff28a5c0f3226f1ae4175512b8c261762834ce791c113e863588fa0966f) (ReplayFast.packedGroup 6 0xfc78b8f2f1df2178c21a812c807f3bc4651400584361c2c38382df23e20aec0028e9d1e5e3bf434d8422800b019c01791f104ce1a6474c8e8f088217744e18601007e137c423884b000a459401183450276118472d80011c7e01bc17c82431d0a236c10e80f51ced0be6385861b05461a1a098c019002647c4170813105f23a641338f2e85f3004c00c82e102620aec220869b23e24abc1218c4885774eb478c4131883247c415d82f900060094098884285f30aec10d869b057f110464f42bb85f20b848f88e991e2e3cbc34c85e3004a486c3bf87830f560d1415f82bb07e200bc10d8397082610442e783071c9a0144037842501350c1e8f88e99004a00e414680611d6610fc3b08f230a4a1b7217cc2e10436019c17c8f171e5e38ac34c845119510be6170806723e20be434d844126ed019e8f8830700ce3a72183c26704ca38ba17cc41923e2000c712912302631dec34182f91d5a07c431085f502610be601e84e085c3086c385870705bf17c4333421ba3e20ea41cb827d0fa24e7a098cf1d0dc204c20bad1f1232504c678f81ff1d59006636f801880cf09a470d40198142004c03389650262006480c8175232a398a0bac3a9073e0a9c8f881731d423ae47a88f1b004a21da033c70b24b2004c00c81310e0e156c1d4870b00ce086c1cf82a70ac213cc0b981750375086e8f883a9072e09fc2b0855b09e63b6c79484c9027610e464e41bb9bca33cc33a8e0282eb4db420d8ceb051e3aec7574173a496338a09dd1f11d42099c79f413180323aac786860b23e23a3c38587071d8a009401e80671dfa178c133921b0ef61a0c10d813b05124b3c78140678bce199200cc61112f6480c38383650e55004e03380131e22006421c8f2a8033006479d91f11d460ea41cb8553232a39cc77392cb1c6e09f40dd8265034e2c8a033c0191e7604c40338ebd047a3132033c0191e761c2c38480671ea6183c2f589230bb1019e338821507520e7c77382a71cf500660338f2b05c20064098406782620b7c00cc1ff1d7a004c788860123e23a8c2ad839f004a10ec80b85c90c2e3d4c00c936905f100668f88ea30e161c1c3f187e723de212c421862d04be1a243338f4c802705cc7ab81310e161c241cf83a502ea3cac1838f3b0c264a6c2f591951d02019c00c85d91ce63af41a391ff00260c7c20a816d0a4e22ba183c1751e5605cc16fcf570c4a1eb4926417582e605d430982de85c31b9c7ab42df85be3d5a0bac1731eae05d416fc6e71e7505d638587090bd60064216417382e63cec30e92070e161c242f5801882e741c474081310daa3cac8f88ea3004a00ec0ba844300c61d1c34181ff1c8e3af41899168826304c4777817312f63d5c37286eb1eaa0c1c79541739dde47c438483970e0e0e9479d86f30dde4d8c7958f550dae3adc2e482e0826304c40b98f110ec20b7c79d86f326c6139479542df826207c40b98f110bd618820b9c13103e21c2c38481731e7618542f585d882e710640988eef23e23a8c01287090ab60e7c1d285610876178419e8e81068205cc3a491ef10ea0b7c100433d82620cec9b1413186263bbc8f88ea3004a0e7c1d28ebd067e0cf48388f110c761e1c3c691ef068a4b8c0988f551e560b7c274820122b2178479d4307a3e21c241cb8707074a17a44328f4285c349fc25e830685bf47c4751870705ae0b8416f8f55071a39ca68ccdb11e9634623c7c0db22ea0e3c8994283850609fc03791dc803b0fac12982cb0f1e38f40d1902d1e5a007474390109b8f0f0404191969b530e841c9830685c709941714c25811a403a589c35b06ba3092529cb1314a517ce2f981809b47004494f4da19b8e36846d14b5388f611c46d08da88657064c195818c81d31df45ef80e916a5274e08389d2a78f494464353c5816e36da9e1c80f0fed4f0605b83ef23810fce1f783f2a77f16749c253bd890a033296fc5090b4d40be1f292de9f0b3e148179080a7770f9c8d053b9812209f29dbc5210b4d4b7e1b092dea76b1ca491753b38ade4ec63ef85091ad14ebe1e39126a75b47c400182671d8d4e7e1d4939ea75715d424780f11559219643283068ebf0f0c3af53a9842609229d3c3c523194e1605b9384a74b4e949d391210dca42829d3c6e10dde42ba9d2d0ad22621ba488f53a386e21a129d0c635097a321a9cfd1f104fd4e768f883a9072e09fa9cdc3b518454e663fa88f2a72f1ffc2d34bd78b4e2f5c41943ff86c20ffa352c47308921a929cac57727271ae48b7428b85860a2a923c473248d4e461b58402a71f0f540dd475f86c21d7a3c2cc230cae1e123bcc6b51a891d363bc874c9a8b0ed46a2517b877645ec51f538d88e220ea828c8330b4d3ffe2cc84f285430fa41504f5fa0a23ffc1358f5ea45b0f9c916538b8b36160c2dd53598bc64d629c4c3ef1a8d4e1e2a691329edf09947b7538587de45229c1c5ab0b62159a0f5c1eb03da1d529c0c57d0572181a9bfc85b0d3948761f781c6a34f0f0c20046458c8a1924155466d8b9219b2589c0f101da2c4a529cc27161a03bc5294173807605ca10ec683243a469c10e412d807e0094096462d8bc218b20b9c02502e6018a9bec3c714b94dee2cd85ba9ecf1afc7b35379877e19642b78714a6ef0a0464f53758c562e1a9b9d0d10989368623f84791b41371e23d848108ea))) (q (q (ReplayFast.packedGroup 6 0x116a6d0c57d0816318c35a922a9a6b34d446c4d418b36160c2de4d3585f2230a690c5830b7101d6380840b081215d435a80749a3f226444b847311410bfe3e582fe9a27195c3034ccf8cae4e02654c40b0d6a327e2ba922b05252b062ba8ac0993b1ad42ba849e9583102c20487010d6a208e56088229907102c203812909a53206358934498fb0f0c92444a5894a14dc2544c498d621bf2622c40908161f22612c3d50b12493a545c35306aa0d3c5454c1f8b021c9260dcb03237a01e25ebc0fb16052dfe2cd8155038d2d0e1d892fa967b16445fa4b2d828e36dc0c580af016628123c7c19d0f1e159a261c3d509852aee21e8172951b4c2408c811f01164ae2513d37f11010b861708a8d144e03cc55d4a8d81da03c45a142e1965a2a340778d1283df07bc170484b83de212a10ec1ef04390e360f7838c884707bc21140f583de03d219ec1ef06790be60f782f8803b07bc00e428383de0a0a581c1ef18491f3e0f787ce95e707bc895478d83de1e32562c1ef18892ab60f78e3082ab07bc0aa428783de0a1a52cc1ef24d529460f78e20884b07bc2124a1783de460a502c1ef238927d60f791c6939307bc4e4432783de0c9a2ecc1ef0bb1270e0d981b5071e26e62a681c6934315bc28e858f08ea2f5a4bdc5832615259632c84790ade4512491c07b2521247e2b78d69147d23761ac8d4491b7124c29284f686730fbc2e7433586720cd41d548afa70e071a456c5d70cd107f69ac826703f921ee006842a90db15bc35b886d0fbd21de1ad86b710ba1e1a43ac3d5265107fe0e281c30a9a07fa432c011001a058a425c1a1139240b2424cb1918da076c53342e187d6094c152822b0e0e0f4c17089c903423fd2170c3d30e0e0fac129902d05a60b82423c32515e504ee27f813a8ac3149c2b0484396a63682414c57b1b8d187607993948be70acc30e45b78afe16da098c52502610c1e2ce830683cf17cc0f3480d879e3d9a3b6c0510ed909be1db826e84c709ac131427b87be09ea3f3ce831c391f8e3808f8e86530fac194429587920a523d5cccf1ce91e361e693268f0f0edc9124783856e49ea3bfc5e724311dce1aa88ac8dff0f047bc461d877e39122eac8df1d290a461b78d40851b0a447ca828d2071173e383921283e30f449dc41ef8baa173c0f881ef0c3a2372379c2b50dcb19d484046df86960b0c94e46d586020dda360c1650c56445a230c24d0cea21ec414403f88c200fa359c59b038d1a1e39584fa8c7b15d435a85031cc918b616190788c43144436786f68b6f166429285b68c3b18bc121461b8b124e3a30bc65920b10a463388f8505220a3c7be460b9eca069c7d6460382fe05f40bb8fae8c0305fc0b881771f3917f644088850f2e1f7477f838707ed17ce0ce870707aa46222f1c5910b2e37a22f0c4731ed5177610282408ac31afc95542358c2608d2274c48108ea2812272ca17136626e432b89ba89c3167c27092411595138623c847f1589137e15581810549025600a800d012913261f4934087c304d41a786cf07c2455a1c6c015001a0e32251c41b14a1120e38085750f91117e22a8541094111461f78abc887b0fbc05b81c28867035c899442387de03d220cc5190ae612a21d2c2b124450e362cd8287016607121a2ca3f236a4b4217cc3c70b0605bc17c9132867b45247418424863f1ae425143078932054c27b42f9a69e087445842df84a60b7a170c25323820b7e15291870be609f215fc59b0fd103d62cd8abd01ea071a15dc6b706b2399214cc80f0ee50876037802b01e908568a481ff871e06e20f3c5810b360f54899816f23462af40e3806f01e905d6028842a8277123c2c684d2826316644064067805e2dfc20a80638bea1c9202fc647008f01cc2274045885a1744227403f8866120c0224029891e00662ba8aac8027004c00c8c7d0cae320200cc65f0cb2347a009cd211906196c69a40038e0e004c0018397073e2c0a002c5e70ccd000e00280190026000c767802903fe3cdc9578ef9007e47c474c8025010900a675991f104863a6401283a9073e00a41538f33051e011c60d8523007f25947914029a3e2090c2ad839f167a3be44b28f230872017a002c0030032004c8f880050052090c62689650876110c1d4839f1d5e3bd459e82a7007e3ca202fc29902ca268405b80c2807b00f402f403f8d22307a014d2af03fe00a400981ff007e000c4b2855b0ac213cc6dc403f873e156c9a8832f053203e40028013000607fc38387290e0e16d426486910e5600244fa4029888610ec77a8f0d00ce3c1a002c0030032004c0028ea703fe259477286e71d9500168f88215048600fc012803d0c06383c00283490dfe156c1cf89651d96110c0bf935100c629643738125030600a472f403fa3e23a22002d1f10bc23a22001c03f003205d400c80031d9e000c00c80051d8e10f47654005800a1b54772936500cf1c2438385f50d8100fe0018019007e156c1cf8ecf1d8e019c220829880cf156c1cf884f01f200141979350807f000c00c803f26ba3b3a01fc019000600fc7638edb00ce3b1422f8daa80cf47c474481e71db63b3c2fe85e1007e07c438386210c5a21248f78025040217d42f88ee11daa18f46df891f0d6500fe95780059d9e3b1c2198ec48007086c00c91f102620014170803f0006404c15f8e98807f) (ReplayFast.packedGroup 6 0x6446348bd83ae244a45dc19903ae243c41188fa91730fbc52881c2912315d471048238e02102c20485750d76208a3e4c40b081215ac3e4416b82d622da445c41707da161c0e1914902a215645818c1b1129105e0598b1c82d705c40b5844511860754203840b0b1a134c8d88835103245043fa81df111624bc8d4807b23460f542c484070816163426988190fea10242b6845b0c9a105c392488b8812224446888d71192222c2c3856f25d646b446688c500f622d632f845a912322d4487891311224bac4739299121922d62c688b90b4e22d44938471126122e62b6856f125922d62c391ad078e499423688a51606228605980cc912b27d4800433d878e0fa419e406787aa1624033861b00661f1c20a85f110e922261f489b922ed1fae27892508f0b11c4467416b80ea251420584070b1a15ac497893708e2169c4188833100613c4269816b0941111603a8944857303c47264075888a01d444a8e5f0572230c2c181e122ee01ec072892f0a03102c2048e2a888b246c15c40758f0a11142ca85010fd601d409488b680eb397c22285010b2a1fac09a890b07ca049415c8577032e01d41b3813719c20e444a5888906811fae15c8577032e397c205840709a636fc40c870109e2252c640849e8a03140c15c44458572140446585030889140615c850111b2111644a8e5f0572101c20488b1269e027c092820f126d01d644a80751cbe1c9c15c8445128224944a588c31292140463187eb117501d672f82b9034a160c8bb80e511421e1469a81990b2a01d2450ce5f0e4e252a44ac925126e11dc4a448898e021b2c25a47eba2821fb215cc2b9122e222449f88c3112a1fac29588b71142252c26481cd11b1228644a87eb09fa065c4928445114225023f5c197124a11144a085bf0e4e252449b894b0a1a1c042be87ea912b249422289410afe225445b852b0a1a22d44a5872719c24dec36c890b11b224dc36781350946206c7f548b5888a2504492850d032e2286380857d12921fac49b4895924a11144a0850f08da22940048895125e1c9c6674895832e24942228941001224bc49b862b0af6396c3f544b58816101c25a48898f0a24fc0d282f711be22243938949129634d445b8925120614341ad862b0d6e1654641923f0df9222617b83c70b0606942038409111216ec2df8d35116e24942c5846d0a1e320c49b881d0e82119c0538a5d11f122262c184bb22ed1e1622289408cef14340b244458f0a149449f8e5f0f0a22544449161088a24bc29484fd0cee2284077894b11e21ad441448958f0a149449f84450f0a14a427e8677114222546d088d69143368445a46778cee24bc2cc85811c3611b42de4895839a1112444c7850a4a24fc33bc4450f0a397c39384fd1b42252a222c92f088a19dc44a88a08cef11142368e5f0f0a149427e85990cee160c0f09177166216f403d80e50e4e222448e847d1275222620584090ae61284408880f0ff221fc22d88890cae2482444c947253223b233bc445117211bc45e44459cbe1e1429284fd0812111448c88bf1172222470d8573118220443f887f91176115400486769c5715cc495c4552786128248cce5f078e1e142928e369177101c68f44458f0a13f420388bb10221fc448c84450c5624aa45dc8bb0f0a14944938e5f0b0645dc072878509fa102c25084a50aea1ac49a2892c918332744604e1b8ae6397c3c284fd0816102439d93450c9a1ac47154c9d88163272667cccf12951e162cc8e1b0b0616e472f8e63125e078403d846d12962524204857908aa1fe444087910cae1e1438783bb0d6a38c472442bd88120af270dc2b9122e16644a4892f1186386c731894a9c37386c4924e638b021c9c2dd4e5f8572245a6dfc40b080e36fa72dc4071e1e028479c4e4d8d7212923f5c40b0812391c2c987cb0fd5392647188df11d1391e203862b08ee111246dc59911b50ae615c892e9c8b000c2b34e3f885210ac2e4800d082538de9059235268538be9b084f488470f44390808b2266024c2114e258822103c00692b09c43102c51f8c458d7648aa48dc51912490ae615c8948896b311425a47ef881e345c2fa82d48f934adc25042b992360ae471287c90fde074c45a47ef924a389448d82b90f92388431583dd192e24041ac87ef127a4724477865b056e2d0c70c86a28fdf18ac20385730a32248422287ef0fed38967108e250cb638ba718cb311149389648d8e211c62215c3fa8e249c63249471092c9056e38be4528b3111e138ae22993c3093d389695184568573102415c4e219186073c3e44d1f8c5611123e4c7c91a3e230a44ac47d1129347e71091a900f623640f383ef1c4a2cc468f8489018624dc47c82b50cea416a712c92511f223c423e865b07624a9472487989c4338844a54921924211f4204845308aa196c03d872111dd388620486570af20ed461188810ff2246c22947c991b222940ec857b032e133420584070812030c47c89370cea22dc1c68e21128210ac2c98f010f92200423984649c430e342cd85291b4a05240579209031a00cc9844e1d90f6104248dc47d1235333e2048cce9c37195c70d491b88e6246a70dc40908fa4e02707c2b5076a11cc70747db903e1f6a707c67502450ae61da85790571371e1bf87728573195c15c8c229b7f311440c84d29b634a6432f88810ff2)) (q (ReplayFast.packedGroup 6 0x7e40fd88a48817146c20548cd8d7203c44ee48cb8cea4a1a2ecc6630cc21762464c6b901e24a72463c6750bc123161f388c38e5246ea45ccf211aad22be1f7825307a21ab445788b914a20a1c7459148915f04fc07d88ae917f094c1e2803504f922f62108f30917714ac9b848b7871e352245ac353060522ce2448d40911b0f6c44646ad87a21ab2453d28f10a50bb604582ec914b1cf441248a387d21a12384c10501264d52169c70905a5108e1ee8bfc873b160c211407580ea0e72412c0751049171e03a85c68e6f01d439b473d80ea1cf244fc3d10c61226e31586fa91330f9c1e2825325b63a4a44bd23524161e22448c3cd0c6109be8a0870124b6488429d826e911b0f64665481d8b1e2b423f9c3bf12c91fc62c78de48fd7146c35a885d18c51a8635b88dc845f337c117805322cd18c62c1816f226600ac25ac3ed16fe01bc55e444587ca0d94342440b81e20c7a203c62b08ee1a820b5c3c9224d01d603a844503ba245c3f98075088a076c2b881970816101c1f488b7114a351c4a087eb126e14240b586d912161b3c25a84d10c623c2c40e8f4f0fe2252440d8e47157505ae22287f307d201d40ed88b71a8e250428488a5126e1fac2b88db7278a027c47c89490cea05aa3f9c075088a074446c47eb8fd61112318c4071ffa3c2a2f4c0832549168658d92a4827703b41ad917080eb01d409d8944894f45cc36f413b8276230a14cc4090c6104ee14c888d027510262f485e710e90af60db838f1a8d0a6614c813b057a498c4a5429982760a6415ec5210a3a22ca14cc13b125e16942d0856f0e02102c20482bd05321f2c3f984a68533169415e819905322232253c45500f631ec61a893f120623c41e892e908161aec51f9229094d223628a893e8fd716343f54299a39206dc63d888d05322312447c1b718f60a661c8838f011a021c14c4889820e12dc61a8b03029a06323fbc7f71b4a041407d88c0899f16742498587033a07148a48215142e0e7c26742bd8cbe0af2411c3d11ee91fde0a48d471b4a270c1cc838f016644cc9768b0288d7167446081c511120852233cad90fa231d209dc075128a04ec2b6892e827704ec46187f71296208c461846708d51e162ce82a107d246a4643821d038d119e3c288b703aa236423388a48f0b0bdc033446b9046230c48b81d703be22941ea888f114e23340db88d10f0a11aa447d1a9010e468c643859d142e22dc0e280b317ad22260438a16904704ec4a047f78fee2502408c58f27191fde22287f711b215bc4529115121616749c288f907be119c48b8ca906a624fc97588df11e2240c15886b71a89119e233892e8fef06642c881d703aa2b0448b88b705ee24fa3f5c58f1265119e03a8945081616741f482a1067a071c7418937013e24fc0a98b0308e2119c9aa87eb10011f2694c82b11c51140624c81530202458a235c56d081211ac951845488d7102c3fb880f278d119e203840908b7163c233438388f2169a0b5c407081211ac23c93968277230c222816b02760e0c44b87c9190e0394084889b254614021c1c8a308b60e0c408858d112e1f2420485a7107620cc44687f507a2429422a481180ea227a3e4c47111310e0e1c188a289a71fd482843838212041c22d889b1c42223a09dc16b00ea04ec17b9263239206dc63d8391071e023404382990706116c496856d1285116e03a856f0af224a21c1c07b00ea102c2048383128624a446988eb0e0206642ca865f0f961fcc22d438380f6102c204858d0706066445e870103ae1f2c3f988ca894305040a58b0287070e0c46b42999c86230414381c2827705ac14c813b09a6111449f8c8701ca102c25088110ff246a403d8937013a24ba269c07511ca24e42b98928827701d409d85690a6a14ec6e7915b1046250a09dc94b09a60394205893f0942202c4018383020e01d409d889111fd04ee08380fb020a0394203813b024a22fc0ffc8c103fd134e03a840b080e1f2449c893d11a2249c2c683830366270c1e8812511d2134c8d992988f9301d43e489431252234c45a808d010e22241768910916b01d42058c35036623fc1e886bb11d6127c91488e0911301d4204807b011a021c048828711d610f432f88f708b62c6c44947c9929616342058407070630d40d983d10f92206426981251386224446347c9881613c48a0849f0d7623f494c88e2870701ec048892f11e210246d842ed850e222214cc16b0816101c0cc8595116a22ec47288cf0532239c033892d05da4d5403d838309a620643fa809d12690e0e09a93af12110bb6205840901ca041c25087c91202204440a838307161fe43a288c90d721404229826b05d9239e0b588b500ce24f214cc8b5053224f47c988e8853322ec47288b500ce102c4778091275e03249aa8909013e039481a8299094123962b5856d124d233e0b588bb116a239446781d7121923968d488bc919f233c64388bc919f01ec07280671192140449e48c988e224d245dc8b500ea019c4a148b58b2a066403a840b08121c0445d915b186a0c942b4807b0f9612d46df87f310f21b2c09281351192232c0eb88eb116a24a2465c40911ce22d448648c9a05e241494c88e491771c3438085950332102c20488231b9e22ec3e58dbf101604d464e93af120d208e03a8939104623fa460c0b3015e4c2245fc40b11a2) (q (ReplayFast.packedGroup 6 0x2d72654c785180d32762b88b58990709341598ee29903286c94c89bc98fb302494c8b9898eb33ec94c8c7898c74cec0644aed94ea4a645764c318cae196c53b4b978cae196c5cb4bd595de145c6fc4bc78bc219d45434b7f8b3e4dba58ec1d517512c6e5f0848117a924ce2398932928300cc4a04079a4ba01e239ac00d0e6923261ae88c8932711c44c949398d3224e209dc3b9027508ee016823a8573146c15c4add87ca31f2566c3ed16fd141628293aa9583094c14e4a9b86d619ba4a4c253078a2522230c2b308c1098e38082628fc70d643f145fd876217f2178d39d05e118861aa862094a705a4529401d8796007254bc3db07ba2e72549c3db07ba2ea2546c3db07ba2e92545c3d91abd01ae5458dc9151601ac23a8da695172d4c03549b3813a26ca544ca891af211c46c24a8988f211fc6b84a018cae496a12ac25504ae113a4acc08f23e20a024aac2b114e924ce33a88fd8cb6280236ed1d3147d0e961d883a480d701ac0eb81df149e01ac0ef88fd0b3e445436e89550a02243c1bb872d211e133c4ac8932899f167424984cf144a02cc063889492b319bc85686b70d6a2a4a4aac09d12aa25644a9895f12d229461a9861a926719bc2cf8a9715ba1ae428a8533212d1b762cf896b0dba11aa47ec06b0f93077c3c7c1dd1465186e1da87c88a430a4c8da88e082470efc1598122899f161c2ce84cf011a0852280c59d0a02148404680871182285c0e245218b3a140452881ff142e230430d44a583aa2f4a0abc709179101ae0358ab903aa076c4f58bd30b3e1b745a0406b957227ac3c78d7d262a07540ed815700d62f445e385210b1e169c41d8833171a13c41e8809125d606cc5e480e50d6a12920abd3151b1224cc5a08d9f0b1e169c41d8833192a450431c809111fa15442808e7d03fe23040ab4a51879a04440d9478f957227ac0ea81db0f1e2f4a500c2b30d3d1e3e5a0846b8b3a1c1c65085892352468c02f878f08d51b762ce819d0e5a1b742c483d52352321c8d1846b020249943c788f700be24624fcccc30cae331247ccddb26f237722d1c5a313bd186e8a4839b11f20852109c213006200b430d409980ae026481649dd938a265c0538a0893a7184c27949c7901243f24e1c3c513e126e61a7908a89b747c426d827e88131024317428d851a3e124c9c58f1ed50c3e2f7830e920f0dc4123473580220814483471d8e3a198439a4965809a473204cc64d0131252e35c8bf2929347c413e494787d2155488a894586f20fea4a1c5cd1b5d250680a87c70e4924fe2908a4e825f091c0978240927b094c1e290ef235502b62e480ac9277415c49c90e50d2243b249cc68d0d2e439a49bc1a123c9177e2ef8280909b213493684f8926b15bc2b68acc80f34c2445280789267148455c45618b0a1582498c49309e60154956492f88ea27da496c763050124a60a4859d1c5e4a5a19cc2530671249e875868921e124961da83b312f92486019818c923b281c23889fc92370f448994919827221d2325c64b122301dc227490f9222243a48bce4b089d243e545890e9227145466a491195160d741ac8a88921f2a6c1ad8cfc921b4a3468686b51a11242e1aa8c30921314844a7490783ea174c92b490593f211c450049038b1e2822480c54f256523fe4f58a1b0526283a241d0d11c810e061c0848282af055c50b925d00f123ee04588fa91fb343c8238d9e91db23b469348fb8126285a47cc55100f1213e957884f234123de00d84990e69228e0a688a2914b022c45248f18a2a35fa477c5150a422b7a05fc56b017d23b66a88de107ea37ba475c59d07de45240e3815314a123a62b5856d17b502fe2b68dd0813b02fc0e8809d12fd1c2628a8708817f02fc4cb48e788f61012451c14326111c2623f856d0d6a195c90f887f1102220c40787f9104e169c29f853d08b24bdc4ee4345932607544b3409d817e4c74451870911ce228c17b8a0f068a46a403d80bf132e27fc04e8a08868b228c17b8a0f017e265c2c8932314360d144e848e7820e0db425b8c3501164c240a6818a91c3163c23892d0813b164423892d110661fd404e48bd8b1e11c448f48a3817e27ac3ffc1d7132d168e23889e085e71ffc96840bf8b3a23841e880bf07de094c8a481c70172285c049927503650af613e82810bce168a05fc8e1057a16741f481c702a60a842aa80bf05e6228a05fc3e91d060f4405f8d49001e2a349aa45538cea2b52179c59d07d2071c0a98e83033e39f492e8d49235a4d542a982f2857b0af43bfc9eb0c5b077c4b543f5869a18b215ecda5222a0fd466f88e10b3e1cc415e85d506e90af66a3839b02920af488a859d0efe041c0c5477f87a21dfc45e89cd215a3fec81e8ea521050fd6470859f057a4c846a383d7073244542ce89c513b627ac3988a19056a0fd41b789d10efe1a8450d477f833e16248d48ca10c6a017c3318e5487eb0fd41e889d287eb1dfc33789cd210642b41fa834f138d1dfe0cf85892352328431a805f0efe3952269c4d311e5238647088e593d6238e0ee897e91c3155446ec97f11b3076c4b5430d9b52408c18648ad840645e414087191c4518ce02f856683d30eac036c1e900da21d42e688ac8bef006c06c8632847717dc11d887491af146435c86fc91a70fbc0f348d18cb6224a467c51519652296049930883f7) (ReplayFast.packedGroup 6 0x26ac2228a090916276c36c88f30d9e134c82f40a580d602940e58f8d1b2a36742858d890ada11fc2d388330fea112412e8c950cb620ec47992a31b3d09768a08f9325d6367c6c88c23091e0e020e5c06b0396097431f84650b1a142c2b6851708fe169c41a873f10661fd44188803119a46a403d8aad0cb623cc22c8d510a822c7609586cf09a92ab66588e2f191123362cf93b48a2f142c2c6856d1abe37b466184711022169c7068833106a46a43fa873f1c61119631f859f083e380c65d865b1bca33cc2328933269a215c03d939884bb167c4378445082e22646e784650b1a142c28b825d0ada11fc2d3883710b620cc8a08c75183224cc41d8dee8a2f142c2c68dcf0b3e21bc2b68ded198637e42388811091e169c70688332352321c2788087155a233469b44658ada380c6f281bb197633cc6f8847f0b1e23f428b8bd4839715b4035859f26723424232847f1952142c2d388311066200c3fa9141163a38840ea8bc1173231f4095865b235201ec22c86cf03952c7699c856d1a12119423f8ca90a16169c41991410f2620c43dc8b1d03aa2f041ef8d7f199e2e648d4865b049a0acc03d8dc704e135fe7c98d7e9a1311140ea8b88999f075463e4ca983aa2ff231fc3e9012218e49aa854d0d0a3a0c31f81c684bb46a46438add010e09749068aad1231226605b8c8e90df0f9470d446583aa301a052cccf195238a4285858d037a15b4035859f07d2076c5ba847f0b4e20c441b91b90f72216c44c8b350256029420fc0b7277902965af844916ea2cac06189330cea2c8c2f08465078a029420f83fb06922cd436c86cf20fe21bc11b489996be0fa40cf8d0911322caa684c93316460f147114899a70a10f42ad88991a120f24711c3fb06ca2c62654c06b1951060605b83e9078a094c7499269245a388c8cd9199030208e45364e3180f638be479864d10ea1ac43104c8f87da323c0e14e2b91820322714c1db1681388e05b8ed1087932a60ed8b6a991f105c0a88b0301912d366c39299191d1fc609581291781147e2c687f0868b11e45a6406b81b22b3c03580d9068a4efc4ff434581b207545f242dfa38227241e9919b05bd036606c834512d50cf632d8d9a81b3036403588eb0b3a0d1404e8d4523461dfc19e851e969f122c87840f186aa0edc16180f1226d24263258b4f089d230e2c78d88868b03642ce938500d503661a280d9149d0d160eb80d915724c7403588c30b2203642b689091f2646a403d8a7915de11fc32d8ca90fea0d12654cf931066169c4778a67088a119a484c0d919f9230e0eb80d9157201ac1f380d90b3e230c67e434591e62b520cacb950cbe301206cc0d9068a075404e89810cb611fc0ca93370ada242441d85a7132a20cc8d487f500f623cc4c64245843e0912624d33513d12e061f5924896f308b41118378894b094c0f840d983be03642524b4f84b60a9a081c1130206291605880b52611134e3268697189221d2115c0b504420aa206cc06b07ce333c342859f1c4207541158e23235201ec2338a4501b22d3c326856d195211fc5f6858f09a503660ea806b199e167c710822b1c46119c52291a900f6321c8d183e7078e067408f80d91d221624383819d0ada23dc2c58ca908fe169c41987f517da23cc32d8b9888cf46a41f3868508ce0de411d8e288457167c0358e2107ce46ec222843126d646a403d822b148a2b7416e825b0b121c1c0ce856d11ee162c5c3847f0b4e20cc3fa8b8111e6196c5bc422b845601aa714c3e70d0a373c97f80b505520a949a9825b0cf9388e2cf806b118a333a710c3e71c3746ec7c9872884570f9c6e7822b02b602d415282a90742096c1a386d30cf9373e1e3934d24ca2c0a6dfc091129136c623f883a9b5f10c459946f98d6e1be23f9c67505661fca6d4c85d0fbd11861ef84609b0b1c244da4bd5a60a169a4aec3bd010623b632d86dc8f0b01ec35b824d05663ac23a0c083089211c418ec6b706391b7623f8da10f324a92035c6dd00d62b3c0ed81d516b22f944ff87850a02167488a8ddd1a460cf46a783f51ba11b7603586dd150e076c0ea8b2b175227143c285010b3a445467d8cc9067a33341fa8cec8dbb01ac4ae874111da0a8404f8aef12d6167419e8adf0f0a2bc42808ad5153219d436e899291db1d04577847f149e164498e895d11da3e4c53c8ad505370acc12683e3089219d414d412394f2154c09148ed8e822bc45778a4f15aa195c23f85910ada029c5e3885f90021fd48b5474180d6257442f859d067a1e143a0809d0a3d1d06150809f0b3a0cf488a87850ada1404476858f08e22f5433a85e10e8220dc9db4bd59c1a2f546fc88bd1a6d217e0ea931d12ba01ac6c28c0712ba3e4c5cc865b235201ec23f893f1b42217c4998bec9b4315b441387fb25e136160ea8c0708fe30246bf8b99024619d45f64d7f9812301c1e392eb0e122fd256ecc870e0e0f1c0ce83e515ba24dc16e495d80d635fc6c28aef15aa19d42c782a1013e17843a0883708fe15b44ae85a69b0b33f46bfc1db03aa2c24150809f16be2dd42c786750bc21d0441b8b5f08e2163c2b693b69a93144c48f4d4583b625fa28fc51f143626f44088a089a6b20445f64d0996ee2d7c4088b2299fb293c66fc1d11465335628e85a6999f07540ed8b0896e7196c5b94ccb8cbe3832659c47108fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c46342719c120c3c6f485a10ce633042bd847308920adc32d808308b2073c3fe87dd0f363bfc1c38c03278a09c46ae46739982196c5b885892352321c8ad92630ce51e7e1ac8b428b4311cc2248cf719820ec432d879f16e215ec04185a108b11e7e32d91a924c601ec6fb92a50ae6303a339c07b01ca34cc6fb8643856e326a181c359060503f607e810b261117f635c86de8bf716248ad92630be7328435586348bd30ad460e443387360e641b78af884a3112c339864f04a2190a187c04912d507e6315911a809301241f88aeb061e06f40f287770e962bbc56784c9099a0be45198a8715e2154c32b83c11846220442d81f900010c3e2198b3114662b3c5778a4f15aa15ec2f48af10cae0f0418788010be6308c44087f9248e01ec4a445f38b2e2a1c0538bc68bd32b542cb847308921e9439d8a870c9a154c053846990be11a2219caef159e17a45788a7915aa15e41df8c2311021fe4219807b0106078451945e98f4a293c53c8add150d10ce6189246861f450468942ff891e0bfa173c59b0fd2114405c88eb005e225211dc65f253230ac44041b987b61a82024cacf157225ac577804915d606e426682e7150e2cc451983b3056a2b54555835324461f6442d823b1a210bbe367907e85cf133488a8a8715ca13341f68abd082e166c0e38151139202bc98491150186097c15a855314ce081417390050502033c39587190b6a41f443d90670bca414c286812c857713c430e418f8b26063a131c8870e1d06e64b581b9157107e623e862b0d3906e65988a33039e293a024c96b15d601240dc84cd03f22adc5428955099a2a14565870d15da0f6c5658a750cbe15e44408797112617cc9a341f995d6012426681b904c62abc53581f914f5098e5678aeb009206e4386866b14f2133415d83b51846220442d87970cae13342c180c3150e0f6c30d85531e7a098a15dc3b5184622043fc86570af20aec5408a230106491a15dc3b5184622043cb86571c1e0bbc44941b995de25ac0dc8ace84e30d4c5a141b9957206e432d8a7883732bc42668a7907620adc54383db0aa60aec1389287013e2af41f681b884e309343cf879d0f262154138893305df020c51542bb950e0f6c0f391a907da01ec1d88a87254a1e4c3ea8857168624cc18741b9876228cc555808306a6032e2fd92a480932bac63a80cb12ce257c4ad894f0af2280444087f9102e1c34618804907ba20b44ab83cd02de01ec9238960819731d457580cb15962abc5378a410cb20adc0e783dd1452160c4168a8f079a237c436816f158e01ec2ba82930d6a3ac42fe824b049a0d4c53f8a5b153e02d414e40cb98ea2bac2f48a1d14ea292c5c58a850b062adc1ee865f076a15e494c887f11021ecc3fc8ad30892032c236845900f606e43c483cd01ca2a5435b835905dd032e3868ab707ba4a64569859710f21dbc2c181990af24a2c27e8a6311ea21b454a8ab105761f8c55386cb05820fac10f8347024a070404f80cb054a2c0c1c98432943b2ae463a870d186229e415b8579140231f444045e992aa0a242bc85e9156e29d45258b8b151a197c2f9c6a124b62a5444083cd0f2e389c0b745e98bd229ac0fcd2991102216c0fc45e98e1a30c42bc83db076a280444088850f2e216c3ee92231c1e17a43868c310b0617cc52145e98bd2073c51545e9946e17a450e45f3833229c4131d2a50be624cc03d826303720f345484c7598ea2b3a654c573089211bc22a4c7595e2293c5778ab914f20f740e78a33235201ec32d82b715aa32a454c88df15be15cc92387f510ae31d2654c3b10cb60adc1ac83f70fb231f642d8c75a59205924aacc7512aa2ada63ac2b5056629aa5eac359074917ee2fd83a497172adc0e78a30897b1c1c0ce8c87097a0b7409c85f695bb0a6c56a4ab187ba066416187e2853711cc2cb829a954315fc262495393920a0247cc39304b2384a285c50b085121b61e68b0b02022c0c0dc47a58e4e1e9240bc2b712a518fe3b182848a6f0c44066450b82ea135630c92af05510c3e550835315610b9e0618553210108ee3158ac2846f177c1d0830e83f324cc55841dba4a620ba0d6c6cf10d9012e052804b03be35f2025c0a500d6374c2c6850b1bb6372423c81db16b22b746a7812b0096237c05f8dd10d9e169c40b92308097029403589ff03b62d640ea8be515ba18fc6558d231a9e0d346e9858d0a16376c6e4847911f246a411d8c8701ca468c09583c70d9e012c96885a71ba214dc9328dcf09aa2304401916710d2014c986862504863152025c6cf076e0d34161812b0a1616344188833106a1ee440187b10e7e1dcc11b84d905ce4c341ef804b035a106c0fc923c91f3377447c856f1ad12b762228c548f1b16248d48f9302aa105c44c808715ba4834038878d12310ffe1e183fe911734fc20d8d3a82ab105c44580af084a22544fa8391011a2c0c0aa9092955b1e5c13948f386a208da28bcba5056e2e2a269c27f1f421c92245c3df06450e06238838088cb174470a438188fe378a12ec4712161072e05b9385082e10f42a6855902a2306c3c640a583be02944f580a500d63514508850b0b1a15b42cf93230b4e20c40e589d111be283c297848f1412122c2248f151e261f2a0e5ca110b1a142c2b693230b4e20d439f883322821fd450c859f0fbe0d6c50d91a900f6) (ReplayFast.packedGroup 6 0x7745ba8b3503f22dac36c86cf01862d7c3c6c675225d07e60718b750a8a351c0618b5f07320e3c33a8291169618dc0fc478b8a1214545b0477599761b3c64447539ba61b3c6a746dd8ea61b747c987c88dbb1b743a9477188e2169a3a9c04b03ba28cc46f8acf15aa2bc42908ade8e6f163c5af47358b1a207236ec1dd009601ac5678a7914662bbc57283b111be196c8d48adf00f613fc36e471d9bde19d470640e3a2b630d4046808701c5042e2a2810b0dab05240c6408b81162712362c04b150d19fe367863c81172744045862d1692238a2f4c5091421024e28e85151b65022e47180930bd2022c1b789aa812717a48ad854d229e024c50d463f856226d22f4c5e903be237c4b089630a42257a2f4c1df12d1024e4de89db14a227fa045c107186a024c04582870315178e6b48a008b3b0b0c1ef92332471137635b86f710d221ac40191412581134e1f19106897b0f8476f91f4861b28fc35d80f3193105060a0916c860315d417f426f84de1f52166c011001a059a026c04d23f204f2150c00f0f4d01b606b9244809301b418084d3054201240b49161059a31b2167c08f198d0b367c983d304060dac456830d011e0fcc16682ce87e70dac57c839b22750b3e08d8ad90d7e22b43a989c9059e17641148988867330ec2f48c68854301b415084d304a6067c1f980b7067210f48cd81ef1e8d0a866998049097a01b41808f9302d20f4c3838e0916e203b48f6819f07d245842ce80c30f2a0a844a381c71d0602bc0a98a1713920814140871d0926137408e8df70a363eea25ec049097a01b47c980c30db205a47048b711aba37fc3ca80ed1e4204ac7e68ff709ab219436244bd860201b41e984bc89a701b47c991ed009111ae68b863e88d309542b343019b32012426a846a84ef123c3f2877084e30644180818c83ef052c0a089c8818b17248cc8e1480930124062806d03ee4e9c63640c58cfe012403681f7018a0db48c58403086631b2062c06d180611a4044807b1f262dc46ec857b246e38246ae92a707a634cc1dc82c3069e09c46fb858504ee1c946f485e30daa33dc3ca80c3014e4be44638dff1002149c3b484d3035e394c0728e5901891b561298d151e6109de03683d304ee136a234c06d0daa11a4941837118d91b561b68403115a31b2234c06d205a0f4c234825307ce345449e827d0b9e004439a81f523364eea234c06d19ee3e4c5b8864d1bb215ec7048de90bc61e5422480a708e611a235ec6e52422235a33fc06d00921b541e991271b3115166d284b71181038e143854f0a9a071c0e283990166230456280e289ab3e4c03644179b6e051c20b83631125119e39b88630d79102e29384930ea90c5e26a842c84f700bc04d424b8a5a4552055c8f516e101b670480ab04960f240368d1518d9092e636806d01560f241b889f1231a0fec1eb824b16924a9c6608c0319ee35745b882b3049a0ef406187951bd2178c8228ed9014e1f3413d83170381092e05583c900da0dc44f880c30f2a33046998cf71aba0acc1a7904480e31e2c35e406d815601c403683e9227631b2078c77514c101c605587fb00da39ac636406d998201c420f8aeb23da34cc38380ab079201c41f3819d190e19fc03683ab0496039492a834915d637641db8c031aba48dc16184671bee15cc078851b0d721ed42a288130a86102a3bacb85039a2c5233fc0ab079212f64f88c6c80e3330405587fb097a01c405587fb07d20f244a244bd8f1a33dc5b88dd90f3237a2038ccc101560f244f88795018601c467b82b3049a1dd476c8d331aba2dc46ec8de9076e0b0c2bd80830cb611cc33f407181560f243fd83e913e2030c0cf8aeb0e0e321c8d4806d010e0eac906807110ea12f409c89f50166459c0298cf702fe3dea3fdcc03198233dc6f4829b1bb11e6632d88b90af6020c3cc87fb248d22e61de8c4291370acc98047959cf233da055c0ab1b311b561f881f68c6b0f3c74d45ef8c3a27cc37244bf8a1a226a055cdd907e207dc055846b83b22dc2055c3f10e6207dc055894f194218d433692ef0c6a0fc40b48aa5180611ac64384bf0daa42bc84d8511117102ae6608e090cb60fc4398894f03ee0d740ec8b71056e1c1c0ce83d5194218d464391a90d6217bc072807b0cd2032c3ca85d70c9202ac5d18b81176502ae1f681550155032e1d880ca929f0fc40e981f6926717bc322866884270f542c492c304251d564948da489a71ec43aa824b09a523d60e78c02910f1ec44434893815e03f40c548878faa0e9243dc369165907de0fb8dd883ff149c0c64079812223040ff814500f1215e1e886ad012206cc06480fb1489215608281b4902f12840c547e98112228c0c845f38e6217ca0fbc1f71b311dae46391d310811b961dc914a84e30ee43e186b90ed507de18782710fd2382c704881703ee300c252c43d016e04fc0a289c9019107de12983b5184621fc3d988550bba357437283b525d60c942528df71a6607dc35d82e986960ba242ac8470dc9177610f903315820da42ee48179c16382467b8e0f1bd11fa6138866b1bae38243978cc10ce70adc83d42df80f630d2138ce09061e09c433987e9180610f41f780b7027e051416f47e99f261b960e78b708bbb02d405885dd261119ce67b82b50e6237a406186e489a70f4c26945fd81e617f22d0c597070f)) (q (ReplayFast.packedGroup 6 0x29414e823b03a90a7628381648477036460382d7260e1d4406c823b01b22f9211dc95d1611075616b81bf260e022a0dfcb9901b307540df80d911be075c6cf8c951afa35944088d8883ab256c06cc1bf0ba6237c0ea81bd05ae167c11d82df053a01ac52a852f0f46036214ec3e706c20f3c1ff423b91be201416b859f053a1d441b683c303a208ec4ff45d383aa074451981bf0f310a761b683cf080506fe0df81d703aa0a745a48ab8853b256c0dfc1d5037a0b5c2cf829d05be39ac185858911be174c21888ad10da058436c8a550a5e02d452f92671fd606fc7c845d3853a4c6a185c1d519bd0a762cf836d053a0c2c16b93070ea22d242e9430b83aa07440de859f0616288421888ad11be058436c8a6914e6233c2978778861707445a48b22853b0c2c1cc936e840f0dbc165821f20663a3410393090162096414e4981a3e248024bac9f91955205e1b1881692db45046ce93791b3d233e28488ce92d32fc427f8bf892671cb484d4635805e43421e7cef70e590a461e787310c6a24cc38f40bb817202ec148496788fe2bba4b1c59f1189257e32b92468443088402c49478ae215b451448cb886a42f2453c4c70db2499c2cf852f14aa44423f9ce670fe61a3434890f88fe7440c34b90fa8637094c1e5831a85bf029404582de8bc711fc2f142df809633f402582df11be293c2638a550b3e14bc21887a382c21b645558779826a25b22d1c04b149d0b7e527827383ae2ae206cc273128d029606c80a51046022c5fe81d503a2284416f85a3064a2daa2d1c3c315c228b446f8f9315ae2b243848ae285bf2ff40ea82df0f322ff40ea81d105be2d245b542df94e62b84564829b15a109ce0ea8ae481b30294411808b01b20b7a11dc3e3033225fc4de8107186a093403d823a81b303641b6859f1866168c0e8827301b20db43bc83c30f46100c1fd843316311e8e2d181d104e603641b6877916ea074459181d105362d7a139c5a303a203641e1897f16920bdc61a807b143207444bf809d0f4609cc6c247a3813a26ec14d8a068b47168c3cc80d88b47265c06c836d0786168c20183fb08662e222d1c0d906da15843bc8b09180e2e645fa851512b908ee50d8c810e020efc32f823a85bf029441185a300d607445ac836d16921de416f45d383a211d61f1859116ea2d945af8515014e174c23c867508e91df60e8897e85bf27ec4fe897513660b7c1394779820e1e8c61a45a381162f9225bcc0717321fcc5f6440597da19d460342938a2a2fc2139c24d0566229c9bc423b90f222043048797058238ec13940a58526208c0458405096e02940eb8a1103ba2c041928b49186a2e4c11d8bfa814b02940eb8a46896f022c1498405096e2f2c50885a31b26074459d8325060a32446c588111b01168e5a481d1167512de0528ab2880b0a4c0458bdd03ae35d211dc07b04750a4e14981d70526101446f895e880b0a4c2c8808b03a22d0403583cd020e06cc202877913020f34035810703662d2425b85a311122c0c27e814d02ca062c23d836f107630322d1c07b1362278c624865f0a2a220c2d18da08ef30f340358107036612dc4ef8b03029a062c1b78c36880b0f340358107036601ec5a489e91af6363c192816508f6101441987f5228232a45a642939196208c045829311be2552149c1dd12ce258c98b829312d21df2149c06b079a041c0d982930ef22606048809c8ef30f3408381b300f60f6c25b8981160605340c5834906de186c5bd8779172126064c1898f20062602149c3cd020e06cc25b8bdb13160a4c1928b03110a2e3c0a687dd03160d241d2496995fe148457e49679812258e456895492bf07445a0495b83a2075c5a049578a3a35b24aac1dd1611253e2b8856b15fd251e0258a46928b32cc5aa493d83ae2c22489c04b156523d623f8b1a9197022c5e948ad969201aa449c893056a0ac45ca4893979e0acc5c648238ea2332240bc107102e30d23a8c6c501161d445d481d110460bdc5954823938a2ea40e88b2b100b0db42cf88050a5a4cb2402c36d020e4d543d1c18b010e023445147998b3e4cfa3a8c7510d8a022c3cc81d703ba2bd41828ba1173a14845cf47999736074459289bf11be0c944898cd118ee204466947518d8a022c67d8ba903a22d24595429181fa064a045c08b05221d446648e9f19b91e3639491a68ea30a4436245d38566232a2e3c5d31eb10a4614885c70ea21e3464293a7185d1e366938d370fe634e41e4918d185d1d4614887988d5f1b3c68041f58d5e07d22e3c2910116343a2a2c7510b8d11d640287a28523022c23a88231d3e105c6a1859f1b120a4436c8d950d9e1cc46ce80c30f190a462a28d4707320e3c1488c3e90c714246b3482388ea022c74f89ea903b1b3c4ed4805904e201489e85a690274b445ad4475811611d2400c04b146511d63fd804b08e91fee0258ab88fcb1b3c6a847a78cea36222a8c04b12d511d61f4913b14cd07e62c7847519a9077e0778a0e811707e404583f10b3e1cc40ef81dd1a4e154459980790bf519fe1a9867e83bf07e40ef8a988f33012c54c45518aa2163c5998d231a5e34e403c8471190a20ec2838d1a8aa31fdc5994079904618e435680fb0aa201e20fcc08b03f2077436280e316551b7620d90c483f307e4045434599660d120fcc3f10b3e1b7407184170e62) (ReplayFast.packedGroup 6 0x22e222ec075077b02ec0ee8321911e09762058b6a80eb11742cf8075198a325420f832080eb11742ad858904ba020c04582c3077a15c40cb8313098e1b642c68075064233ec6f783df049a11c41a785090d9e169c24388308643022c22e855b0ae2065c18984c70db20f248c680c308f204fa03ac2c30b1a24546c48cdd069e1424367847108920f7c12685a7106220cc41a87b9100618243fa873f0642150c38184590df6085c268841b00e90976045845d0ab615c40cb8313098e1b646ee8d7d19ce0f243a98509231a376c061825d1b9116262cf841e8ab702ec4478b410a12156a22ec1dd07e2163418980bb111e02945ac8b330ada1424367845d0ada10f40928b5f105e11c4290cbc30f7d130e04593bf1a5d121e3048eed06e231ca23cc5090d9e3164638825d87be0b0c2c684790cea169c7a78833246630620f4c1dd16d506b666e855519e504fe66e83c9231a308205dc0bb027e283a05dc13f035a097409f80bb1422163427f81e90116121c9918344890f02ec09f8a11190e03940f4808b09fe0d2e2c6856b26460b9629085a683d313fc2c680a5264607a41728345923e286a172c0a5190a349c69188111a7107a61f7819f0e0e321c2c48a5907aa384c12c81e8835b04fc05d81ad142236949c491150986022c1f882e5143506b61f8856b027e02ec2c684ff035a4c8c2d38833228223fc27f856b0b1a4c8c2d3883309e2321c072939285cb27142b2915d13b509762aa89ea835b02944e8413f827e097405d87f705c904fe1a5825d01761fdc954813f197638146f288111ba504fe09f808b068a121c6c48def035a4ebc6a84487827e022c45e8d9f078e463463943459afa32ac6ee8dc9035a4ebc1a2434b84ba02ec09f808b0fee321c8d191a901ca03ec04388c1050e459c2b58d951afa17a46c4425d81761fdc12e858b1bf632e46f08dd12552204212ec0bb027e022c3fb825d119e162c1a58cb084bb097405d813f01161fdc2c5851f25520ac41ed856b0bfe121c3508dee890f15ac24345ff8d4237722f4c8e10a4317fc9c9425d817604fc3fb858b04ba33a4672852119e109766758ce704ba33ea2c5c3f101761566052859f0be50d2e66288bd19550d166a788111ac10bee12682b1075e0d2c44383a50dbe1f5435887931cc221d209fd385087a02dc2a68559028a04fc5818c1b10aa4c2217ac6b905e90a461ed8b2a817702ec50780bb129a162c1a288e50aaa28442c6848f05f6022c07980190bd205ac48e82908bd323942aa8a11011617a42c6829108e2038c4eb45e981c6275217dc0bb0b1623942aa8a11091e0d1405289d101e6006450d80bb05f623922c5c0bb12fd0aee28481ac817702ec15d81dd0b16178e6c885551be1162e15d81dd0176131c172cdd11b2232e49548de1102237ec1e4918d18c10aee5b280bb929a02ec0ee858b05760b942aa851f1976374c6f287c508e21da441992a90b4d0b962aa80a51a5d0a4627f829085770b9427f85550a3e0aec41988430b4d0b9627f85550a3e022c21e80b7278a0494066846d0b4e20c440182e5014a1aba2c5c0a51afa325468787c5118636243b48471106635942d340bb817615545b584ff0ab72d645918b5f10222ddc1e4918d16310ffe3678b34817725341ff80bb222a2dac8a7858b014a2ccc27f852d96b22c8c5a08b5f1656121e23885a7107a1f745ea40bb929a0ffc39b80a51666145405d445d8b1a02ee5ac8b23166a2d045af8b2b069611c405d83a487ff4e2405b8b6b0e6e253427f80cd019211b403d85a710661fd45ac8b5f19522d2a1a2c4ff1422155447242fb879234544d542f5869e47d20d6c34f03590a462d382bb106500a627f802884570ac435041cb89fe247a071c2c3069e17ba05dc45d0b4d029605285710ad615b405d804b1452237c56340d986da495205dc0a50ad2456c2b68c9c814b029406c80bb0efd036605d806b00960b5c16f80a501b2167c0718a3d146e292c523893f148221f415b847f0b1a169c32d883b106e293451a885b0b121a7c43686710455038e05d82d705be029407181cb00961e3c55c40e38b3e029439880bb00d6012c07188df114e2b92071c59f014a1cc405d806b052220e43e489130a12038a148c7c91b2a38a445341bf868a2512071c51f1512169c419896d07fd02ee05d82d7037e022c9c2855b0a9a155c05b80e307de351c0cf80a5052213f424381dd0f16043c8a884c505ea0bec1d5825904f60322243c2d701160fbc6a3886287ff32540ee8b2285230b5c0df808b01760fbc6a393850a9a147c05b80e3014a167c148852d07fe121c2e9cd7d03ba2d621ffcc9503ba0ffc58f452d9b3e07745bb4487902236c46f643ff83ba178c59041bf81b202ec1ff88df090e06fa25bcc0517a2196c339448789fa22245f741bf837e0ffc5a480d918122f9406c8d3487ff036405283cf92aa2f4a0eac2cd2676476c04d40bb879e456c2a68b49014a0b5c0ea808b07de351c05d8e510bd2167c39683ff2646438a1ffc59f090d02ee1e788df05ae0754045915b0a9a0fbc8a48d470b3e14b405d43cf91ca029616b80a505be39ac14ec04b14cd075606c8996814b0f0c16b836d03aa029211dc7290899029606c80a505ae4c1c25b8750814b0db41e182d7014a075692a808a814b029406c8b491811029674f82d7260e))) (q (q (ReplayFast.packedGroup 6 0x24c17b80a5079227c492a85f906790e0605d81d100fe024c17b8b1886471474240858d13da0c7205dc0bb00fe167c11d8322868b1ca452e40bb80ea02ec603433d8492090430a91cf009e318a05dc0bb012601fc1e48381076e0bdc03a859f16122ea40cb824d05660c8c1b889f126de2f041eb834f05863b043ab879711722f92191c075171102ee03f83c900ea34545c44093812602ec65c41f988f6059205dc1f9014a19bc05d80930b3e1ae4335872912ea44a20fcc1f9235201ec64380e5012632ac22f8ca28177024c05d41f983f207440498b2283f311e4049c09303f2283a172c56b0b1a0b92174c36703210ab62028ba883f3024c4fb80930a2a01d405282ad05d207e42c884e9068907e62b589cf139a4cf4441882703f2272a156c2ad0126321c07291a900f6117c4ff42e9930a26544d0898c855b024c03a877d132d02fe05f82299ec209a47ae40bfa03a3dbc8324093812602fc03f80750b3e1ca42268b890b2231cc6388db118a902fe174859100fe02941568213190e46a4072807b045202fc62a8b53064637e422f8dc08647169c41987f50cb6115a114d1a9190e2f5c1b88241049208a420442ad85d20744174807f07922c6468a82ac85d301fc1e48075014a0c8c64391a91772039403d8be509fe2fc459e82e8864701d403f83c9064627c45c44323814a01d44a78bb917ea2f041a782c31612301c37287b5104e0e0c5f6431f9bf612f46b042e9876e15b432d847f11da169c41987f509e211642a0831f174234545c142ad88ea2caa03fc07f192a01fc19182ad13be0ba44f4833d0b4a114c084900100f61e42229c51513c50cf603f82ad05d227a44ef881113c10ba603f82ad064646a403a9263190e277c4f180e500f6117c0b242ad80fe0c8c03a82ad067a0ba40b2845309063592229d29911021fe444188270cbe145c23d883b1b42164403d8c7b17910ba619e82ad00fe01d4174816510c6267a19ec2ad00fe01d405281651a0a26846b842ad80ea01fc22d8bd10b220ab42b6833d064602942cf816512ae11ec2d388330fea13c42298d8f09070424800808d0905114e686849d0d7219bc24f854108aa114c135872d0bf240a222dc2ad00fe0c8c03a9263190e46a4072807b08b60592156c07f064601d40528bc51a0a35ec2c883b70426498c64391a9264a35cc6b280e517ae1ae461b82ad1a7a0d3c16182eb0f6a209c54485a6897b1ae41a784bc867b029403a832300fe0cf40b28d9f24c6321c8d480e500f6116e22f8d90867b2f146828d7b1aea084c9318c8723524c946b980e517ae4e4c40587b907c234f41568c3683ff11ec0ff42e98b1a16445e541ff8a0e20ea0a6c65f067901fe0eb847903ae01d403f899681d7053c8aa407f83ae0c8c0758075070201fc0a681ff05d205944d08be685d301d4268854300fd05360528075064603ac2688513070201fc94c88850fba220c41388810ff221fc3d9865f0762050c0a7814d160631ec337845b17761adc1ec82c3096e0ba43f182651c65150e94c8883104e22043fc865f08b7145c0b2407f8702144c19184d101d601d422d81ff261e2fcc0b2923508f623542b6807f019107fe08481fe88b701d428988d507020c8c268856d01d6050c0a68b0318f62fcc98780cf02ca0324236807f813e2fac22488e1106220cc8dc87f509e2116c4c9860500fd14b662292988a2f11ec2b688e70a7e114a289c1d70646321c8d4807b01ca498c268807517ea13fe5ec845f8ada11ec289845f1066169c29f853d1255117e3fa84f108bd13460eb807517c9129e25384b6898744d43cf44b787b24b72254c6591bb903ae0eb832300ea167c07592630e5e19ac2548c07056e196483d44a9896e2f8a075c1d700ea130c47480eb1106209c25444c38ab20c8a254c4c309522fd2261c8e917c225a41de8be889534ce447a85a709fe2ff2122c3690489124635d8a3f245212a220eca45019103ae603937918110206293918480ff112435c8ca908321074229849f010201fc075873d0ca6197424888248457066409a822a890f0f8476f831c88f301d45cc4471a63e21621c0c0750701117644985168707163c1c143bd8b1e1dc21c0c0a517710c8e03a8323168207445e9432383ae0f3a0acc92902b102ee0528c8480eb0c8c03a80bb24c6139417b859f0e5e19ac9918b4e864701d447283e916fe0c861b889aa863b0d3c36784be8523112418e422b87be0b0c2c6834f0a121b3c2ce83230a86176a0f4d14d0fa501d605d840b03d201d41c083bd00eb07a403a80bb014a11e4045822b0b1a15bc148847108ba0c846c442919a9e11746be422b83ba02ec03a8479011615bc447855b16562c8c148822a88f307a403a80a5278a11c62c6856f1a0235446a7832188e24ec20f4c1e900ea02ec205888f014a2dac2618cbb1ba61d046f241e980ea07a415d808a83d302dc03a80a5019a11b40f4832105763212190c58d0a1220ea0f4c2bb1a4501d605d840b00ea0c840f483819ab211746ca41e98176223c20581e9064301d405d859f0642107c1c0845d1a9e3224666850912ba357a22ec36716590e0605d80750702350c43d8c3e87030774190c58d00ea02ec44780a516b22ccc59a855b0ada4f1428483f10a5901d603a80bb0816167c190845d1976374c20f81bb1c060e040d688fd1dae) (ReplayFast.packedGroup 6 0xa616e8079045601d404e8a1123921ab40fc828f01160b7c0728029120a15bc03c8075013a024a16fc2ed26a907e603c89ff03f201e44ff8075239201e4507822b00ea01e404e90b114210b7603c89ea8577014402a9166853b0e3c0e3428f915e01d2115c22b014a286c4bf89eb2646154464380e5098e0bdc5a492a9141e0b944e8422b814a08ac5084273856e26f2125c10706c62602035c55500d5089663881cb8cea31620a5c58d039505061b48141114a052c112422b80d6027403a409381262842105c379080507fe1ff8b6a836b1b2410581b48387073c5fa41bf8d9e350a0dcc42b103601440e141ad850e07120c0c42b0247014406440a580f201ac0258ae50b3e0294394807900960604091830b26fa0b7c54c812300f2012c2cf80a50e5206049be8acf078e06b44f8804b070616445328967276106b603c804b0246029416f806b035a4bac54381b905762aaa0dccaa9045629da0d6d2670db2167c3378a550a5e0c7c35b910c814b01e4035804b15ca0604091804b00f20c2c7c980a5035a11145678a9915de2aac2b6847f08f506b603c829c830301e402582730247048c0d681b9049601e403581bf270a10f444c854d030221948bb80a524e106fe03c83e905be23341e38707190e3e4c16e8937067a192448c41b980f2012c52781ad0b3e06e420f808a8373167c20f81be835b092c091807900d606e49c280b7087a15340d68c8f0c7221940529271190e07fa0dcc123035a01e416f804b03720a3c035804b0b3e2954297872d0cde443c35b8af0851f01e416f859f1f2617ca091c079024616242d1412380f2168c03c804b0372048c1478dcf1142167c2424293a4ce2b92147c123037f01e40258409037e012c1f4806b0b3e0f249b783490d8a0a3c572804b0aa601ac39a859f159e2b5428483bd104e20c43df91b90bc2212404f89f122ce2aac93381250586122a147c04b15dd048e03c81ad25d60a3c0258409159e2bbc543812315e10a3e03c92eb0ff60554035804b2352321c03d80e5051e2a0c53982fb15450a3e03c815505be01ac025859f0e620ddc48792671b59092e03c85a283ff01e40258af1159e01e4025806b14f22b940ff8ac2845f065c2ce41bf87ae01ac025873500d6012c57293b115e106e616f808b147506b603c804b035a077455c41ad80f220020abc25307d607bc2e780b1016a2814195413f835a2ea205dc3750325024e2c693b080f301e403a8093078a05948c68c4c8127055c03cc07900ea167c05d84a501260f149899307068a07446038bc1037e2ee205dc09300f2167c05d813f0e5211340e88b88827f024c05d8079027e12040e881b8837f07445f2862b090214742b883b9069e0b0c19186bd17fa2fd42938493037e1ac437e886b10e21ec43fa882705d6169c0d3853f08a906fe2c28941098906e603a93131782167c06182ad17120dc48c7844d08662ee424289b8827f01e40e88c068177147403a809326260f141f880790ae2167c2aa83e922c24634061851f0db24dbc394822f0c6e0d2409f8c71090218ac2d388350e7e1bf435884852092439c14790308127210c2cf873100f215c40d2807503ba07441e78d9d012618ac05d8d43069e0b0c19186bd1b2a102c2f140bb8176121431b90ea82af01e40ee8d6e817744540a3887b049500761b1801c80f302ec03c80750b3e055c394844d23760e6c4234157817601e42cf8729089a2c6205dc0751f262dd40ab80bb00ea01e47c981bf01864c4c2cf8b2b166a2d7c1a7867516320dc4242908a82af01d403c8f931666462c1cc83f3163102ee03c8075078a34547c98b1880f301d403c80bb1f2618e41928857239215a40dc829302ae16441798d8d1b3635e451f8883104e239c6b542f38b2201d47c9832510ae472431c8569052611d423f847905e6210443c88832372209c1c388f10b4d0bce23f85911b0e363c179838688f311fc66d8657108222043fc916b19a511d62c88d7b1ae611e46b1415780f201d405d8f9323920f440dc8bd1178a055c5e742939a0a2eac6868d0b1046341c32b859108fe217c1c341b9817601d404883d1036603948e48857064a3e4c03c81d7090606e46028bf1052611d20dcc0751f260c9442b91c907a2120c0eb86390ad2124424f8c09056a06e224fcba10e122e9a248cbe3173a2a5c15a86a08907075c5d68bb5176e208c7078bae88f71644284852107c109761da91e281772d0449e8079817601d403c8b40817701d403c8b7500ea129403c80c3037e024c2cf85d30e6202ec23d825d00ea01e439b84a510261bcc59540bb8ada01d403c873725be01d403c8737094a024c41880bb237236dc04f8b5f118e2caa23dc0bb222a2daa23cc4811a9111d62ba849083ff16340ff446b8a222c72186c3b90619117e91a846a87e70fcc9c840f1943e03c222dc57523f5115e598886e877b15b41de4453875e12da110c0b504410c0e1d7830288131384187440591de2afa18dc08f06350f5e0258946870724d418742df85ae0b7a0fac0e103e9012e0b4804a8703068447b433d834217da11dcb2b0cea2d7a05dc83d0fba2d041d78b2b166a0ad425b4093894a022a03fc41b1a3d01d605d807500fe07445cc407f817601fc04982f7164502ee05d81d100fe08ec04982f712fd08ee03f859f070208ec1c0807f06e2)) (q (ReplayFast.packedGroup 6 0x18742bb85ef0892202c1c5818e85a72cac163c1cf1751070e18187d50fb213c442d81c316be101c5a541c38c3a070a157cc07039e2dd2147c02900920e3451c84a50db210ac147852b05320abc6f28db919e60b162038e1906050abe06182af199a338c14a8cea855f0ad418187d90fae216c39f82af1a96101c6a842af8d9e0c74925907e8533380c6e08d5f1bda0a5636784a2851f0ebc0f782731be22dac6ac8cf301e61ae415a84a684e709cc59a8b2b16ca0ad409c427384e60c0c66680e319d909ce3ea87d709e21cfc30e8d55063a36ca0f7ce031abe37e40718b7482af07bc05a884b02ad09b65f881cf16c5092e64280290092092c1c68a3904da14ac65d8b231912038c65c426d885632c465d86d919461dd4251424b9732073c5914189809628446d281891a8d09161228bb10d6a2eda122c6b7129508b611689c710124274375911c845b1ac4422880921fe1bc484f422b9c8218d463d4213805236f206cc0d918be1adc61340d98d6a1ae461640bd8096284403a858309124c2a03cc0292349012e05e83cd0096036403c40a58fb60fda03cc213017a325c1e6824b00f20292109cb49017b02f44e841418aea14b205ec0bd05ee012c03a821312a2039417c814104560eec35b80191aaa2fd4161834f0f5e0f82115c31f1811084e17b87270e764d147f386aa8283254407283c71a2a0bdc6708c730032318205ec07504261c3439588b3045a02f411586cf1782357c2c183dd02821e0c6aa91c9191108b605e81bf045701d426380bd0db2084c386872b0d6e44c4337852b09f619dc8884213817a01d450d804b11a6265c93189db097a283a0a0c3dd06b219fc00c917b1abe039415b913307a226ba09cc2f5168a114a05ec141009601d405e81390e1a19bc3958a3906b21adc85683691712286403a804b017a04e435b814107ba0d64115867b137905060258075017a04e4386866f0e5624346ce858302821c3464a86590cd644a20a0c3d12266039400c8d90817b0fac51c858324c614ac0db8c7b0e560e4c2dd8557252a17d4361919b017904e609c8075147205046048213048a2e220a0c04b1472131c3908141171104e650c8a0f027208ac1ee8359075e1ae4281827307ee1f5c39f8b370dfa1b2c312862b045a1cac3378c7306d24e92116c07504260914626422b809601d42638721028226aa09cc13924c6367a09ccd9104561ae42818d9f235201d41098245190e03ec1ea870700960fac2c184c7033a384447c8e130bf63094152832905a601cc36d822d0936159c14c85ab138e04e433e42458096087c1ea83eb0b06384447c82af23324854122422b80ea012c39084c7187e05061f591d1200e05020fdc59503321c0418041f98052382a0eec02918d9076e0148c02833700a4660414583b6114a099cd2b0cfe3402025c075192e012c4e840a58052284a03cc8df0052279403c8a0a813b00a46994079805219fc4ec404b814a01e403a804b028a04246764079814a0274099804b00f201d451c814501ca042431f819a83af4d2c32c865719490296025807500f202940a241ada2a6071c0c4c38f1c2105162c1859b0f1222dc8994133809601e403a858305f228e42cd870d05ae0f4419391c90d5a44cc00a8145035a013c02881330312283a0cdc3bb0d6e129c6aa4189903a0d6431e4133898e1b64337890d037e40ec7fc90d9099644340c4888b063242aa060c0291ab9029e32d80ca80f3271404e807914350276025807505f227aa025c0a7009602745498583018247241f885650096027454986a10af227fa060c35907e2283c00c917b01ca246c2b240a780522644014804b013a38b4060819907761c044e0889d0d6e0d6450180a7239231ec4db807b049a0ac41d286a1105a1f4c3ea85390ca21dbc3ce86090f261ec40cd84d3250e0b1c162826d026619e40fd40c180520b5c386866f05b227045058359097a27644d380c114060da47c341d180523c920a5c6590cae3232052c0e5003102764e2809d009602944a880e505ee006450740a5813a012c1dd89e7014a278c8e48c7b0aca26c403d824d25121e1a052c57513ce160c3ef8019110203943cb8789226601ec1e88565136209344294019891e140c00c409d805227944c882f7141612f44ec83e52746269a045c02919ed012e50d89c5009601e650c9263141e0d6418186b90a061f5c39f86fd0c5627da025c04b0116027417b80c10b26302467d8ddd1c1a37ec4ee80c303321c7403c409d80ea1c9c22689aa8117367c931808a812700a46cc408b8182164c5e98cdd1b2235f46ce89dd018606643d38079891e15cc22488c71ca61e02025c04b1b1237bc17b82d7052a01d60148a1480d700a46c1404b809647246f0404b9b124ebc5f684bd1aa100a605280290c5a012c014807911c5012e025802900f201d40eb88af132d012e035804b011600a403c8075013a28440ee897f2392283c991814a80d7012c045802900f201d404e8a1103ba286c4bf8c87239203944f7834b141d012e01480790ffd00a6014804b014a2362025c02905ba01d402593a700f226aa025c07903a2265a014c0290096029446e404b845601ac025870d12c5012e0258029157101ae0528a09125e024c052822b005207e40358a1112064ecc04541f9814a4c72049c0a513d500a6014807912fd) (q (ReplayFast.packedGroup 6 0xe3451c84cd0a56102c21586d9199a33ac14a8cf2870f1334671406983a228e42668387199a1fb443583530a3218ac03488d719e608a46644387899a45049cd8cfb09e21fd43d8847d147215ec2668581199a33ac654916b0bfa193466493310d62069c20c42298a52042a0d0c38700920e620cac62b10ed03664ba80d90cb612a206ccccb1bb5035658f865916ad02665cb8b8f0cb22f8a028c19517c1013e5908b7316a900d60d08035148a02d406a4035813200d402b864d009e1cec2728056809f06740cf8758806b0e5402b864d009e13d41b8836d074e18dc25e8ecd006a09fc74b8267063d013e1d383e7009e4d7c0cf816509ea0dc41ca836d074e00d4283800d016a03640288a110f52015c13e850d0452266206cc00d072a14a429592bb100e307c06c8a111e0a106c62c45078342068c283404f8342068c027850781aa4c2227ac3e7072a0fea028c1a10aba158c0d193091146014427a434d869a0b0c35d8db489ff217438744e982ee3ea217cc2f909d201d227dc17d214513a691782f909c3012439444d389a20f3a083c04b020e28440a7818a89a30d74049431d863a0c7c15b82fa89230b5c21981cf0921080649c893b0d261a6c889412d9392345c140408580520ed48ec403d8872009401e85e5010a04b43a4874723de1a0c10080d10b3a18ea014c0291c59132e0149068898700a43ca433980520ce2024c02900910c3e014830e807f00a401f44bd8052311a16cc02905b112de0148dd6894f00a45d144a5805233d224fc0291c0d12460148b6e891700a46e2448780523532241c0291ab512060148dca88ff00a46a9447b805237da0f1c02903c5079601481e488f300a45ef447580522ef222ac0291765114e0148bcc887b00a45ff44338052365a204c0291aed0ffe0148c7e87e700a468e43e1805234a21ebc0291a610f3e0148aea877b00a457343b980522ba21ccc029136d0e1e0148cbe870700a4656434b8052329a1a2c02919790cf60148cb4865700a45304325805230a2191c02918390c7e0148c12863b00a461d4319805231aa185c029165d0c0e0148c5a860300a462742fb805231a217ac0291bcd0bce0148cd685db00a46ea42e580522db216fc0291be50b760148d2485af00a460042d380523822168c0291bb10b1e63d81090a5612840c642af9286467a147d1f1048502568f880948507466c0a786da812b02548e88e17050109e659f81d3160909ce014830f04bf27ac0e9899683df1cac4a88728812b02541e891d123e2385c5364095a3a2025413c821f04864d4c55a41d18052076418741339b3e074c0ec8b06812b4744560821f04a60fac04a80b51096272416883ab23321f849ce4095812a46fc92f8283040a1f842f3824281c7094c8fb91868157106c23b90b6815303ec1c68b0280ff166c55e8a2501e901a623b807e80c30e3c93940398b062c2a011c02901c6008c01c80491a5a2d9c6fe835922fe21e444287b90fba073c1d28bf719de4f1421e8d5703a24a1201cc023026613346978cf31c0636e41628de4804700a40e1804901c6097c39680ab037a02741ac81ef05124f1421e80b703a21b647cb80c9215e00e40c3818322223f44286802300c21d1c3ae80a900d209ea0f7c02906b201247058cf70c3637620e1c133099a28e407186d9038607bc13984cd14723e043cf87d70e7e1f6442d82b70b3622ec23682af058e196c1478e4f1b550b1e6a7831d1b4d0abe1ac83ff097e2d2a0f7ca3903de28e41c6852b08560a620e1c13314721b64266838d1a6e10ac0e1424b8d6e15f430b413381c60abc099824b039e2fb45f2828f856e0ec42bd84730106196c22484590ffa1f743cd84c284970adc58483dd0f3e1f6442d8b5f16b211cc32d8e4f1695055e36c84a282670b1c59940e38052038c6ff80e302ae3814099828f01c60b4c2668a39111a092c2be86a1056a33ca125cb27056a1a842bc8b5081c700a40ab824b1c16092c099815705ae28e42cd8b770e561c6c07142d78496055c16f824b02ae2dda125c029051e04cc12580ab051645fc44287dd060633042528cf6815700a4055428b80522dc2125c701051e04cc0ab872b0496065c8bf887910fe221440787dd0c3a0c0c0e782d71472133427d828a85af2fd45d4852b17da2f64285850d0db9092e0ab872b05ae28e427d824a85af2c8c0ab828f0e5604cc584859505ba14ac5af8b5916960b5c286841b1656142c86242dd96120f741ac8b6505ba45ec15a8b2a851f380c14781571c19038e6b080e31bf50b7e0e78c08851f00a409981571c122dd48bf887f101e187444287dd10f2065c38082af14721334343828b8f720d641d78ced1aaa3e0491186cf0515092e5b2867f166904ce0ab8d391a5e00a4699815716660b1c51c86870265055e01480490496055c599828f058f073c5dc428f9a6e34bc1c68a39094a10ac36c81c39a0233240618d1b1a4e1b3c33a8a7c82af0a3c0e182d3051e0abc1638b5f16122d642c982d71656055c59a848716950b5e1818e35070d0b1e1638157039e0b5a0abc029009214ac0ab42d78052012429586d917821b3c5f6850b09462f62163c2c706061f6442d81cf17da101c5ec41c3851e0abc0e182d396d6073c5fe41c383860b4c16b82dd96122d9425e8b350bba2c6216bc359039e065c5fa8bed17ca) (ReplayFast.packedGroup 6 0x654109813f16622d2c0828021008605cc0ec8ac282e7352c1a98b31099a05240118db90db2030c0b986cf21520dbc626413f994604146a581950426010c03492fd032e2d2c0d3872b235201ec09f41a7842601a40ca82b5099a030c0b99080832f369c0828d4b032a084c0348083027f0d4c0654105842601a40ca83db056a13341f68abd02e6027c0828ca3250e1e843ec8a3915860e940ec83571696224468d4105832a084c598810516950086109859b1b56008409f8abb241e369c239905a832b084c0218d6e827f084c021819500d10086109804300d20654109859b038e0e3c0e280c702de02bc0598abb241e010c26681bd027e3d8c7ec830f007600843a5877703c607940d38fab01fa420401185b50215063e2df927d0b7104fe0b980c302e23f62085d115099a0e346d2814902161d54057884d09324c2436a819100620dd412192d9055e13e2082c2131472074203ec38d0b36160c5eb810511820852000c62b189a18ac266817302d2030c03481bd00fa420415a80010e9a079203ec13f071a0c9c51c8625099a166c0c7926d0db201f412185290292102c36a8205241204820c7c13f00861cac1e9838d064e13343158173147218940618069031e16d40cb8d471b4a0c1c1cd80c7238623020cbcd6f056a008c1b79040831f1cac315818f032b0ad46b7413f808618ac26681731472030c0348195027e369436c80cd20fe1b9c84085b520cd04fe03480430c5606542668173071a28e40b480c3037a02bc09f80010e961ddc0f19081031e031c2da8f6320ce069c37686e71f5641f483f8a0501fa1b1a0c7c5812616416c36c818e832b0ad41598c8a831f1a5434d907520fe1c64370822e827f010c395866b224a04b634b9080808701a445882f90992027c0e5813f008618ac09693a7031d04b626680430c5604fc1f481cb2276132417c934f025a13540ca8196845f43cc34d907c832f19bc06181731a32065a0cad34f116202cc09f812d02c60374021862b07d202bc04f84c905f201a42cd819f0afe000c0c787e7078a245a0c7cb4b1b56370c65184611a9504b626680c3008618ac1f481cb2276132417c8069025a063c68c866f023a06540cbc2e11f95010e09f83e9039644ec458809f09920be4034822f008634046938d3908c22cca021c22f0086155409f84c9032e3584555817f10ed065e11783b700d2093415984cd0186010c458809f09920be41ef82c3046a2ddc38e81971db21f3211ac3b700d2093415983e9039644ec26487010d6e1e1c0c788790cde3b74454422f80861554125813f07d2072c89d84c905f22c8c6448c85198a29e40c7834f0fd632e2021c24b027e0fa40e5913b09920be41178b23191232146628775069e1adc021917e845f01a417c84c9269e04941f481cb227604fc125822f1162027c11a8e0516d611846ac42358396133409f80c300d20be4264934f024a0fa489d824b045e19d415988b120de08d482986d920fe106c3678d4a845f37946a88def16be349c65886cf069e1c04117424b827e0fa40e588b101664d3c2cd819f078a4e9c1fd812d0e0a092c2bf8003075609543f3424b839604b49d3934f027e21942084153a0fe1a6487a412d916202bc059934f02a61f3c0c782050259063e0018294827f072c1b28403116202bc566859b229e04fc312862b049200b40188ac3031e033a09fc1cb13e20f142cd914f222a0fa489d84c9027e36e45618dc31946346c2888876827f01a426483e9039644ec2cd914f13e20f141b28403032a44540dc84cd01860be420c8477027e34bc65d8e0516d60acc12544199bca2b546f78d271962143443b41958e3a19d492585531a4e32c42918194839701a426781cb099a22c420c859b229e02bc56680c30c6e0c3c0bb80331f7d106620c84cd116202bc9a783e900d2127443280f503961b64061863718ce12a4267c62b189912a67df911902ee499a24ec41911620fa404f84c900d2462c6338c5518b230bc63985930ed510661f48555222a1064105d1a704151066001849d1fa6133445880af09924d3c034819f083216c400384a9089d10662aa830f02a6030c05980cf1392106224ec4cd0aaa12742da8003052a0c3c0618637189a148c68b87f28953172c207449da22a15548f5882b080510663358c590cea03640bf9102873300bc06743879a2e24b20c7c5b50c0504fe20d80ab0b6a0c3c28790c080d304fc0348003031e0a562bf88b1015e02cc2cd819f222a124c2b3844f008a175c2e886d70261063e09f84c91162027c17c84cd19f633ac6798ce30b2611dc20d8b2b19ce344c22491d480d30a54380813f05f20fa403484cd061e0e6420c83870aea339c5958ccd0892344c0cb911510f2063c679441999da0fd4664913b18410e1e2668cec852b04fc26484cd19f504fe2668387027e33b20f4d1a90e5504fe034830f099a04fc0f48f8102aa0a520f4c13f08321334679829506ba1334598815511be31e46668cc9168604ac0f44419827e01a41c3830f099a106467684cf052910667e98cec873313346754387827e01a4187849d099a076444b8b2a852b0764595413f899a3372034c295099a06f46758387098e1fdc09f8b2b19ce01a46714387899a0a541c68ce319d633cc24e8a39083610ac6798ccd0db218ac367920521950a56266838719da))))) (q (q (q (ReplayFast.packedGroup 6 0x7345fa41c1861e1ad43f580ef1f721a6c7d6401384f20d9458c82bb055e0ac413c870d06ce10c46df81e103de19ac046830f002634dc35b82c501b20702162c10301990706337927102e23fca009c0130d6e0eec15782b10e1a09e40f780e506ce0c3c1b28dbf057613341a48b8901b21c4443c887f0ede1ecc175838518b2165c066809f02e20702009c2af03c201ec3868dbf0862004c16288810ff2348c2bc92471a4d0b166df84311a464a6464242bb84f20d9c157830f0562000c2d685b300120fe43868365069210c415d819d03c207bc043808d018e0ca412d844f0ace036c217811e85772c345878b110d6e18ac29186570af213fa158c27906ca4df458c42af855e4df414542af8e1a1ca214ac455039a0c2a078c2fb015603c213cd25507220f141e4827885230a4414a8c1718a50a5632c865718210a466ed8c150cbe31ba13cc3eb067e087c63883eb067e087c60c83eb067e087c34281bf9632315463981bf18b109be1f58f448497104c11bc033228d018e2078d1700c5069e0d389270d161a3c88b42358e9e16ea117c52502620cdc7e342138586226a104c3db049a09bc1d241978e5e132c0618196840b0f2c1678209046e09f20dfc57d010606fa0fdca270c0d079628d84fe82db3fc40b68fc283c7078c220843f1195078e57b8443087242ca0e1c1c315f607645e24195832a36720ebc54f12dd072e1ae890a80db12ec03641c584f207640e68bce8387074c0e68b38837f195c3528d12837b17d460f41b989964afa0d3d12522361a5487b41958f4e33720aec8c122a5055e1d384688273008c486413592024c2a054c33525e5006659f801916d102960e685d516e900fe0ae92a10702172c2094019814a0c3c01f801901520b94447843c8153006401f83f10a5602a4447926325d6237c63d8be9180a4a2c5f08b951a6e01ec2368290815300fc2958019098e2c145ae8a39071a357c2158157168d0066052803f098e0fc40de80190272498c29581c3101a043c56c9015059a063201fc0a916ea073c6e08c0705a600fc05483f1098e070c51c84c70db20e342158ded0836357c1a986cf210e0dbc638403f980e2bbc0ec803e81530b4c09a819509fa0694052830f1bf2069c8d48c870152301a0d3c48f034a02940bd8d371662069c51c8d5f0cfe38320d3cb95180a05045f04195826a0b4c0d280a507e2301c9c5872b2352321c054830e82af1b3c0ab4135834a02940cc8595027200640bd8c871a6e03946ed8df906b20ebc24786b90ae637b48b78449101620543e5874507160baa00cce0d16ea04e42ca81bd02f634dc1ac830f00320b1c6af81350d9e19dc26e401996620ed469b83590cd6160c3378195003219fc0fd863d01ca357c3658789226612841c8838f06820da4628844918ad065635b83591b9a32dc0eb8ab12146357c1b48c5c82f7325c18741398b2a066417283bd0092127c38083b50272456c182856905da0b7c17f844905e904e6024849f07e21ccc69b86b702720b7c2478503193d04e6024849f076a0f740cc92eb021231ec17684b70cd60d147e4807b25321f8c440838905b62ab2052c03f03a6301a01fca19027205ec01f83ed03ce2dd201fca19027205ec0528d5f16ea04ac1a881690a2237e436783d51432468c26386d907e2237c9328d3706ee23046dd90991fba3e243dc93a10b6a3ad4434908d210e00fc37d417b87e21cac1ae8511027205a426383f102f606546af86cf222242bc1bb8b7511be14c20cac4c716ea06549c5417b898e1b641f686b320e20ccc844909b02f606560aa853082f72d7420d8b46827302940b484c707e20b9416f804909a21ccc46f8155093e34dc6af83770d6e04e2052c2d3014a0fb45ba889103ce34dc2828e0c814b13342478d5f15162dd467c8b3119860ec415883511bda164c052846a82731b3c85786a72159042e2cc85291cc502ae20f80490e52030c26180ab009200848b084032102042c86b843b223605ec8928139047e409c133819a827304e4191417b82f64b32085c2bb085a47a40bd911b0d2e4492055c04900421cbc05584c3032902de21982b5094902ae024802107de02dc0d391992336042c12984df0e5e07e424280ab21e2195c168410b80921cbc0858020834f012439780212782042a0cac0c30329065e840817382e6066a0cac485015643da0b9c2b3056e0bca000c00102e6065420f80c2832b00040ca841f0985065600080490e5e00840ca911b0882121487b4195800217ac96b8485019d05ce000802107d215540dc84850156033c06680b70986030c85b843b2596439a09cc2b3063d042e25b866b090a43c4055c47708fa122a000c10b0a5228e4010800100d214ac1c684cd018610ac09c85290db20ad40558d591bca101c16288611a5e1f7464b8b6b076622d2055c2ef1aa2106c05585b521ad04e615a8675037605cc6f083530d9e12fc33f813910e637bc69387dd0b02456c45a83b316bd042e0108043000201a415a8a39099a042c36c8195037605cc2868f08832b13340619067071a042c21584cd018610e482941738cea3542082c105209a110c8274105887210ec83140018086042c51c804300d213343d380c30002041429586d9027e481488c413f837e3652085c529021504160218a39071a10ac0108d890db236540df84a28043) (ReplayFast.packedGroup 6 0xfc0158fd307ce006c1c983fb04b64d042668013019a027c05a8425053e142c0b281e30c6e39ac0eb8fd3069215fc28581e3000a467426280e50205046636c829882073f4c0a986d9034a046469b812f020500fe0158fd300360e4c266852b1a2a142c31b81e302c900ae00d825904b60ea41d383930afe05b426680130b6a16b42278567092e124c01581b7007e0b34086818c807f026c20e402b8afe006c1d3816d0b5a0ea412d8259089e159c24980130b6a1334187816107520e9c2178600803715fc0b683e726821334009802b003616d42d68003037e0c3c0fd8e6b0c0215fc0b09147007e171c977893083f70c3c30081611da202d401f41bf82da000c2d685b5099a004c1f3930703f606340c98ed107f200d405a83ab037e0374117816683f70dc40c9401b805625440fd801b0022026c06741fb819a0e6452241c19f320c3a0d2cfd303fe0a4c0e68bb901da0692097c1cd025d054e36c8293023228c47a48a4a823301040a9868d0d16417a015c02b023202d4064411980560f9c0098119099a472c18781e1268205b433581c10062033c00485b50b5a06fc7e386d903f6087c3ba817f017d07062bf802b019202c4013816d148a036c06785ad0006159c22785cb25e904be5df834f025d046607f810d083900ae1f39341099a004c01581c11b9e026c00d80b122723afc735811906e214ac0c8919923360754361824a83830f9c05a933b054a237c1e38685036e4bfa0b6c01307ce46ec7f3840308020e4c0b683710382082c07f810d148a318c75f420ba416070620183e7080205b41c983710026082c26681c1088e0b3406284128417100c1f3840102da0e4c1b88013031a14ac0e0c0c5081d06fe8f0842c82db05b400983e7037e10041c98391099a104c208844702c2424c5229199055505b600983e7041606fc2008397072a100c266800f254200bc06780c9061e18042d785a90382111c255850b0ace242411e816c8383004c1f3820b037e1334950830f1fce469c2fc920504864abc0b6c16d02ca10ec0b881771f3506fe1f391bb234e04742bf81bf0c8216ea0dfc3e708020e4c0df82ab019200ac0e041bf80260f9c8dd91a7023a111c2668fe7268206fc7b984e300660c3c20991990bd61fcc0fd8165039a143c5fe421f8082073404c41fb8db207fc591804101ab2dcc06a41bf87ce46ec0588fe70b52171406741a5978204be1618f351811040e5828b69258e357a02ec5cd26b5004e0978c71025e017412281a500ba1334009836506ce0c3c58c81cd1711004e08186b700ba0f9c9a0801308623a4c1fd866b01b20e441c981bf25aa07ec8cc830f24fe13ea0dfc05d1d260f9c9a081a5037e3062097c3e7043e0d944f88393025e4b520d2c10307ce01749a080130d961a142228dbf0692069412786b701b2485c43f873f099e1bd2127c44500ba09161f3934118e5069602e83e70d0a0d249d7830f02064d0400986cb0012376c70683bb0d6e15e4389887f0e7e1bdc27e85111a42166470141038862040c2228c2e820736bc218810300ba13340d2836516f9040e0d28367020506961f3801308620fec1c88393034a30bc0fdc3a305064b520d2c43100ba13345dc81038862073454c40f183b6073414540ef87fe4a641f9405d83ba138481040138026012407881f880270f9c9a080131c1a09e41b2801307ce4d041b38431034a03bc02e8b7704f20d9c218934d1b9e2544081802b25fe0aa40e0d199082501761f39341185a13340b283e7268201741a48c5f11ae21ac27882b8834b0f9c9a08af081df073400984cd07ce4d04604405d8c56312a009c27906ce004c18781cd01de017400480cc80bb03bc06680ef086209e41b2836700260f9c9a084cd08da05949ba81a516f20174934866b03810176236867123ae07ec02e8098834b48b415480990ce207ea077c43104f20d941b3801301de0c3c1f39341099a0d2405a82450ce20a8c12781a52336466436182af08da01740b2809926ea07ea157cfd3177215f41e080ed0d6e1f7c79a888305821d0c1a381af24f201ec7dc860b0d323f12127c4cd180d091613c8365034a0704266863702ca4dd45c38201127607be836868b20dd070613c836506ce0c3c1f39341099a002402e8637013207043f985b50d8107062918164834b0f9c9a0827906ca10c40e080c70349070621884cd1772004c1e0857d0c9a1c54441874304f20d9c18780ed06bd069645f866a80bb4e748d583c504a609fc063826f00ba0ca2079c581009103c613c801306ce0d940d280f081df004c0d2870d04f20d9c218811d0cde03cc0e081ef05b203bc12783e081df10c438682d90cde06941b3811d01de3f3a0f7c1c101e610c438682790cde004c0d28367023a13340f78245049f03b47e742458e1a19bc7e780ef039a2ec20f7c4cd0382004c218870d039a09120e0c27906ce0c3a079c27906ce0d94079832b04f2004c07984310e1a0b6433781a506ce0d9408e8533080a294c7de40f384f210c4386866f00260d9c26680f30b6a0024127830f039a0594122862b0a4643f2079c4cd07f210c4386866f034a0d9c08e857d06920fac14481c11a6e1adc3ef887f11061ecc3a18adb061a1bfc07987c305823eb47388e6f07560b8c13282530fd629d20e0c4cd08621c3433781a506ce04741a481c115be)) (q (ReplayFast.packedGroup 6 0x45dc3e393448027160c053917701ca0f1c70180431ba637946978bfd0cb60a6c1db8cf318ce001411d80131a2a37c47028d5903e60c3a053cd951c06160c31c8dd3014e05ec1878001084632ec697865b0f0638148d48c8724c601ec07286431be1029e0e980a683e715cc1a640a78b0618e47018cbb17fa01a40ff8001061e07cc6978891145e35646e9807b06a2029a0f9ce030b0618e465d82b706ae0e940f987d51c0a1e4c8d4807b06110c2e0e9830e861333cc4688dd2825f04bc0e981d916010c1e2e480d5002a10b2182d1a90cd50bfe0e98be485f7160c43642f5847a42fa178d01503290bbe6068c3d0cb630da176cd1704cf1c642a54195832a09a411390be832b43e412d90c6827f1b640ca813f04ce096c86a42c59bb637ac32f8cae809f01440e7804e829b0b1470140d58b96113a027c04f01aa2c8a0a5cd9f0296053464942eb82ee05c47cf414d8cb205346ed41bfa46a033a0adc15b0a52053c1b1819082b701d40df815b05161b4420b81db039e024a172c54d0a9e0b920dfc1bf045e10c439641bf8ebe056c88a887c803b1d7c0df8637097a428483984d30672007418e41bf86c20d8c43e415b8b06161c218822f05d600ac20285330e5a0c3c0ad833302e23fb20adc5870b0608bc218802b0a661cb42a6854f09ee13cc0ad91e9037e10b2175c583086200ac269822f0b06161c218802b080a14cc49942e5a4c213ca0b9c2d3096e19ac0b9907a80d701242198d1310f246e42d0806a85c7093c13a86fa85c30b5c0938482857b024415e42df849e13fa026c04d01990b6e9aa934d023d0b468a393031541012e0258a10859f0dc43b18248858b1b3c6af42c19872303410f820885770a8420942b984f241820a3c147131905d60ba80cc8563189c36686fa855f24c421642398472093c35142ab849e286214fc57904b90a662bf937280b7093c5c3402180b60082149c47700410a0e237802084fb14640104279887e008213bc50f004109d6286802084d310ec010425b88720082125c437004108f621a8020844f110c0104185888200820abc595044d04d61d48156822714a409a407f822601fa015c817005503ee2bc895e815748d41c3407d81f601f2011c3f1004501b60c2806c8087010c055406980d202aa11dc7a5009108d61179330811f023c3f44227833209da082c021240a0412100c89308ba2e6a0f7c2b7056a302a0decc3d0cae30da0c5c97f039e27aa0a3c9e1039e25da08cc30f0a564812031c063143102662cc823480a302640284117840224ec0f7893b0d1e1a5483a40f3833e097a031ca090cea271201ec0f307a600f4031894101b5038652282a881b7064c301830e80c7018c01e8049022e03cc1e987070b6a16a4391871f0c9a198402b805f0ace12b4354923b0936036c0c540638092166407983d30e0e09e4249827c807b03cc1e9803d00c5037e06d80df02a500f61e984db01e60f4c0de87250092045c38f85ad0c9a015c383866100be159c24a85d90cc6092c2da825b16620e6c129920d04ea03240c090151282038411e86b3024a00f41878001028e046201ec0c3069205a41be8377044e00f40ca81d90476006201ec1771f963ed47368fa51f463eec734803c837b012408b80f307a609a42cd85ad0e46136c129920d04ea032411e81bc84d309a407983d30e0e09f60ab84da84f303cc1e9806284d31c1c2ab855f0ac612c44d64153831a054a133c0c3032a04fc885405f80be113c03b80c884b701241e993410736136a12cc17f02e23fa2127c62b0041091600c81d91b3907061b486368317062c0e0423d811e08f208bc117019d08f68f982a0822f045c1e980f30fa21c9208bc5f5019e023c20940e1822e038211cc47d004108ce0bb8faa837b40540de8412845f03cc2c08074843f106c010420b903a2842104cf5f04123d6c1338f6884130994134900a8397072c4c341e383c600820ffc4cd03f702ac16941f589b214f426b41f38cb208220eec523004106fe9888164836f124c54e41a587e2102c447802282cb069488f8165226106960d286e10dda44420d2d1210dc644020b2c6e7221d00860b289f7004237020a9c601061d04be5e581cd167504763b1830882372cc405e410788264d5c2084103819a25ca071c07500921ca422681dc81c31afc98c40dd8a520632062c1f9007f012403a4035825636ea015c363020d006e1f39341078a094c749801b005609f411c80e3054d00ae00183e700264d040b683c5003639ac74983711662001408e802b007e17343268057061e094c1d581f5256a0374326805702da18042d585b10c6500ae749801b06e20c3c0478b31000a39ac08e8253078a05b4266801307ce09fc9ce8239054e0a943258035016a29141d591cd01c200aa01fc30f099a193433280570e1619143238e9112ca07d4015d3830c01006e0b6800300364c1c1f3801304a6031474983c5000a13340158035016a213c1d581f5007e040c0c680dd066e3ffc0b34103926e4b9c119827c807f02c412985ab0b62159c3258465089d00ae59882531d7e3b4406692e10b6a063200dc3e70026094c0628e93166200149a083791c7a0c6c4a4811b148a07cc768830f0fc2395c1784005800a094c1e284da800b00140158fd30026133401f816100360e8406680cf097600bc8498a44800b) (ReplayFast.packedGroup 6 0x38c1874079807e0c640fd803f05ae0dc40e683b880d70b4c01f81a105661292014c0f5007e02cc0b98113016603d41a482d303f601d401f8029063202dc6cf849101ba4bac03c4029822603d41a480290c9a01ac14580930afa0b4c0fd8085056a02a2035c5e700ea0f44048806b022900a603a802907a20244140806b814606ca014c34905160b4c0fd806b005203a405482b5020101ae14582d303f601d4179845300d6102207ac113023618dc11f80f514da0f1402440f582360b4c01f80f5034204746cf82b7016612dc83d411d83f600fc07a82d70c6e044c1b883b9039a0a2c08e937c81eb066c0898637047e17ac08d82d30cb2047483d902504ca3ddc03a862f0c1e184c15480c701e9047601f87288237179c01f811b1bea199c32491af0091046e01f91b70091045601f80750cca095c0f841138092044601f8c3282070a2c2be81fb039a0a547008474818b073406240dd83f600fc16b81d30771021e0fd80870d6e0372062c1fb03b50126049803f05a61cbc024803f0e5e0314049810303f604440ed807505a600fc0e7828b10ae066c32c8c4082230b4c049810303f601d415b81db0336215c0e7828a8093012415a808a820707ec04981db03a60f3a080c57904ba0b4a03cc03f20960dbc03c40f5a1e208f486940eb844e413a06ec8df08a9020e1208247006217b2040c333026101260618322803b020c00e84890101007606e8529003a053c0758e4111b601249a440eb8a52053c905818c81cf030c0738201055a41ba073c76704fa318206ec14f0106111c90580dc81071214040c083220a039c0418075019e033403782d30202149c0408a0501d603d405a83388203033c3e8802f258a10548cc81a681eb0ae483540e7a57a020e04185290166020c29480e28107053c041819106ce0b9498580b3807e1cb2041c14f255e020c1a1836702261cc2057d20b08260354217408389d60564369842d029e020c18881910a6e0d9c05e81028107053c4bd930b1fa606340ad92e0805717ac8cf401d8056007467080af0165007600e80830e5502ce0158529029e09c433740838056020c29485990b02433a041c02b0a52166400e814f135a236c7e382c7009302bc3699361085a0324395803d267500ae00e8075009200ac33786d10e5900ae024814f0a4e0ba4396401d810601d400e836906ce0d8c04180490cde3e0c2e38527097a440483981b9063a096c12990cd04de10b200ec08303f602cc03a8049257a19bc00182cb00560b4c00e8207032e0f2c08e40b3829e149c0c84083888e020c1b180b30cdd020e29492d280fb0c3c073808313b6283c1aa845b135601f44e840e783be0c3a041ca1913fe344c4418743078215ec4de808303be06ba05cc1cd132d01fe1ad830c804b14ac01290bb030a4334962802f019e00ee0f98a18804b14ac05c8025080616bc2958529112e1eb43f7807f0272436a012d0550a5605a40c38fe10076345c3b190d3004a403205cd2351a2e1d8c8068f6d21a609ac14089bc816716047b840af8a4a053c17440a985e6073c253409f84a6213c15240978d6a0c0a046ce3f2099021e35a8bf480ff14ac86f407d87860dac89d8203265e06ac2e0403980ea078403d8951022a27fc5078a090ae600e43938a19143603ec32b86b504c500e603a8c97061e27fc5048951022a283c2b9844905f2265c2c1875f13b6049c01c8489244d00e650881610db2082c73f8156800f001c0fd811b0b36160c0c4807d0f1244cc0468087050e0a72003c1fb00fe0c3c01c81010222001c17d85011182057400980cd04ee07fc061805302aa3dec2da828c800f02a403f8039022222441e6816f0b060c3c17c819d066a027c0a88e11012e1eac07a8abd00e60e7c00340a980fe2244194409f933649bc228407f861e0be419a81fb0b36160c0da807f015205048d4816f0f1208541c7809f016602bc35989f5024a033c236866b01724454009818104ee058c69b8ddb01ce112410f820f041232da073c2c51bbe039c6f5416383fe07bc16040b9861e0dcc05c4141828207ec1ea8c870b0625020a0c1fb00fe023417c84b506e60cd418780b9962619ac3958291214d01fe19a81fb061e0be403f899b11a6114415f80b902c628449218277112a05020b1c2f900fe0cd40fd899b05ce225a03fc33503f605440b1807f0b0638440d8830f05f20df419b4163866a07ec0a885830b360c3c17c81c9042a18c48998e131cba4cac1b981631dd6149407a41518b06166c0d64141934a123c4d18999135205044ce407f83f61e2406b816f071e47f4259807e81eb05f40bf903e81530be40fd81510c620dcc1878583226605bc05480cd043a05f40b88fd4815307ec2c18151226605bc043808d01ea0e7c1cd82f90c620dcc0ff819f018e454c05481cb03fe030c8158f7f208a0a5c0aac06918e105460fd833505f20d040e480af071e1acc0aa8acd02a202348fe878886830f541b9830f0cd605f41489042866f05f40bb8fa6866b0cd40fdc1fb00e90cd659889aa86530be41bd432787ce0fec8049180804b00942e193588647132c840431ba3ce0c6c246431f8b66391218dc0490b6a479a186c1dd06131adc6d4429386de008a0f9c2931411004e2c186391c06029c8d6807b03e632ec00988df1ba637947028df108e6112470f41f38b06))) (q (q (ReplayFast.packedGroup 6 0x10b421481b90926007a02dc05b061e18dc07b84e30912017c0ff928102aa089403b405b861e18dc07b80790c9a02b402d82ab00be012403a8057037210a421680df09da124c0068153023e093c05240ad89120c3c31b80f700f2193402f804900ea015c18881b9085213ac957842d01be13b4498800d02a63bec07d866b01520cc407080e6815703ec182409f93d6023e0ec897e80ef05dc7df82271f7501861cc901480b3017c949405180a2074c0a5405382720fb40a0872a805b03bc016404f81de4a4c01589d28063340c2b3402d816e06da014c18b132d007e0068410803b007c00e822b030d007601480c1003603bc00e842d0ba2017c0278143029213b40298953022200b401880c904f6011c0d181b880631db409e8077037100b618b80b10eda01140dc40298182006c957842d0b92017c0148211041a00b401880c900c21b5402c4053803601540294059813e0a82029c42d0b92103a027c01b031a482c97a8e3f12860562014c01b255e0a3a011c04f0295007e07881be8037078c8f8801b0492090c1b7836906e2000c02c8195003e482c97a81830052042407f81b30046052c14089c9044249dc09f401fa3e2006c121824906d20dc4001805906de0634029801f03fe00048e78d9d0b920694207401fa3e2090c0298073020e003c01780c90eb60a24111801e80e70b340b3841101be06ba00fc053032a47c4083801f005e032407a80f900e604144d680891a6e07f404786b904fa407a047c26d1b1902260ca87f30d2e1a3412d90c880e706b4977813080b3193480a805f1a2e138c02480570022003449091cf03fe06b40b380ef0961006e05d801b007a01640d0823b02d6046c085811d09c6063202cc01b007a01641788195001e2484017803300be345c2f886810192064c3b286690c9201cc1ba8101065a0a9c09e407386c61584166800118e1016600d803d0176078c32680290326016456c89ad046901661ba801d00460bba014c22f0e0e482c3e38941006612cc0da839500f202bc2b3807700e6032200dc0bb23e2006c06d920b09c645440ca829105020c540479191004606f46cf401b817647c40f18189015602dc01480790036016402b82f1032a2484086840d005e2a743f080ad0eca199406485df040a124c324838f00460a9c15080011b39016605580b7043647c4326828125ae02242fa80d500b20634259842f026a0e5426d40598c9a0a040c181f701a60dd200dc1e3005201e40c480ab016e086c1b3800900360fe400080c309b60e9c12a8135085e124c0c682cd05e240543f980590cae09d4632405984ea374a014c189005202ac0ab8557016e0bc40ca810d005e152c10284208053062405581570aae47c40f1864d05020c5406392d7005e02242fa9199035e00a48e0818300b208c40b241898cd603640ca411d9156075406440bb823a061c08482f7031202ea014ca05035d0096012802883730c7c01441b5a3ce00a2053c0a70051004e009802883674d2401441b1845200a20d7c299005106b616880288357227c0144119823200a204cc0990051006e00d8028834f08dc0144107820e00a2002c005005105b60b6802883431324014410b821600a20cdc891005105ee0bd80288333075c014418f831e00a20cbc8bb005106261638028830f225c0144173873a00a20b7c8d30051058e6a0802882bb398c014415b983e00a20acc8db0051055e38d802882a316dc0144131826200a20a0c1e7005104e69c58028824f25440144125a68a00a2091d3410051047664b802882371cec014411582de00a2089c1e100510446223802882074a2c0144101947200a2004c009005103ee598802881eb1e2401440f19fa600a2077c599005103a62d5802881c716a401440dd8a4a00a2062c52b005103062948028816f15fc01440b38b3600a2054c7270051028e2df8028813b16f401440978b7600a2049c5b90051021e2d98028810b16c401440818b5e00a203cc5ad005101d601482f11a2e138c3e880110c02036c0648da301023aa202fc66d007a02b2024c64700bd00fe3908029807e07e4024802900f201d4042828b08ae4bac04380c107ea11ea043c0870139024630c808b824610b2043c04900f207ec078811100ea00fc3c6839b00520f2c04881b305fa07c2014c029051602160628078805300fc02488c501160b4c0cd82b305a600a401f824f0e5241ca03cc085009100a639c802880d70f9489f91268053189416981fb00ea00fc08980f50052022c03c83c7012608fc1b2836b06e20af418784b70cd6021c16b81a100d6120c1eb82e103320f8c2748ed305860edc7eb80d711364a8403d82da810f00fc25b836b06ca0b4c0fd8701010e15a429d8579235a0d2c23c83f3090e01ec1df83e30425021e01f84b706e20c3c1b5834905a6025c28d808709020d2c1f987852699021e380803f0cd612dc1b583650692021c387887910fe1ecc0518a9b07c20cf423f90771e820eec13088a8814700fc25b870f11021fe4169934d00f6320c07d8382810f0b4c35b808707fe0a6c16e4097807e12dc16984ff06120b641ff80ef269a0acc12683bf1245024e1a4862505a600fc18c83010cae15e4049836d11be0c3c181809703c9024e01f83190c4a0c94184817f01c60caa03cc6370052044c1b2836b051601e41a48103010b) (ReplayFast.packedGroup 6 0x6606280c11c39005e00b81dd010e006400dc269030a42e200cc0f704d2437200bc1dd02d243fc865823d21d202040b881771fde3f0403684bb0066035c91a8866802b03a4009401184b6089c8654007830a4332002c001019e001c00281e300130e648be4007816e48d2002c001012603bc0ba4001800a001c00085c90bd617c402d801101ee005a000c00500420324004800725ea104c007800d000224440228d030ba2005407b9293002f006400d801c802b4ccc41f8011811200543f940018042104c006802700224bd40048007011a38fc00b80db02a6008c0178001038201ca017d2f500120084209800d004e005c008808d02a647c400280b7000e0c3c0af80b303fe010c0348097003e25640178233056a0acc64a402f837619d413b80bf1961008e0a98005001202dc003804d061e057c0598097003e01dc02b8194802f02dc07184ab1c89001601080c9001200bc32580170c6e013418791f123324bd401e841301ea0a040068027011a030c0ff80051b46180417580f709720c6c0114017a0120084064801705460a3a00bc021019249dc8f8841326a6003400b82a080130024207403d8fc200f4032401da24a1a4483d40198036445a004c0072332002400c801b003a345c88b401d800e46640048019003600743488d1720f5007600391990012006400d8d172249006e00d86890259006e88d868d20e500662e49292801346642e4800701ee007c02d920501120412003c00700420324325801d001249dc037840e801300840038019003a190407a802f00360c3c00481ff0389007601080c9003247c4003801d0486092407c82a3065e49dc97a8152803b001c00e9199081d00760108007003200bc0288195003647c41408009003a036c1be8ad90521007600e800680a3001c02f91d6805f0084048401da3324bd200ac25b01d5001e8f8801d0032002402d801b061e005401781ff1b3a076400b8007162d00be00c801d00b6006c18780090042071407a80ab235219040178194802f02cc12182490432473a00ac01b061e0024010800d0822005425980f5038a003400b8e2a802b01440068411016e005420980d50bea405400d830f00120154722807900ea445c869824b221101460068411002a104c06a806e8037008400d804d0182103c20885cd0b96004424d805080b70084045401d8042016c00e406f818a0c3c06e80e301020024010806f095e03d4122401d803a006430f85c9081e4abc00d813125ea104c0a9936701b5007604282890b920084064801d033e0aea00ec5d1004203244888019010a0a2400e85c90132188c20792f5082602340a980db0666219204cc5d10042032448885c90302103c046c0ef016e124c722401d8b92008400d8181084e032400e81b10575021600c8009004202140b4801b0302109c00e81b102f6023466c8ba5039e2ca2046c5d100420324488801b0302109c013801d01de172405880fd02a613b40dc8111081d02162e48019001200841878085011a07fc05a80b1081e22540e2408d8b92104c8f882a104860552042c2a919f1006694980210032016e04080e300b50146071808100a1016e2e885c9081e104c2558051801e0034001844f14ad006694986110c26172400c8099081e4bd420980b702a6036c0068097016601cc0e08da28033002401081e900124a4c30886130b92367420792f50262036c31b801905260742017c05101f6070c0e286570265009610f802480434b5c91a91f1005e1f442e580b7008e008407184ab1c8a00de0ce8395074e016c01b406f8012000c2b38055833e06740e24021a59648d4037804d061e4b5c2e58047016e17243e8802f0bea015417880210d2e01d4001822704d205dc779842f1f6101d600480b300f2071416a80fb00a1008601792cb00de0bc491a92d70b92172c0238055009a0c3c8f880c702fe00847c5901b217a4d643bd885108c6466487d406fa5ae172c02385c90fa247c491a842d1c7e03bc0888493037206741ca83a700b709fc99d4055816e016c7678ecd20c6096c827842d1c7e015407784ef2559016e05b822704d23b24765808d209a03bc27782ae80af19c43f980890d12096c827404d818a006a009c1510146031402b830f009a2ff400981cd16d501360a880a3018a015c0378bed0146031402d830f025201bc201804d06ca3162026c1510146031402b805b009a05d436c87e51fbe054405180c500ae016c026823d1fc501be051821f02a2031402b805b009a0c3c0ba81711fc1016e0a880a300ea031402b8175061e01bc02d82831af901d605180c5061e074c05180c500ae0bfc5f683f10146031402b81750506016a037cd8903a62fb202dd0bb043e029c097404d82da013202bc0b30146027405b85308063190406780cd00de00f464383990135007e80a801f015219ac1e291f10be21f442ef401f803e015c00f80f70732000c00f808501d20c3c079800f1a2e12ac01840598096082c080802880af031468b4049817a00a200fc64d23e2345c27190150be21f4402d8153002200340568075014a007c02c805f0486015c216832f0092006c76140ad81520fe42ef866a814b122403a4087a1fe09a486140759a2e02dc081819904cd016e27180da8093021c07b807905da2a7200fc0f700f2193431b805b0912017c00d80570092)) (q (ReplayFast.packedGroup 6 0x286428886cf0256008415a81450046005c01487bf0f7a1ee440f87d710d20fdc3108027075a1ac4012801b003100a600083d91432008415a8023002e1b3c003830f02560514288835d13fe1dcc479837f03da0b2410b88b50fa61f5c128873f0c421bec3148466804b00041ec8a1900420ad401180170d9e001c187812b028a0d741f889ff0f761ef43fa87d7168626f40128019248e272c46f803680470004003830f06ba286414f89fe80430004003830f02561b3c1ec835d143227fc0108145053e000400b8021000e0c3c09586cf0a220f641ae8a1900460fdc3e987d70f72200c39f877311e607d431086fb0592034431480708047000450c8007061e1b3c1ec835d0045006e326815b0036237c4e740218002001c18786cf07b20d7450c802100470dfc011402180021b3c003830f0a220f641ae8a1913fe008429f85410a8e1524225846b1032208440191410f8221a49cd80350ee6188437d82b1059218a400b81eb08cd005e00380168043000450c8007061e00ac15b89bd02561b3c288835d07e227fc01086910d261bec434886b10061fd4014402b80022864003830f02561b3c28883d906ba27fc32a864f0d2e1bec43487b910061dcc47981f503da0b24306854501a100a60128459004f14d47744025800201ec01f809e80471dcc3dc886905c500860008007061e1b3c288835d1432008412784710d390086000803a800f002c1f880070046063a00bc001002e0c2c4cb4017802e0004187851b004226f40b981ab004a082c36c80010076018c061805f2215009600083d1022a05cc00788fb00c6030c12c4021802e004400ec00113fe286432d830f06ba46a40b7807b0196271200bc001002d006e0008924801f00040074017802e25aa008c0011435003612781dd009e4242002c001000a0f744f5400b8002002c00880b3002a000400d800b002214444d5800100160f1c00d800d003a00441b2915f07fa018c074817d21290076000800b002202cc00a800b078e030c00d800d22be00044d5401b800203bc508400d8002002c07780b3103a0032005c00101de002c025803c8017002c0598004801b003400887f100022842006c6d9001205840068fe31fb6000450c869b0d261a647f78ff714920102006c00902c21b6400881dd1fd603dc00640198002283a00bc001011d004e3af89d08017000418589ea800b265c000c0050002009c00c8013000a1904005830f003a00041cc81bf020e104c02e802f002d006600e8001073201842099199022d004e8f8801d049200143208001073206fc018810700261cac1b2814c80230024187400d801a008c7f2400d801a08f47f0400d802211b48f4905d001a05449624011830a3fc2007c00f05f20374033872a801f12240b1400b800a001e062800f001603040048011000e03dc02c801902021b6467f801a803300240144007804603149028019000d002e005801182d20462005c0090182002c00080e30022040490e81c700b21b641c7839b01ee000406280090ec6345c91a82850aca4212005c0210182002c00480c100420164023400b8066002a008c0f7001202f40608a11028e009400482ab03520164890400b80920026015806900b60154004800b002203140229293201210c430a9311139a013407b803b00c643ca022c011008a03dc02b40458056019402a8009001600ec061806321ce1ba4845402b80d2016c02a8009001600440628045098200ac02e87b70076018c03580f70ebe2734896406ba1ce422c37790f280cb00240058065002101a600480450416011400886d90012002c032c03b0186018c02fd0f501ee44ba02dc0a900af100c02ac0090641011e00c801a8013004400080c500120044000802680130024167400b87ce048c00880c500160f14129845e801719ac06c800a8067040436c4011800a011c0088907135500460088047008a0d9c0c88403006601e40f190710ec201aa019c36703264ebc21880330322035c09080050912065a008c047008a00143b08011142101462eb91de809b0f9419f8391026d011e023804d06ce1ce4035404d814218dc0228371000a011c94990090c2a0c9c031820b21aa096c8854047808a1b64308804506ce449c0c98191078a0cec97284310105011602280c1009e06640028488808b01141b880c1000a26aa022c0c10322053c0c980050f8e00cc1168045021e250c4d5804707ce40da023d18f275101160198943082900de01b89e08027000400940438af215cc50640118db220740088086805303040258028807b02cc014403783b225da00dc01b21d208f48654027800606fa00ac0b912fd000e00189aa800f005411e8006802b43ac13490ba80070004009801f0732009c8f88003016e005425584130b9600dc0238566805f000406e8174804f0004067401580020052010c0c5001f00040df400b801e48140058021004608f412d90e101ba284410f800f232a3edc062817712c1002e007800b004642d413c82f5232a03147d98177061d0086007801d80460022007c0230016003c0c2823d218d003e87282692169002e00e80210016003a011c0010911003e0078e3e80433cbc2f58af2803b008471f801d09ce19041754021800a0aaa00ece3f044e0074793800b001f03bc71280b70926159c1838413001e0034022401d861e) (q (ReplayFast.packedGroup 4 0x44f5800107e227fc50c8007061e0034001800f0022005c9cd802310fe0e1400287b3141e276c0ec88c912fe066c4e8400f8002001c1878a19056e26f40ec800d03a60062001c0010022286c0008003143227fc32b939b228608e2001c001002228640078003001a0adc15a89bd13b602544e240118002001c187800d03a6076400889bd003300044cb89db035625fa008c001000e0c3c0ec81d312fe00744cb400f8002003c003830f07e200444bf805304bd004600381d0801f00044ed800d8002001c18780191422003400780dd0926000450c824f03ba013c88080011432093c0ee801f009e43e2007c001001e1c3400d400f80020fc400c8a1114320034003830f002227fc021801703b2074c007851b06ba1ad416f400f800225e45fa800f0049005e00080171419004600083d9143200844de82b700460042010c00b00020fc400c8a11004e067c016849301ba02dc1ec8007061e2864012802100460ad49ce81d90ace25c412983ef229223ac4888e3900a2069a010c001000e0084187402780020fc40038272804b1cac09c401b802e283a006c00113fe286432b801707e200645088313000e0c3c1ae801b06ee283c06e8493001900860ec897c803700044ff8a190cae005c3268a1b00022b64507401980020f64003830f06ba) (ReplayFast.packedGroup 3 0x113fe000c00280a9143615e450c8657000e274435b871711021fe4004897f022601ec9238a088013000400180050152286c00389d10d6e27fc2bc8a190cae1c5c43f87b300120c3c076813b1052276c4de89c31355001e00089ab0002000c01c8009061e44ec1f48014800b002c0008003000a286c092811b02f20572002c00b000228644ff800513b6001c4bf8d1310fe1cfc3868003001201f405b830f06aa025c08884fd049e082c37d4007800227fc2bc8003024e00e407286f913a100160008a1913fe15e40018009061e093c03f80128007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31805 : (runProg 6 (evenMask 217) (s31805,get4 s31805 0) p31805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h20 h60 h63 h64 h68 h80 h88 h98 h100 h102 h103 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31805 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R Z7504 u88 88),(R u1 Z3 1)⟩,⟨(R Z907 u20 20),(R (R Z4876 u8 8) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5305,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z5858 u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z266,Z3877,(R (R Z7684 u64 64) u88 88),Z266⟩,⟨(R Z1144 u88 88),(R Z4971 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2047,(R Z5439 u120 120),Z2047,Z2047⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6292 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z491,Z4463,(R Z7822 u64 64),Z491⟩,⟨Z1349,Z5067,Z1349,Z1349⟩,⟨Z2244,(R (R Z5597 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6587,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u4 Z585 4),(R Z4769 u8 8),(R u4 Z585 4),(R u4 Z585 4)⟩,⟨(R u29 Z1471 29),(R (R Z5200 u20 20) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2358 109),(R Z5726 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3493,(R Z7111 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3724,Z7552,(R u4 (R u1 Z36 1) 4)⟩,⟨Z968,Z4906,Z968,Z968⟩,⟨Z1788,(R (R (R Z5339 u20 20) u63 63) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2617 113),Z6058,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z314,(R (R Z4035 u8 8) u120 120),(R Z7722 u64 64),Z314⟩,⟨Z1192,(R Z4994 u103 103),Z1192,Z1192⟩,⟨(R Z2158 u34 34),(R Z5471 u100 100),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z2865 u64 64),Z6388,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z510,(R Z4583 u100 100),(R Z7842 u64 64),Z510⟩,⟨Z1382,(R Z5098 u120 120),Z1382,Z1382⟩,⟨(R u60 Z2261 60),(R Z5623 u102 102),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3207,Z6630,Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4789 u8 8) u20 20) u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5228,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u16 Z2442 16),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3540,Z7207,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R Z7637 u88 88),(R u1 Z99 1)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z4928 u102 102),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u4 Z1837 4),(R (R (R Z5373 u20 20) u100 100) u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u49 Z2688 49),Z6118,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4183,Z7778,(R Z350 u103 103)⟩,⟨Z1254,(R (R Z5017 u100 100) u120 120),Z1254,Z1254⟩,⟨(R u98 Z2180 98),(R (R Z5502 u63 63) u127 127),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z2993 u124 124),(R Z6451 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z541,(R (R Z4691 u63 63) u127 127),Z541,Z541⟩,⟨Z1409,(R (R Z5147 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2306 45),Z5658,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,Z6677,Z3335,Z3335⟩⟩,⟨⟨Z750,(R Z4821 u8 8),Z750,Z750⟩,⟨(R u29 Z1510 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2487 u80 80),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3579,Z7281,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u20 20),Z3832,(R (R Z7666 u64 64) u88 88),(R (R (R u4 Z164 4) u8 8) u20 20)⟩,⟨Z1096,(R Z4947 u20 20),Z1096,Z1096⟩,⟨Z1984,(R (R (R Z5402 u20 20) u63 63) u127 127),Z1984,Z1984⟩,⟨Z2769,Z6198,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z452 65),Z4315,Z7798,(R u65 Z452 65)⟩,⟨Z1322,(R Z5043 u120 120),Z1322,Z1322⟩,⟨Z2221,(R Z5546 u100 100),Z2221,Z2221⟩,⟨(R u60 Z3054 60),(R Z6484 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z561,(R (R Z4743 u8 8) u103 103),Z561,Z561⟩,⟨Z1440,Z5172,Z1440,Z1440⟩,⟨(R u109 Z2323 109),(R (R Z5707 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,(R Z6975 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4851 u8 8) u103 103),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1565 29),(R (R Z5281 u102 102) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3642,(R Z7369 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z7531,(R u1 Z12 1)⟩,⟨Z926,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5312 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z276,(R Z3979 u8 8),(R Z7704 u64 64),Z276⟩,⟨Z1148,Z4979,Z1148,Z1148⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R Z5453 u63 63) u127 127),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,⟨Z2841,(R Z6356 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z498,Z4507,(R Z7826 u64 64),Z498⟩,⟨Z1355,(R (R Z5072 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u60 Z2248 60),Z5601,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6594,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z607,(R (R Z4774 u8 8) u100 100),Z607,Z607⟩,⟨(R u29 Z1477 29),(R (R (R Z5207 u20 20) u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3501,Z7126,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R Z7565 u64 64),(R u1 Z43 1)⟩,⟨Z972,(R Z4912 u102 102),Z972,Z972⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R Z5347 u20 20),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u60 Z2639 60),Z6078,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4057 u20 20),Z7728,(R Z321 u8 8)⟩,⟨(R Z1197 u88 88),Z5000,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2162 u34 34),(R (R Z5477 u102 102) u120 120),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u113 Z2927 113),Z6414,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,(R Z4603 u102 102),(R Z7847 u64 64),Z519⟩,⟨Z1388,(R Z5111 u120 120),Z1388,Z1388⟩,⟨Z2275,Z5633,Z2275,Z2275⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6640,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z684 16),(R (R Z4797 u8 8) u20 20),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1497 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2466,(R (R (R Z5764 u100 100) u103 103) u120 120),Z2466,Z2466⟩,⟨Z3546,(R Z7233 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R Z7641 u88 88),(R u1 Z103 1)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4932,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u45 Z1873 45),(R (R (R Z5378 u20 20) u100 100) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2714 113),Z6142,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4211,Z7783,(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u29 Z1267 29),(R Z5023 u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2197,(R (R Z5520 u63 63) u127 127),Z2197,Z2197⟩,⟨(R Z2998 u124 124),(R Z6466 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z545,(R (R (R Z4719 u63 63) u120 120) u127 127),Z545,Z545⟩,⟨Z1413,(R Z5155 u100 100),Z1413,Z1413⟩,⟨(R u45 Z2310 45),(R Z5670 u100 100),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3352,Z6683,Z3352,Z3352⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4828 u8 8) u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1530 93),Z5261,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,(R Z7286 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3858,(R Z7671 u88 88),Z194⟩,⟨Z1111,Z4954,Z1111,Z1111⟩,⟨Z2001,(R (R Z5408 u20 20) u120 120),Z2001,Z2001⟩,⟨(R (R Z2783 u102 102) u120 120),Z6217,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z465,Z4343,Z7806,Z465⟩,⟨Z1329,Z5049,Z1329,Z1329⟩,⟨Z2225,(R Z5560 u103 103),Z2225,Z2225⟩,⟨(R u60 Z3061 60),Z6498,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z565,(R Z4749 u8 8),Z565,Z565⟩,⟨Z1447,(R Z5179 u120 120),Z1447,Z1447⟩,⟨Z2329,(R Z5712 u100 100),Z2329,Z2329⟩,⟨Z3452,Z7004,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4857 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5288 u103 103) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3651,Z7379,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z7540,(R u65 Z21 65)⟩,⟨Z933,(R (R (R Z4893 u8 8) u63 63) u127 127),Z933,Z933⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R Z5318 u20 20) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2603 113),Z5935,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,(R Z4007 u8 8),Z7712,Z287⟩,⟨Z1158,(R Z4983 u103 103),Z1158,Z1158⟩,⟨(R u45 Z2089 45),Z5458,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2847,Z6369,Z2847,Z2847⟩⟩,⟨⟨Z502,Z4535,(R Z7832 u64 64),Z502⟩,⟨Z1359,(R (R Z5079 u20 20) u102 102),Z1359,Z1359⟩,⟨(R u60 Z2252 60),(R (R Z5608 u100 100) u102 102),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3180 u64 64),(R Z6600 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4779 u8 8),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1485 93),Z5215,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R (R Z5737 u63 63) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3527,Z7156,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,Z7606,(R u65 Z69 65)⟩,⟨Z984,(R Z4917 u120 120),Z984,Z984⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5352 u20 20),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6086,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z329,(R Z4081 u100 100),Z7769,Z329⟩,⟨Z1203,(R Z5004 u103 103),Z1203,Z1203⟩,⟨(R u98 Z2170 98),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2946,Z6426,Z2946,Z2946⟩⟩,⟨⟨Z528,(R Z4623 u103 103),(R Z7852 u64 64),Z528⟩,⟨Z1395,(R Z5123 u120 120),Z1395,Z1395⟩,⟨(R (R Z2292 u100 100) u124 124),Z5645,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6658,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z714,(R Z4802 u8 8),Z714,Z714⟩,⟨(R u29 Z1502 29),Z5240,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2473,(R Z5772 u100 100),Z2473,Z2473⟩,⟨Z3564,Z7258,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,(R Z7655 u88 88),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),(R Z4938 u20 20),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1940,(R (R (R Z5386 u20 20) u102 102) u120 120),Z1940,Z1940⟩,⟨Z2743,Z6154,Z2743,Z2743⟩⟩,⟨⟨Z406,Z4227,Z7789,Z406⟩,⟨(R u93 Z1292 93),(R Z5030 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2210,(R Z5533 u102 102),Z2210,Z2210⟩,⟨Z3015,(R Z6474 u88 88),Z3015,Z3015⟩⟩,⟨⟨Z550,(R (R Z4735 u8 8) u20 20),Z550,Z550⟩,⟨Z1419,(R Z5159 u102 102),Z1419,Z1419⟩,⟨(R u109 Z2315 109),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,Z6696,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R Z4837 u8 8) u63 63) u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1534 93),Z5266,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R Z7292 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3863,(R Z7676 u88 88),(R u65 Z226 65)⟩,⟨Z1119,(R Z4958 u103 103),Z1119,Z1119⟩,⟨Z2032,(R (R (R (R Z5414 u20 20) u63 63) u120 120) u127 127),Z2032,Z2032⟩,⟨Z2787,Z6224,Z2787,Z2787⟩⟩,⟨⟨Z475,(R (R Z4367 u63 63) u127 127),(R Z7811 u64 64),Z475⟩,⟨Z1335,(R (R Z5056 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2235,Z5575,Z2235,Z2235⟩,⟨(R u60 Z3068 60),Z6572,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R Z4754 u8 8),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨Z1456,(R (R Z5186 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u45 Z2333 45),(R (R Z5717 u102 102) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,Z7019,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4862 u8 8) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R Z5294 u120 120),Z1606,Z1606⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z5842 u63 63) u127 127),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3656,(R Z7387 u64 64),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,Z7544,(R u65 Z26 65)⟩,⟨(R Z957 u20 20),(R (R (R (R Z4900 u8 8) u63 63) u120 120) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1765,(R (R (R Z5326 u20 20) u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6046,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4019 u8 8) u103 103),Z7716,(R Z297 u102 102)⟩,⟨Z1169,(R (R Z4990 u63 63) u127 127),Z1169,Z1169⟩,⟨(R u109 Z2122 109),(R (R Z5465 u100 100) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2856,Z6380,Z2856,Z2856⟩⟩,⟨⟨Z506,(R (R Z4555 u100 100) u102 102),Z7838,Z506⟩,⟨Z1368,(R (R (R Z5087 u20 20) u63 63) u127 127),Z1368,Z1368⟩,⟨(R u60 Z2256 60),(R Z5615 u100 100),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3195,Z6612,Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4784 u8 8) u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R (R Z5746 u63 63) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3533,Z7177,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R Z7629 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1017,Z4923,Z1017,Z1017⟩,⟨(R u4 Z1827 4),(R (R Z5365 u20 20) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6102,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z340,(R Z4151 u100 100),Z7774,Z340⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5011 u63 63) u127 127),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u98 Z2176 98),(R (R Z5493 u63 63) u127 127),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u60 Z2962 60),Z6436,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z534,Z4655,Z534,Z534⟩,⟨Z1403,(R Z5139 u102 102),Z1403,Z1403⟩,⟨(R u45 Z2299 45),(R (R Z5652 u63 63) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,(R Z6671 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4809 u8 8) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2483 u80 80),(R (R (R Z5778 u63 63) u100 100) u127 127),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3572,Z7269,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3828,(R Z7662 u88 88),(R Z139 u68 68)⟩,⟨(R u93 Z1082 93),(R (R Z4942 u20 20) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),Z1948,Z1948⟩,⟨Z2749,Z6178,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4251 u63 63) u127 127),Z7794,(R u65 Z440 65)⟩,⟨Z1309,Z5037,Z1309,Z1309⟩,⟨Z2214,(R Z5538 u120 120),Z2214,Z2214⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6479 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R Z4739 u8 8),Z557,Z557⟩,⟨(R u60 Z1426 60),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2319 109),(R (R Z5697 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,Z6912,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z789 16),(R Z4844 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1554 29),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3617,(R Z7339 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z244,Z3873,(R Z7680 u88 88),Z244⟩,⟨Z1138,(R (R Z4965 u63 63) u127 127),Z1138,Z1138⟩,⟨Z2038,(R (R Z5430 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2806,(R Z6246 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z483,(R (R Z4419 u63 63) u127 127),Z7818,Z483⟩,⟨Z1345,(R Z5063 u100 100),Z1345,Z1345⟩,⟨Z2239,(R (R (R Z5583 u63 63) u120 120) u127 127),Z2239,Z2239⟩,⟨(R u60 Z3076 60),Z6580,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u4 Z579 4),(R Z4761 u8 8),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R Z1463 u124 124),(R Z5193 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2337 45),(R (R Z5721 u102 102) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3472,Z7087,Z3472,Z3472⟩⟩,⟨⟨Z900,(R (R Z4869 u8 8) u102 102),Z900,Z900⟩,⟨Z1645,(R Z5299 u120 120),Z1645,Z1645⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3675,Z7395,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R Z7505 u88 88),(R u1 Z4 1)⟩,⟨Z920,(R (R Z4878 u8 8) u103 103),Z920,Z920⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5306 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3878,(R (R Z7686 u64 64) u88 88),Z267⟩,⟨(R Z1145 u88 88),Z4973,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2055 u8 8),Z5441,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6350,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z492,(R (R Z4467 u63 63) u127 127),Z7823,Z492⟩,⟨Z1350,Z5068,Z1350,Z1350⟩,⟨(R u60 Z2245 60),(R Z5598 u100 100),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6588,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z594,(R Z4770 u8 8),Z594,Z594⟩,⟨(R u29 Z1472 29),(R Z5201 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),(R Z5727 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3495,(R Z7114 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,Z7559,(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,Z4907,Z969,Z969⟩,⟨Z1789,(R Z5340 u20 20),Z1789,Z1789⟩,⟨Z2626,Z6066,Z2626,Z2626⟩⟩,⟨⟨Z315,(R Z4043 u8 8),Z7724,Z315⟩,⟨Z1193,Z4996,Z1193,Z1193⟩,⟨Z2159,(R (R (R Z5472 u63 63) u100 100) u127 127),Z2159,Z2159⟩,⟨(R Z2866 u64 64),(R Z6400 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z511,(R (R (R Z4586 u63 63) u100 100) u127 127),Z7844,Z511⟩,⟨Z1383,(R (R Z5101 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u60 Z2262 60),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3208,Z6632,Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4790 u8 8) u20 20) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5230,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u16 Z2450 16),(R (R (R Z5757 u100 100) u102 102) u120 120),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3542,Z7211,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R Z7638 u88 88),(R u1 Z100 1)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4929 u103 103),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u4 Z1838 4),(R (R Z5375 u20 20) u100 100),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2705,(R Z6122 u88 88),Z2705,Z2705⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4187 u63 63) u127 127),Z7780,(R Z351 u103 103)⟩,⟨(R u29 Z1255 29),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u98 Z2182 98),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R Z2994 u124 124),(R Z6458 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z542,Z4703,Z542,Z542⟩,⟨Z1410,(R Z5150 u100 100),Z1410,Z1410⟩,⟨(R u45 Z2307 45),(R (R Z5662 u63 63) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3337,Z6678,Z3337,Z3337⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4822 u8 8) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5258 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3585,(R Z7282 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u20 20),Z3842,(R Z7667 u88 88),(R (R u4 Z165 4) u20 20)⟩,⟨Z1101,(R (R Z4948 u20 20) u120 120),Z1101,Z1101⟩,⟨Z1996,(R (R Z5404 u20 20) u120 120),Z1996,Z1996⟩,⟨Z2778,Z6204,Z2778,Z2778⟩⟩,⟨⟨Z455,Z4319,(R Z7802 u64 64),Z455⟩,⟨Z1323,Z5045,Z1323,Z1323⟩,⟨Z2222,(R (R (R Z5550 u63 63) u100 100) u127 127),Z2222,Z2222⟩,⟨(R u60 Z3055 60),(R Z6486 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z562,(R Z4744 u8 8),Z562,Z562⟩,⟨Z1442,(R Z5174 u120 120),Z1442,Z1442⟩,⟨(R u109 Z2324 109),(R (R Z5708 u100 100) u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,(R Z6978 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4852 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1567 29),(R Z5283 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R (R Z5824 u103 103) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3644,Z7375,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,Z7534,(R u1 Z18 1)⟩,⟨Z930,(R Z4884 u8 8),Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5313 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z5868 u63 63) u127 127),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z281,(R Z3983 u8 8),Z7708,Z281⟩,⟨Z1149,Z4980,Z1149,Z1149⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z5454 u100 100),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z2843,Z6358,Z2843,Z2843⟩⟩,⟨⟨Z499,(R (R Z4511 u63 63) u127 127),Z7828,Z499⟩,⟨Z1356,(R Z5074 u20 20),Z1356,Z1356⟩,⟨Z2249,(R Z5604 u120 120),Z2249,Z2249⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6595,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4775 u8 8) u102 102),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1479 29),Z5208,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2382,Z5732,Z2382,Z2382⟩,⟨Z3503,Z7152,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R Z7567 u88 88),(R u65 Z66 65)⟩,⟨Z979,(R Z4913 u103 103),Z979,Z979⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z5348 u20 20) u120 120),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u60 Z2645 60),Z6080,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4059 u20 20),Z7730,(R Z323 u8 8)⟩,⟨(R Z1198 u88 88),(R (R Z5001 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u98 Z2164 98),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u113 Z2928 113),Z6416,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,(R (R Z4607 u102 102) u120 120),(R Z7848 u64 64),Z522⟩,⟨Z1389,(R (R Z5114 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2281,(R (R Z5637 u63 63) u127 127),Z2281,Z2281⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6652 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z685 16),(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1499 93),Z5236,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2467,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2467,Z2467⟩,⟨Z3547,(R Z7234 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R (R Z7642 u64 64) u88 88),(R u1 Z104 1)⟩,⟨Z1042,(R Z4933 u120 120),Z1042,Z1042⟩,⟨(R u45 Z1879 45),(R (R Z5380 u20 20) u100 100),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),Z6146,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4215 u100 100),Z7785,(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1281 93),(R (R Z5025 u102 102) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,Z5526,Z2198,Z2198⟩,⟨Z2999,(R Z6468 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z546,(R (R Z4731 u63 63) u127 127),Z546,Z546⟩,⟨Z1414,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1414,Z1414⟩,⟨(R u45 Z2312 45),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3353,Z6684,Z3353,Z3353⟩⟩,⟨⟨Z776,(R (R Z4830 u8 8) u103 103),Z776,Z776⟩,⟨(R u93 Z1531 93),Z5262,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z5797 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3594,Z7287,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3859,(R (R Z7672 u64 64) u88 88),(R u1 Z195 1)⟩,⟨Z1114,Z4955,Z1114,Z1114⟩,⟨Z2003,(R Z5410 u20 20),Z2003,Z2003⟩,⟨(R (R Z2784 u102 102) u120 120),Z6218,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z469,Z4351,(R Z7807 u64 64),Z469⟩,⟨Z1330,(R (R Z5050 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2229,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2229,Z2229⟩,⟨(R u60 Z3062 60),Z6514,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z4750 u8 8) u63 63) u127 127),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1450,(R (R Z5182 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u45 Z2330 45),(R (R Z5713 u100 100) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3454,Z7006,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5290 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z5833 u103 103) u120 120),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3652,Z7381,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,Z7541,(R u65 Z22 65)⟩,⟨Z934,(R Z4896 u8 8),Z934,Z934⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z5322 u20 20),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2604 113),Z6030,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,(R (R Z4010 u8 8) u100 100),Z7713,Z290⟩,⟨Z1160,Z4984,Z1160,Z1160⟩,⟨(R u109 Z2110 109),(R Z5460 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2850,Z6370,Z2850,Z2850⟩⟩,⟨⟨Z503,Z4547,Z7833,Z503⟩,⟨Z1360,(R Z5081 u20 20),Z1360,Z1360⟩,⟨Z2253,(R Z5610 u100 100),Z2253,Z2253⟩,⟨(R Z3181 u64 64),Z6601,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R Z4780 u8 8) u120 120),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1486 93),Z5216,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2393 45),Z5741,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3528,Z7165,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3759,Z7613,(R u98 (R u65 Z70 65) 98)⟩,⟨Z985,(R (R Z4920 u63 63) u127 127),Z985,Z985⟩,⟨Z1824,(R (R Z5353 u20 20) u100 100),Z1824,Z1824⟩,⟨(R (R Z2677 u100 100) u120 120),Z6089,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z331,(R Z4083 u100 100),Z7770,Z331⟩,⟨Z1205,Z5006,Z1205,Z1205⟩,⟨(R u98 Z2171 98),Z5488,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2953,Z6428,Z2953,Z2953⟩⟩,⟨⟨Z530,(R Z4627 u103 103),Z530,Z530⟩,⟨Z1396,(R (R Z5126 u63 63) u127 127),Z1396,Z1396⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z5646 u63 63) u127 127),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6660,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4804 u8 8) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),Z5242,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2475,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2475,Z2475⟩,⟨Z3566,Z7260,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R Z7656 u88 88),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R Z4939 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u34 34),(R (R Z5388 u20 20) u102 102),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2744,Z6155,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z408 1),Z4235,(R Z7790 u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),(R (R Z5032 u103 103) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2211,(R Z5534 u103 103),Z2211,Z2211⟩,⟨Z3045,(R Z6475 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z551,(R Z4736 u8 8),Z551,Z551⟩,⟨(R u60 Z1420 60),(R Z5160 u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2316 109),Z5688,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3363,(R Z6700 u64 64),Z3363,Z3363⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4839 u8 8) u100 100),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1535 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,Z7312,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3864,(R (R Z7677 u64 64) u88 88),(R u65 Z227 65)⟩,⟨Z1120,Z4960,Z1120,Z1120⟩,⟨Z2033,(R (R (R Z5417 u20 20) u63 63) u127 127),Z2033,Z2033⟩,⟨Z2791,(R Z6232 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z478,(R Z4385 u102 102),Z7812,Z478⟩,⟨Z1336,(R Z5057 u20 20),Z1336,Z1336⟩,⟨Z2236,(R (R Z5576 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u60 Z3072 60),Z6574,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u4 Z573 4),(R Z4757 u8 8),(R u4 Z573 4),(R u4 Z573 4)⟩,⟨Z1460,(R Z5188 u120 120),Z1460,Z1460⟩,⟨(R u45 Z2334 45),(R Z5718 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,Z7028,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4863 u8 8) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1620 16),Z5296,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2555 113),(R Z5843 u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3671,Z7389,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,Z7546,(R u65 Z28 65)⟩,⟨(R Z959 u20 20),(R (R (R Z4903 u8 8) u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1770,(R (R Z5330 u20 20) u100 100),Z1770,Z1770⟩,⟨(R u113 Z2614 113),Z6048,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4023 u8 8),(R Z7717 u64 64),(R Z298 u102 102)⟩,⟨Z1172,Z4991,Z1172,Z1172⟩,⟨(R Z2133 u97 97),(R Z5466 u100 100),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2859,Z6382,Z2859,Z2859⟩⟩,⟨⟨Z507,(R (R Z4559 u100 100) u103 103),(R Z7839 u64 64),Z507⟩,⟨Z1369,Z5089,Z1369,Z1369⟩,⟨(R u60 Z2258 60),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3197,Z6616,Z3197,Z3197⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4785 u8 8) u20 20),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1490 93),Z5224,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),(R Z5748 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3534,Z7179,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,Z7630,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1019,Z4924,Z1019,Z1019⟩,⟨(R u4 Z1828 4),(R Z5368 u20 20),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2681,Z6106,Z2681,Z2681⟩⟩,⟨⟨Z343,(R Z4155 u102 102),(R Z7775 u64 64),Z343⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5014 u100 100),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u98 Z2177 98),(R (R Z5498 u63 63) u127 127),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2965,Z6444,Z2965,Z2965⟩⟩,⟨⟨Z536,(R Z4659 u120 120),Z536,Z536⟩,⟨Z1406,Z5142,Z1406,Z1406⟩,⟨(R u45 Z2301 45),(R Z5653 u100 100),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3320,(R Z6672 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z722,(R Z4811 u8 8),Z722,Z722⟩,⟨(R u29 Z1507 29),Z5251,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2484 u80 80),(R Z5781 u100 100),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3574,Z7274,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3829,(R Z7663 u88 88),(R u4 Z156 4)⟩,⟨(R u93 Z1083 93),(R (R Z4943 u20 20) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1949 u34 34),(R Z5398 u20 20),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2750,Z6180,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4274 u20 20) u100 100),(R Z7795 u64 64),(R u65 Z441 65)⟩,⟨Z1315,(R Z5038 u120 120),Z1315,Z1315⟩,⟨Z2217,Z5540,Z2217,Z2217⟩,⟨(R Z3049 u124 124),(R Z6480 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z558,(R Z4740 u8 8),Z558,Z558⟩,⟨(R u60 Z1429 60),(R Z5165 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2320 109),Z5700,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z790 16),(R (R (R Z4848 u8 8) u63 63) u127 127),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1555 29),(R Z5278 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),Z2522,Z2522⟩,⟨Z3618,(R Z7341 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z247,Z3874,(R (R Z7681 u64 64) u88 88),Z247⟩,⟨Z1140,Z4968,Z1140,Z1140⟩,⟨Z2041,(R Z5433 u100 100),Z2041,Z2041⟩,⟨Z2810,Z6258,Z2810,Z2810⟩⟩,⟨⟨Z486,Z4427,Z7819,Z486⟩,⟨Z1346,(R Z5064 u102 102),Z1346,Z1346⟩,⟨Z2240,(R (R Z5586 u63 63) u127 127),Z2240,Z2240⟩,⟨(R (R u60 Z3077 60) u64 64),Z6582,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u4 Z580 4),(R Z4763 u8 8),(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R Z1464 u124 124),(R Z5194 u20 20),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2338 45),(R Z5723 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,Z7100,Z3488,Z3488⟩⟩,⟨⟨Z901,(R (R (R Z4872 u8 8) u102 102) u120 120),Z901,Z901⟩,⟨(R (R Z1653 u80 80) u88 88),Z5301,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,(R (R Z5852 u63 63) u127 127),Z2575,Z2575⟩,⟨Z3677,(R Z7396 u64 64),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R Z7508 u88 88),(R u1 Z6 1)⟩,⟨Z921,(R (R (R Z4879 u8 8) u103 103) u120 120),Z921,Z921⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5308 u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R Z5862 u63 63) u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3879,(R (R Z7687 u64 64) u88 88),(R Z268 u8 8)⟩,⟨Z1146,(R Z4975 u120 120),Z1146,Z1146⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R Z5442 u63 63) u127 127),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6352,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z496,(R Z4479 u102 102),Z7824,Z496⟩,⟨Z1353,(R Z5069 u120 120),Z1353,Z1353⟩,⟨Z2246,(R Z5599 u102 102),Z2246,Z2246⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6590,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z595,(R Z4771 u8 8),Z595,Z595⟩,⟨(R u29 Z1473 29),(R Z5203 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),(R (R Z5728 u103 103) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3498,(R (R Z7117 u64 64) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R Z7560 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z4910,Z970,Z970⟩,⟨Z1791,(R Z5341 u20 20),Z1791,Z1791⟩,⟨Z2628,Z6072,Z2628,Z2628⟩⟩,⟨⟨Z316,(R (R (R Z4047 u8 8) u63 63) u127 127),Z7725,Z316⟩,⟨(R Z1195 u88 88),Z4997,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2160 u34 34),(R Z5474 u102 102),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2893,(R Z6402 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z512,(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7845 u64 64),Z512⟩,⟨Z1384,Z5104,Z1384,Z1384⟩,⟨Z2269,(R Z5627 u103 103),Z2269,Z2269⟩,⟨Z3209,Z6634,Z3209,Z3209⟩⟩,⟨⟨Z671,(R (R Z4792 u8 8) u20 20),Z671,Z671⟩,⟨(R u93 Z1495 93),(R Z5231 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u16 Z2453 16),(R (R Z5759 u100 100) u102 102),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3543,Z7223,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R Z7639 u88 88),(R u1 Z101 1)⟩,⟨(R Z1039 u68 68),Z4930,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1839 u34 34),(R (R Z5376 u20 20) u100 100),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2708 113),Z6134,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4195,(R Z7781 u64 64),(R Z352 u103 103)⟩,⟨(R u29 Z1260 29),(R (R Z5021 u102 102) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2185,(R (R Z5508 u63 63) u127 127),Z2185,Z2185⟩,⟨(R Z2995 u124 124),(R Z6460 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z543,(R (R Z4707 u63 63) u127 127),Z543,Z543⟩,⟨Z1411,(R Z5152 u100 100),Z1411,Z1411⟩,⟨(R u45 Z2308 45),(R Z5667 u100 100),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3339,Z6681,Z3339,Z3339⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4825 u8 8) u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5259 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),(R (R Z5791 u102 102) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3586,Z7284,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u20 20),Z3847,(R Z7668 u88 88),(R (R (R u4 Z166 4) u8 8) u20 20)⟩,⟨Z1107,(R Z4950 u20 20),Z1107,Z1107⟩,⟨Z1998,(R Z5406 u20 20),Z1998,Z1998⟩,⟨(R (R Z2781 u102 102) u120 120),Z6210,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z459,Z4323,Z7803,Z459⟩,⟨Z1327,(R (R Z5046 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2223,(R Z5553 u102 102),Z2223,Z2223⟩,⟨(R u60 Z3056 60),(R Z6488 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z563,(R Z4746 u8 8),Z563,Z563⟩,⟨Z1444,(R (R Z5177 u63 63) u127 127),Z1444,Z1444⟩,⟨(R u109 Z2326 109),(R Z5710 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,(R Z6979 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4854 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3645,(R Z7376 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R Z7538 u64 64),(R u65 Z19 65)⟩,⟨Z931,(R Z4887 u8 8),Z931,Z931⟩,⟨(R u98 Z1758 98),(R Z5316 u20 20),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u49 Z2591 49),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z284,(R Z3991 u8 8),Z7710,Z284⟩,⟨Z1154,(R Z4981 u100 100),Z1154,Z1154⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5455 u102 102),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2844,Z6366,Z2844,Z2844⟩⟩,⟨⟨Z500,(R Z4519 u102 102),Z7830,Z500⟩,⟨Z1357,(R Z5075 u20 20),Z1357,Z1357⟩,⟨(R u60 Z2250 60),Z5606,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3158,Z6596,Z3158,Z3158⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z4776 u8 8) u103 103),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 Z1483 29),Z5211,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),(R Z5734 u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,Z7153,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R Z7571 u88 88),(R u65 Z67 65)⟩,⟨Z980,Z4915,Z980,Z980⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z5350 u20 20),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R Z2651 u20 20),Z6082,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z325 u8 8),Z4065,(R Z7731 u64 64),(R Z325 u8 8)⟩,⟨(R Z1199 u88 88),(R Z5002 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2165,(R Z5483 u103 103),Z2165,Z2165⟩,⟨(R u113 Z2934 113),Z6420,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z524,(R Z4615 u102 102),(R Z7850 u64 64),Z524⟩,⟨Z1392,(R Z5117 u100 100),Z1392,Z1392⟩,⟨(R (R Z2289 u100 100) u124 124),Z5638,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6654,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4799 u8 8),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1500,(R Z5238 u102 102),Z1500,Z1500⟩,⟨Z2469,(R Z5769 u100 100),Z2469,Z2469⟩,⟨Z3550,(R Z7235 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R Z7653 u88 88),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z4935,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1886 45),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2734,Z6148,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R Z4219 u102 102),(R Z7786 u64 64),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1286 93),(R Z5027 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2204,(R (R Z5531 u63 63) u127 127),Z2204,Z2204⟩,⟨(R u60 Z3007 60),(R Z6470 u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z547,(R Z4733 u8 8),Z547,Z547⟩,⟨Z1416,(R (R Z5157 u102 102) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R Z5675 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3355,(R Z6688 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z778 16),(R Z4831 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1532 93),Z5263,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R (R Z5798 u102 102) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3595,Z7288,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z218,Z3860,(R Z7673 u88 88),Z218⟩,⟨Z1116,(R Z4956 u100 100),Z1116,Z1116⟩,⟨Z2030,(R (R (R Z5411 u20 20) u63 63) u127 127),Z2030,Z2030⟩,⟨(R Z2785 u102 102),Z6219,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z471,(R Z4355 u120 120),Z7808,Z471⟩,⟨Z1332,(R Z5052 u120 120),Z1332,Z1332⟩,⟨Z2230,(R (R Z5571 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u60 Z3066 60),Z6527,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u4 Z567 4),(R Z4751 u8 8),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1451,(R Z5183 u120 120),Z1451,Z1451⟩,⟨(R u45 Z2331 45),(R Z5715 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,(R Z7008 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4859 u8 8) u100 100) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3653,(R Z7382 u64 64),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,Z7542,(R u65 Z24 65)⟩,⟨Z936,(R (R (R Z4897 u8 8) u63 63) u127 127),Z936,Z936⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R Z5323 u20 20) u120 120),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2605 113),Z6034,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4011 u8 8) u100 100),Z7714,(R Z295 u102 102)⟩,⟨Z1165,(R Z4987 u120 120),Z1165,Z1165⟩,⟨(R u109 Z2115 109),(R (R Z5463 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2852,Z6374,Z2852,Z2852⟩⟩,⟨⟨Z504,(R (R Z4549 u63 63) u127 127),Z7835,Z504⟩,⟨Z1362,(R Z5083 u20 20),Z1362,Z1362⟩,⟨(R u60 Z2254 60),(R Z5612 u100 100),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3182 u64 64),Z6603,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z618,(R Z4782 u8 8),Z618,Z618⟩,⟨(R u93 Z1487 93),(R Z5218 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),(R (R Z5742 u63 63) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3530,(R Z7169 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3760,Z7614,(R u98 (R u65 Z71 65) 98)⟩,⟨Z986,(R Z4921 u20 20),Z986,Z986⟩,⟨(R u4 Z1825 4),(R (R Z5363 u20 20) u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6090,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z332,Z4115,Z7771,Z332⟩,⟨Z1210,Z5007,Z1210,Z1210⟩,⟨(R u98 Z2173 98),Z5489,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u60 Z2958 60),Z6430,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z531,(R Z4643 u103 103),Z531,Z531⟩,⟨Z1400,(R (R Z5137 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u45 Z2297 45),(R Z5648 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,Z6662,Z3317,Z3317⟩⟩,⟨⟨(R Z719 u80 80),(R Z4806 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1504 29),(R Z5243 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2478,(R (R Z5775 u100 100) u120 120),Z2478,Z2478⟩,⟨Z3569,Z7261,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R (R Z7659 u64 64) u88 88),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R Z4940 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u34 34),(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2746,Z6156,Z2746,Z2746⟩⟩,⟨⟨(R u1 Z420 1),Z4245,Z7792,(R u1 Z420 1)⟩,⟨Z1304,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1304,Z1304⟩,⟨Z2212,Z5535,Z2212,Z2212⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6476 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z555,(R Z4737 u8 8),Z555,Z555⟩,⟨(R u60 Z1423 60),(R (R Z5161 u102 102) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2317 109),(R (R Z5692 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3368,(R Z6708 u64 64),Z3368,Z3368⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4840 u8 8) u102 102),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1536 93),(R (R Z5268 u100 100) u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2514 113),(R (R Z5807 u102 102) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,(R Z7332 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3866,(R Z7678 u88 88),(R u65 Z232 65)⟩,⟨Z1128,(R Z4962 u120 120),Z1128,Z1128⟩,⟨Z2035,Z5418,Z2035,Z2035⟩,⟨Z2797,Z6238,Z2797,Z2797⟩⟩,⟨⟨Z480,(R Z4387 u102 102),Z7813,Z480⟩,⟨Z1337,Z5059,Z1337,Z1337⟩,⟨Z2237,Z5579,Z2237,Z2237⟩,⟨(R (R u60 Z3074 60) u64 64),Z6576,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u4 Z574 4),(R (R Z4759 u8 8) u102 102),(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R Z1461 u124 124),(R (R (R Z5189 u63 63) u120 120) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2335 45),(R Z5719 u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,Z7029,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4864 u8 8) u100 100) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1623 16),(R (R Z5297 u63 63) u127 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z5845,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3672,Z7390,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3721,Z7547,(R (R u65 Z34 65) u97 97)⟩,⟨(R Z960 u20 20),Z4904,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1772,(R Z5335 u20 20),Z1772,Z1772⟩,⟨(R u113 Z2615 113),Z6050,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4029 u8 8),Z7720,(R Z299 u102 102)⟩,⟨Z1187,(R Z4992 u100 100),Z1187,Z1187⟩,⟨Z2136,(R Z5467 u100 100),Z2136,Z2136⟩,⟨(R Z2861 u64 64),Z6384,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z508,(R Z4563 u100 100),Z7840,Z508⟩,⟨Z1374,(R Z5092 u100 100),Z1374,Z1374⟩,⟨(R u60 Z2259 60),(R Z5620 u102 102),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3198,Z6620,Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4786 u8 8) u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5226 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3536,Z7181,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3764,(R Z7631 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1024,Z4926,Z1024,Z1024⟩,⟨Z1835,(R (R Z5369 u20 20) u120 120),Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z6114,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4159 u103 103),Z7776,(R Z348 u103 103)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5015 u100 100),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2178,(R Z5499 u120 120),Z2178,Z2178⟩,⟨Z2971,(R Z6448 u64 64),Z2971,Z2971⟩⟩,⟨⟨Z538,Z4667,Z538,Z538⟩,⟨Z1407,Z5143,Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R Z5654 u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3325,Z6673,Z3325,Z3325⟩⟩,⟨⟨Z724,(R (R (R Z4812 u8 8) u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1508 29),Z5253,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2485 u80 80),(R (R (R Z5782 u63 63) u100 100) u127 127),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3575,Z7275,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u8 8) u20 20),Z3830,(R Z7664 u88 88),(R (R (R u4 Z162 4) u8 8) u20 20)⟩,⟨Z1091,(R (R Z4944 u20 20) u103 103),Z1091,Z1091⟩,⟨(R Z1950 u34 34),(R (R Z5399 u20 20) u120 120),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2753,(R Z6186 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4310 u20 20) u63 63) u127 127),(R Z7796 u64 64),(R u65 Z446 65)⟩,⟨Z1316,Z5040,Z1316,Z1316⟩,⟨Z2219,(R (R Z5541 u63 63) u127 127),Z2219,Z2219⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6481 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z559,(R (R Z4741 u8 8) u100 100),Z559,Z559⟩,⟨(R u60 Z1432 60),(R (R Z5168 u103 103) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2321 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,Z6952,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4849 u8 8) u100 100),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1556 29),(R Z5279 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z5816 u63 63) u102 102) u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3619,Z7351,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z256,Z3875,(R Z7682 u88 88),Z256⟩,⟨(R Z1142 u88 88),(R Z4969 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2042,(R Z5434 u102 102),Z2042,Z2042⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6274,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z488,(R Z4435 u102 102),Z7820,Z488⟩,⟨Z1347,(R Z5065 u103 103),Z1347,Z1347⟩,⟨Z2242,Z5587,Z2242,Z2242⟩,⟨(R (R u60 Z3078 60) u64 64),Z6584,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R Z4766 u8 8),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R Z1465 u124 124),(R Z5195 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2339 45),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3489,(R Z7106 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4874 u8 8) u102 102),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1654 u88 88),(R (R Z5302 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),Z5855,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3679,Z7493,Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3688,Z7514,(R u1 Z7 1)⟩,⟨Z923,(R (R Z4881 u8 8) u103 103),Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z5864 u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z275,Z3881,Z7703,Z275⟩,⟨(R Z1147 u88 88),(R (R Z4978 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5444 u100 100),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6354 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z497,Z4487,Z7825,Z497⟩,⟨Z1354,Z5071,Z1354,Z1354⟩,⟨Z2247,(R Z5600 u103 103),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6592,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z601,(R Z4773 u8 8),Z601,Z601⟩,⟨(R u29 Z1474 29),(R (R Z5204 u20 20) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),(R Z5730 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3500,Z7125,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R Z7563 u64 64),(R u1 Z41 1)⟩,⟨Z971,(R Z4911 u100 100),Z971,Z971⟩,⟨Z1811,(R Z5345 u20 20),Z1811,Z1811⟩,⟨(R u60 Z2633 60),Z6074,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z320,Z4055,(R Z7726 u64 64),Z320⟩,⟨(R Z1196 u88 88),(R Z4998 u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2161 u34 34),(R Z5476 u102 102),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u113 Z2921 113),(R Z6404 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,(R Z4595 u102 102),Z7846,Z518⟩,⟨Z1385,Z5109,Z1385,Z1385⟩,⟨Z2272,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2272,Z2272⟩,⟨Z3306,Z6636,Z3306,Z3306⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4794 u8 8) u20 20),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1496 93),Z5233,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u64 64),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3545,(R Z7227 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R Z7640 u88 88),(R u1 Z102 1)⟩,⟨(R (R Z1040 u68 68) u88 88),Z4931,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1871,(R (R Z5377 u20 20) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6140,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,Z4203,Z7782,Z383⟩,⟨(R u29 Z1261 29),(R Z5022 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,(R Z5512 u102 102),Z2189,Z2189⟩,⟨(R Z2996 u124 124),(R Z6464 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z544,(R Z4715 u120 120),Z544,Z544⟩,⟨Z1412,(R (R Z5153 u100 100) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2309 45),(R (R Z5668 u100 100) u120 120),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3351,Z6682,Z3351,Z3351⟩⟩,⟨⟨(R Z773 u80 80),(R Z4827 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5260 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z5792 u102 102) u103 103) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,Z7285,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u20 20),Z3854,(R Z7669 u88 88),(R (R (R u4 Z167 4) u8 8) u20 20)⟩,⟨Z1108,(R (R (R Z4951 u20 20) u63 63) u127 127),Z1108,Z1108⟩,⟨Z1999,(R (R (R Z5407 u20 20) u63 63) u127 127),Z1999,Z1999⟩,⟨(R Z2782 u120 120),Z6214,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z460,Z4327,Z7804,Z460⟩,⟨Z1328,(R Z5047 u120 120),Z1328,Z1328⟩,⟨Z2224,(R (R (R Z5558 u63 63) u102 102) u127 127),Z2224,Z2224⟩,⟨(R u60 Z3060 60),(R (R Z6492 u64 64) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z564,(R (R Z4747 u8 8) u120 120),Z564,Z564⟩,⟨Z1445,Z5178,Z1445,Z1445⟩,⟨(R u109 Z2328 109),(R Z5711 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,Z6987,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4855 u8 8) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5285 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R (R Z5828 u103 103) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3649,Z7377,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z7539,(R u65 Z20 65)⟩,⟨Z932,(R (R (R Z4888 u8 8) u63 63) u127 127),Z932,Z932⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R Z5317 u20 20) u100 100),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2602 113),(R Z5906 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z285,(R Z3999 u8 8),(R Z7711 u64 64),Z285⟩,⟨Z1155,(R Z4982 u102 102),Z1155,Z1155⟩,⟨(R u45 Z2084 45),(R Z5456 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,Z6368,Z2846,Z2846⟩⟩,⟨⟨Z501,Z4527,(R Z7831 u64 64),Z501⟩,⟨Z1358,(R (R Z5078 u20 20) u100 100),Z1358,Z1358⟩,⟨Z2251,(R (R Z5607 u63 63) u127 127),Z2251,Z2251⟩,⟨(R Z3179 u64 64),(R Z6599 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4777 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5213 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2384 45),Z5736,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3506,Z7154,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3756,(R (R Z7577 u64 64) u88 88),(R u98 (R u65 Z68 65) 98)⟩,⟨Z983,Z4916,Z983,Z983⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R (R Z5351 u20 20) u63 63) u127 127),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6084,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z328,Z4074,(R Z7732 u64 64),Z328⟩,⟨Z1200,(R Z5003 u102 102),Z1200,Z1200⟩,⟨Z2166,(R (R Z5484 u103 103) u120 120),Z2166,Z2166⟩,⟨(R u113 Z2939 113),Z6424,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z525,(R (R (R Z4619 u63 63) u102 102) u127 127),(R Z7851 u64 64),Z525⟩,⟨Z1394,Z5122,Z1394,Z1394⟩,⟨(R Z2291 u124 124),(R (R Z5642 u63 63) u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6656,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z696,(R Z4801 u8 8),Z696,Z696⟩,⟨(R u29 Z1501 29),(R Z5239 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2472,(R (R Z5770 u100 100) u120 120),Z2472,Z2472⟩,⟨Z3563,Z7241,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3801,(R Z7654 u88 88),(R u65 Z126 65)⟩,⟨(R u29 Z1056 29),(R (R Z4936 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R Z5385 u20 20) u102 102),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨Z2737,Z6150,Z2737,Z2737⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R Z4223 u103 103),Z7788,(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1287 93),(R (R (R Z5028 u63 63) u102 102) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,(R Z5532 u100 100),Z2209,Z2209⟩,⟨(R u60 Z3009 60),(R Z6472 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z548,(R Z4734 u8 8),Z548,Z548⟩,⟨(R u60 Z1417 60),(R Z5158 u102 102),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),(R (R (R Z5679 u63 63) u102 102) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,Z6695,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z780 16),(R Z4836 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1533 93),(R Z5264 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),(R Z5800 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3596,(R Z7291 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3861,(R Z7674 u88 88),(R u65 Z221 65)⟩,⟨Z1117,(R Z4957 u102 102),Z1117,Z1117⟩,⟨Z2031,(R (R Z5413 u20 20) u120 120),Z2031,Z2031⟩,⟨(R (R Z2786 u102 102) u120 120),Z6222,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z472,Z4363,Z7810,Z472⟩,⟨Z1333,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1333,Z1333⟩,⟨Z2232,Z5572,Z2232,Z2232⟩,⟨(R u60 Z3067 60),(R Z6532 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z568,(R Z4753 u8 8),Z568,Z568⟩,⟨Z1453,Z5185,Z1453,Z1453⟩,⟨(R u45 Z2332 45),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,Z7017,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4861 u8 8) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5292,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3654,Z7386,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,Z7543,(R u65 Z25 65)⟩,⟨Z954,(R (R Z4899 u8 8) u120 120),Z954,Z954⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5325 u20 20),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u113 Z2612 113),Z6038,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4015 u8 8) u102 102),Z7715,(R Z296 u102 102)⟩,⟨Z1167,Z4989,Z1167,Z1167⟩,⟨(R u109 Z2116 109),(R (R Z5464 u100 100) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2853,Z6378,Z2853,Z2853⟩⟩,⟨⟨Z505,(R (R Z4551 u63 63) u127 127),(R Z7836 u64 64),Z505⟩,⟨Z1363,(R (R Z5084 u20 20) u120 120),Z1363,Z1363⟩,⟨Z2255,(R (R Z5613 u100 100) u120 120),Z2255,Z2255⟩,⟨Z3183,Z6608,Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4783 u8 8) u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z5220,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2397 45),Z5745,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3531,(R Z7172 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z7625,Z88⟩,⟨Z988,Z4922,Z988,Z988⟩,⟨Z1826,(R (R Z5364 u20 20) u102 102),Z1826,Z1826⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z6100 u64 64),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z334,(R (R Z4119 u63 63) u127 127),Z7772,Z334⟩,⟨Z1216,(R Z5008 u120 120),Z1216,Z1216⟩,⟨Z2174,(R Z5490 u120 120),Z2174,Z2174⟩,⟨(R u60 Z2959 60),Z6434,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z533,(R (R (R Z4647 u63 63) u103 103) u127 127),Z533,Z533⟩,⟨Z1402,(R Z5138 u100 100),Z1402,Z1402⟩,⟨(R u45 Z2298 45),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3318,Z6668,Z3318,Z3318⟩⟩,⟨⟨(R Z720 u80 80),(R Z4808 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),Z5245,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2482,(R Z5777 u100 100),Z2482,Z2482⟩,⟨Z3570,Z7267,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R Z7661 u88 88),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R Z4941 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1947 u34 34),(R (R (R Z5393 u20 20) u103 103) u120 120),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2748,Z6170,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z4247,(R Z7793 u64 64),(R u65 Z434 65)⟩,⟨Z1307,Z5036,Z1307,Z1307⟩,⟨Z2213,Z5537,Z2213,Z2213⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6478 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z556,(R Z4738 u8 8),Z556,Z556⟩,⟨Z1425,(R Z5163 u102 102),Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z5693,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3370,(R Z6712 u64 64),Z3370,Z3370⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4841 u8 8) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1553,(R (R Z5273 u100 100) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2515 113),(R Z5809 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3616,(R Z7338 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3868,(R Z7679 u88 88),(R u65 Z233 65)⟩,⟨Z1131,Z4964,Z1131,Z1131⟩,⟨Z2036,Z5420,Z2036,Z2036⟩,⟨Z2803,Z6240,Z2803,Z2803⟩⟩,⟨⟨Z481,Z4403,(R Z7814 u64 64),Z481⟩,⟨Z1343,Z5062,Z1343,Z1343⟩,⟨Z2238,(R (R Z5580 u63 63) u127 127),Z2238,Z2238⟩,⟨(R (R u60 Z3075 60) u64 64),Z6578,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R (R Z4760 u8 8) u103 103),(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R Z1462 u124 124),(R (R Z5192 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2336 45),(R Z5720 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3471,(R Z7030 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z883,(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),Z883,Z883⟩,⟨(R Z1628 u64 64),Z5298,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z5846 u63 63) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3674,Z7393,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z7549,Z35⟩,⟨Z967,(R Z4905 u20 20),Z967,Z967⟩,⟨Z1782,(R (R Z5336 u20 20) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z6054 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,(R Z4031 u8 8),Z7721,Z300⟩,⟨Z1190,(R Z4993 u102 102),Z1190,Z1190⟩,⟨(R Z2157 u34 34),(R (R Z5469 u100 100) u120 120),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z2864 u64 64),Z6386,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z509,(R (R Z4575 u100 100) u120 120),(R Z7841 u64 64),Z509⟩,⟨Z1380,(R Z5093 u102 102),Z1380,Z1380⟩,⟨Z2260,(R (R Z5621 u102 102) u120 120),Z2260,Z2260⟩,⟨Z3205,Z6624,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4788 u8 8) u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5227 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R (R Z5752 u63 63) u127 127),Z2435,Z2435⟩,⟨Z3538,Z7183,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3765,(R Z7636 u88 88),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1030,(R Z4927 u100 100),Z1030,Z1030⟩,⟨(R u4 Z1836 4),(R (R (R Z5372 u20 20) u63 63) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u49 Z2687 49),Z6116,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4163,Z7777,(R Z349 u103 103)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5016 u100 100),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u98 Z2179 98),Z5501,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2991,(R Z6450 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z539,(R (R Z4671 u63 63) u127 127),Z539,Z539⟩,⟨Z1408,(R Z5144 u120 120),Z1408,Z1408⟩,⟨(R u45 Z2303 45),(R Z5655 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,Z6676,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z729 16),(R Z4815 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1509 29),(R Z5254 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2486 u80 80),(R (R Z5784 u100 100) u120 120),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3578,Z7279,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3831,(R Z7665 u88 88),(R (R u4 Z163 4) u8 8)⟩,⟨Z1095,(R Z4946 u20 20),Z1095,Z1095⟩,⟨Z1983,(R Z5401 u20 20),Z1983,Z1983⟩,⟨Z2754,(R Z6188 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z4313,Z7797,(R u65 Z447 65)⟩,⟨Z1321,(R (R Z5041 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2220,(R Z5544 u100 100),Z2220,Z2220⟩,⟨(R Z3051 u127 127),(R Z6482 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z560,(R (R Z4742 u8 8) u102 102),Z560,Z560⟩,⟨(R Z1434 u20 20),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2322 109),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,(R Z6973 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4850 u8 8) u102 102),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1564 29),(R Z5280 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),(R (R Z5819 u103 103) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,Z7368,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z257,Z3876,(R Z7683 u88 88),Z257⟩,⟨(R Z1143 u88 88),(R Z4970 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2044,Z5438,Z2044,Z2044⟩,⟨(R (R Z2835 u120 120) u127 127),Z6287,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z489,Z4451,Z7821,Z489⟩,⟨Z1348,Z5066,Z1348,Z1348⟩,⟨Z2243,(R Z5588 u100 100),Z2243,Z2243⟩,⟨Z3105,Z6586,Z3105,Z3105⟩⟩,⟨⟨(R u16 (R u4 Z583 4) 16),(R (R (R Z4767 u8 8) u63 63) u127 127),(R u16 (R u4 Z583 4) 16),(R u16 (R u4 Z583 4) 16)⟩,⟨(R u29 Z1469 29),(R Z5197 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),(R Z5725 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3491,(R Z7107 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R (R Z4875 u8 8) u63 63) u102 102) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1655 u80 80),(R Z5303 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),(R (R Z5856 u63 63) u127 127),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3680,(R Z7503 u88 88),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31805 ok31805)
