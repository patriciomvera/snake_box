import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s25483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841537910636588) (lf 57349) (lf 57349)) (node (lf 3154468875) (lf 963880277192015912) (lf 3154468875) (lf 3154468875)) (node (lf 15772262603) (lf 1359910) (lf 15772262603) (lf 15772262603)) (lf 7852433461)) (node (node (lf 9597722763) (lf 1008911876090232867) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 8264961095818015064110) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433429) (lf 114361557975096) (lf 7852433429) (lf 7852433429)) (lf 3277077)) (node (node (lf 99516071190675) (lf 7527046284777389129752) (lf 99516071190675) (lf 99516071190675)) (node (lf 516139) (lf 8265060184905422045248) (lf 516139) (lf 516139)) (lf 15101304989) (lf 3293529)) (node (node (lf 1279072875734867988) (lf 7379481341585722294300) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 97926090784102505085681668) (lf 8781478916191355863048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15503777959) (lf 963859940656201752))) (node (node (node (lf 1335443) (lf 1008901980485607470) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 7895990184446622285868) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 130854232637496) (lf 130305886871693) (lf 130305886871693)) (lf 16577880247)) (node (node (lf 13758472325) (lf 954875284275494988) (lf 13758472325) (lf 13758472325)) (node (lf 65424767508519) (lf 7896161322331974303790) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667543) (lf 134154378182736) (lf 7986667543) (lf 7986667543)) (lf 3522847)) (node (node (lf 7822122132367603810436) (lf 7379508360984463310872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074909) (lf 7896161338824648720460) (lf 4094074909) (lf 4094074909)) (lf 106994141370981130044981282) (lf 3391851)) (node (node (lf 1351843) (lf 7896026204447548293148) (lf 1351843) (lf 1351843)) (node (lf 5839069255) (lf 108861181181966) (lf 5839069255) (lf 5839069255)) (lf 1941613) (lf 810737553593761820))) (node (node (node (lf 13221666949) (lf 1008905283517022260) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 7527136367765052981292) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449665551) (lf 135253889826896) (lf 7449665551) (lf 7449665551)) (lf 2007273)) (node (node (lf 9597722761) (lf 1008923970718318659) (lf 9597722761) (lf 9597722761)) (node (lf 9076653869361651925158) (lf 9371846808334429126708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272537) (lf 8560226106682844512324) (lf 6510272537) (lf 6510272537)) (lf 3391797)) (node (node (lf 118207768879239) (lf 8265042148516679974936) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309039) (lf 90169080578056) (lf 4228309039) (lf 4228309039)) (lf 7047258181) (lf 3375485)) (node (node (lf 30239724216359) (lf 9371864809538799108124) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 129752305074196) (lf 40136939708425) (lf 40136939708425)) (lf 8523735147) (lf 963859940924637212))) (node (node (node (lf 13355901063) (lf 1008913531129298998) (lf 13355901063) (lf 13355901063)) (node (lf 16308936883) (lf 8265105209906579554348) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 8707908128071660404772) (lf 15101206729) (lf 15101206729)) (lf 1148553160883421374)) (node (node (lf 14161207443) (lf 7822122132363240767512) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 9371846809433940754486) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1827019) (lf 3195205)) (node (node (lf 1677893641) (lf 963856087935942684) (lf 1677893641) (lf 1677893641)) (node (lf 175926223028284) (lf 91268592222216) (lf 175926223028284) (lf 175926223028284)) (lf 1892455) (lf 774702701744513048)) (node (node (lf 8486322024707295297670) (lf 1008901980485435432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 91269531746326) (lf 114912455614661) (lf 114912455614661)) (lf 7449976937) (lf 107214463729704)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900885470511148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 1008918473160097832) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1605700) (lf 1679437) (lf 1679437)) (lf 16443547861)) (node (node (lf 1155085) (lf 1144019866924638272) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 7822284274044454305838) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 134152767569976) (lf 134704470204565) (lf 134704470204565)) (lf 3424537)) (node (node (lf 117110136283283) (lf 9371720692151699734552) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 9371900858127027437632) (lf 1548467) (lf 1548467)) (lf 15101321431) (lf 3539291)) (node (node (lf 120958896808084) (lf 8264925057125391384604) (lf 120958896808084) (lf 120958896808084)) (node (lf 112713432342661) (lf 8707745983091911983112) (lf 112713432342661) (lf 112713432342661)) (lf 15638257865) (lf 1008889885857701912))) (node (node (node (lf 1409392645) (lf 819754099167117364) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674276) (lf 7379508371979579588652) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 114362363281476) (lf 130305886822541) (lf 130305886822541)) (lf 16577781943)) (node (node (lf 95118293049477) (lf 1008918473160097859) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 9371909855430677545006) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 134155988795496) (lf 135804653068487) (lf 135804653068487)) (lf 3326247)) (node (node (lf 7822230220957885309060) (lf 9371756720948718764056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499741) (lf 9371909871923351961676) (lf 499741) (lf 499741)) (lf 1876163) (lf 3408241)) (node (node (lf 1351717) (lf 7527136358968959959068) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 107761669537806) (lf 127008023060679) (lf 127008023060679)) (lf 892973) (lf 878301993364799516))) (node (node (node (lf 1543626759) (lf 1144013269854871604) (lf 1543626759) (lf 1543626759)) (node (lf 131404458745999) (lf 9371810775139363586092) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 135255903092846) (lf 1712209) (lf 1712209)) (lf 135256306679992)) (node (node (lf 9530605704) (lf 1144031961552699459) (lf 9530605704) (lf 9530605704)) (node (lf 9076653868811560468630) (lf 8265096207105371308084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704851481) (lf 8707908146763358076998) (lf 5704851481) (lf 5704851481)) (lf 3211577)) (node (node (lf 819738705199775878) (lf 8265060162915189489688) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341871) (lf 107761266884616) (lf 8523341871) (lf 8523341871)) (lf 7852564517) (lf 3473789)) (node (node (lf 56628003266567) (lf 9371909845535072895004) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047028807) (lf 127553281785876) (lf 7047028807) (lf 7047028807)) (lf 7449927727) (lf 1008895937198424092))) (node (node (node (lf 10268778631) (lf 900825483422728227) (lf 10268778631) (lf 10268778631)) (node (lf 1482805) (lf 7084360467899201519662) (lf 1482805) (lf 1482805)) (node (lf 7718232147) (lf 114360350015526) (lf 7718232147) (lf 7718232147)) (lf 17047486656)) (node (node (lf 29138736029715) (lf 783709901133512728) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115288719513) (lf 8265096208204882935862) (lf 106115288719513) (lf 106115288719513)) (lf 6510321749) (lf 3342663)) (node (node (lf 84122774184073) (lf 6641602571436743295004) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559225) (lf 101164197019656) (lf 12953559225) (lf 12953559225)) (lf 7449927719) (lf 819744752580083736)) (node (node (lf 31338833174537) (lf 918833285130780712) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614601) (lf 129752439291926) (lf 114912455614601) (lf 114912455614601)) (lf 1657385143260479568) (lf 117660831105064)))) (node (node (node (node (lf 1335429) (lf 810743593928343587) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1144031961552699432) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1933420) (lf 59928551661581) (lf 59928551661581)) (lf 1103514964915290292)) (node (node (lf 10537246859) (lf 963880284506996808) (lf 10537246859) (lf 10537246859)) (node (lf 9002857885867424759972) (lf 7527172397661583638574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 129755526299716) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3473693)) (node (node (lf 99516071190661) (lf 7379481339386699038744) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466539) (lf 7896125307828606435400) (lf 1466539) (lf 1466539)) (lf 193520556802128) (lf 3490145)) (node (node (lf 19193315342) (lf 7527082315773431414812) (lf 19193315342) (lf 19193315342)) (node (lf 117111747289221) (lf 8560226073697495678984) (lf 117111747289221) (lf 117111747289221)) (lf 7449976939) (lf 1143997876692082712))) (node (node (node (lf 9463472261) (lf 900827139937992756) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 8264952087519248678956) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 114362497499206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140204310323415)) (node (node (lf 3154239499) (lf 963886879429279828) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730988573316399126) (lf 7379562419573154644020) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951382) (lf 7305793459875714990136) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391789)) (node (node (lf 3691175955) (lf 8264961083723387158552) (lf 3691175955) (lf 3691175955)) (node (lf 12685058221) (lf 78074452492296) (lf 12685058221) (lf 12685058221)) (lf 1892547) (lf 3277173)) (node (node (lf 125906229502117) (lf 9371810766343270563868) (lf 125906229502117) (lf 125906229502117)) (node (lf 963880284776317062) (lf 82473304375316) (lf 963880284776317062) (lf 963880284776317062)) (lf 130307497500845) (lf 900805692213452828))) (node (node (node (lf 9597689991) (lf 900827140072210486) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260750) (lf 9371846803936382615596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 663625) (lf 8707610890496253411364) (lf 663625) (lf 663625)) (lf 1711431637323710524)) (node (node (lf 13959807112) (lf 1144037463741677664) (lf 13959807112) (lf 13959807112)) (node (lf 31339772813337) (lf 9371954894725486215220) (lf 31339772813337) (lf 31339772813337)) (lf 1549291054145536024) (lf 3522875)) (node (node (lf 963870386017198214) (lf 8265105198911463276568) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 17114341567) (lf 129751499767816) (lf 17114341567) (lf 17114341567)) (lf 15638241445) (lf 3383707)) (node (node (lf 100617059360903) (lf 864785690750451752) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 1228822) (lf 57729796874309) (lf 57729796874309)) (lf 8523735087) (lf 1144000075715338268))) (node (node (node (lf 13490004101) (lf 918839888039215168) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864341) (lf 7896017207143898185774) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 134151559610406) (lf 16309215443) (lf 16309215443)) (lf 3293443)) (node (node (lf 46731190542357) (lf 900803493189976088) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 9371954895824997842998) (lf 12953526453) (lf 12953526453)) (lf 6241820749) (lf 3490125)) (node (node (lf 828746454143238280) (lf 7527046286976412385308) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 614467) (lf 127552476479496) (lf 614467) (lf 614467)) (lf 16040927463) (lf 878307490654584856)) (node (node (lf 57728185999397) (lf 963870381587218472) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 7674674279463350894614) (lf 128106595131529) (lf 128106595131529)) (lf 202317388120144) (lf 139651063988264)))) (node (node (node (node (lf 1335431) (lf 864786796906020910) (lf 1335431) (lf 1335431)) (node (lf 11068532865973856059428) (lf 7084333445201925619756) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939107644646129676) (lf 108863999754296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13798732086116386258998)) (node (node (lf 112710479093899) (lf 1144024264971190339) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424645268) (lf 7822338317239982850094) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151175) (lf 130855172161606) (lf 5839151175) (lf 5839151175)) (lf 3408159)) (node (node (lf 117108525670533) (lf 8264925054926368129048) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 9371900862525073948744) (lf 4362575917) (lf 4362575917)) (lf 827459) (lf 3195235)) (node (node (lf 303139) (lf 9371756723147742019612) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 129751768203276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726059) (lf 774708756574732316))) (node (node (node (lf 10000375941) (lf 954862082686738484) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852390) (lf 7527091331768779194412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449747527) (lf 135253218738246) (lf 7449747527) (lf 7449747527)) (lf 2023669)) (node (node (lf 385039) (lf 1008922877850550356) (lf 385039) (lf 385039)) (node (lf 135802102669479) (lf 8265006135112823734324) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272597) (lf 7674737348549831868472) (lf 6510272597) (lf 6510272597)) (lf 3457327)) (node (node (lf 84023517546404981246148614) (lf 7822284261949826400280) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592311) (lf 82472499068936) (lf 4362592311) (lf 4362592311)) (lf 1925283) (lf 3342711)) (node (node (lf 1026915284114751620) (lf 8265042150715703230492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 101165002326036) (lf 1646665) (lf 1646665)) (lf 130307833036972) (lf 918841536836894748))) (node (node (node (lf 10134610055) (lf 963870386754863158) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 9371864818334892130348) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 134151425392676) (lf 6510223433) (lf 6510223433)) (lf 210015244632126)) (node (node (lf 10134659219) (lf 6715317487938654404632) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 7896071254737473241142) (lf 35737953542185) (lf 35737953542185)) (lf 1827037) (lf 3473729)) (node (node (lf 31337759301653) (lf 810733698323644444) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581121) (lf 6789140484234552836104) (lf 1581121) (lf 1581121)) (lf 16443547845) (lf 3506559)) (node (node (lf 819750800901554310) (lf 864786790262095912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 114359276273686) (lf 57729259970569) (lf 57729259970569)) (lf 1144045712696983726) (lf 107214061027368))) (node (node (node (lf 1006739467) (lf 954868679756505152) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 7379517380278345973806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933445) (lf 8781478932684030279718) (lf 5704933445) (lf 5704933445)) (lf 3547567)) (node (node (lf 46731190509573) (lf 6420241640352802766872) (lf 46731190509573) (lf 46731190509573)) (node (lf 516157) (lf 8265042170506912530496) (lf 516157) (lf 516157)) (lf 6241755165) (lf 3539279)) (node (node (lf 101165338640520) (lf 9371720694350722990108) (lf 101165338640520) (lf 101165338640520)) (node (lf 1663171) (lf 7305739390291907379208) (lf 1663171) (lf 1663171)) (lf 16040911047) (lf 918817891968114712)) (node (node (lf 1400875) (lf 954868679756480552) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 114360215797796) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1108019665060905138) (lf 878300894926897196))))) (node (node (node (node (node (lf 548871) (lf 954857684640038947) (lf 548871) (lf 548871)) (node (lf 7181033515) (lf 1008916274136809512) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 101166210285606) (lf 13758980235) (lf 13758980235)) (lf 13724904574675183108148)) (node (node (lf 13624254603) (lf 1008911876090257472) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 9371765740242601426990) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 127555697705016) (lf 64327135043605) (lf 64327135043605)) (lf 3162391)) (node (node (lf 117108257235091) (lf 7822194189957278826520) (lf 117108257235091) (lf 117108257235091)) (node (lf 417835) (lf 9371864829330008408128) (lf 417835) (lf 417835)) (lf 14832804045) (lf 3359067)) (node (node (lf 1279072875734867980) (lf 7527055294175667142684) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 97926681115941660810297348) (lf 7305793433487435923464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9076870068535266164902) (lf 963853888912908312))) (node (node (node (lf 1597587) (lf 1008913530592428078) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 8264925065921484406828) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 134152767569976) (lf 130306155323589) (lf 130306155323589)) (lf 17114783959)) (node (node (lf 11611119757) (lf 963882476215304259) (lf 11611119757) (lf 11611119757)) (node (lf 65424767508503) (lf 8265096203806836424750) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 135253889826896) (lf 65426781003799) (lf 65426781003799)) (lf 3178789)) (node (node (lf 7822230220957885309074) (lf 7527082313574408159256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499765) (lf 8265096220299510841420) (lf 499765) (lf 499765)) (lf 1892581) (lf 3457387)) (node (node (lf 1368227) (lf 8264961085922410414108) (lf 1368227) (lf 1368227)) (node (lf 4899528711) (lf 130851414065166) (lf 4899528711) (lf 4899528711)) (lf 893035) (lf 810733699330375708))) (node (node (node (lf 13221798021) (lf 1008905279020490804) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 7822284272944942678060) (lf 131403384971431) (lf 131403384971431)) (node (lf 1504262754050588742) (lf 130857722298476) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 2007225)) (node (node (lf 14026924173) (lf 1008923977362178134) (lf 14026924173) (lf 14026924173)) (node (lf 9076653869361651925142) (lf 7896125296833490157620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839069209) (lf 8707908145663846449220) (lf 5839069209) (lf 5839069209)) (lf 3424565)) (node (node (lf 118209782161559) (lf 9371846792941266337816) (lf 118209782161559) (lf 118209782161559)) (node (lf 516151) (lf 91268592222216) (lf 516151) (lf 516151)) (lf 7852630117) (lf 3391869)) (node (node (lf 25841275035655) (lf 8265096193911231774748) (lf 25841275035655) (lf 25841275035655)) (node (lf 5436416071) (lf 130851816718356) (lf 5436416071) (lf 5436416071)) (lf 909419) (lf 963856087936163868))) (node (node (node (lf 13356032135) (lf 1144014371850010678) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 9371909854331165917228) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 101166210285606) (lf 123159329734856) (lf 123159329734856)) (lf 2089185)) (node (node (lf 945853788350218387) (lf 7895909108658213191704) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106115288719541) (lf 7896125297933001785398) (lf 106115288719541) (lf 106115288719541)) (lf 1728715) (lf 3293509)) (node (node (lf 3825410069) (lf 1008892084880736284) (lf 3825410069) (lf 3825410069)) (node (lf 175926223028280) (lf 6789149491433807593480) (lf 175926223028280) (lf 175926223028280)) (lf 7047274567) (lf 774708756306296856)) (node (node (lf 31338833174565) (lf 1144009971319816232) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 101165136543766) (lf 128106595147973) (lf 128106595147973)) (lf 7449976913) (lf 100066497314856)))) (node (node (node (node (lf 1106053) (lf 1008900880973979692) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 1144026463994478632) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1622086) (lf 59928820162629) (lf 59928820162629)) (lf 16443547829)) (node (node (lf 24740957888517) (lf 918844280247222339) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702859460757) (lf 7896071250339426730030) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364932) (lf 135252279214136) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3375389)) (node (node (lf 86321931657349) (lf 6641611576436974796824) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548459) (lf 8265105220901695832128) (lf 1548459) (lf 1548459)) (lf 17114603743) (lf 3318163)) (node (node (lf 120958896808076) (lf 9371729701549977747484) (lf 120958896808076) (lf 120958896808076)) (node (lf 117111478853765) (lf 7674737322161552801800) (lf 117111478853765) (lf 117111478853765)) (lf 15638241481) (lf 1008913529116033048))) (node (node (node (lf 2483134469) (lf 819754092724666420) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 7527082324569524437036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 127556503011396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577650871)) (node (node (lf 112710479093893) (lf 1008918479804039244) (lf 112710479093893) (lf 112710479093893)) (node (lf 93694038668630720082395158) (lf 9371954891426951331886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 130857722298476) (lf 122609976533143) (lf 122609976533143)) (lf 3457321)) (node (node (lf 1237015) (lf 7084369463003828371480) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 8265105231896812109908) (lf 12953559221) (lf 12953559221)) (lf 1876131) (lf 3457393)) (node (node (lf 29140078370853) (lf 7822284264148849655836) (lf 29140078370853) (lf 29140078370853)) (node (lf 118210990497927) (lf 127552879132686) (lf 118210990497927) (lf 118210990497927)) (lf 7315497005) (lf 864780749122306076))) (node (node (node (lf 2617434119) (lf 1144021519816441908) (lf 2617434119) (lf 2617434119)) (node (lf 855780147877691534) (lf 7527172396562072010796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223437) (lf 91270471270436) (lf 6510223437) (lf 6510223437)) (lf 208914994790460)) (node (node (lf 114358739894408) (lf 1144031966183538774) (lf 114358739894408) (lf 114358739894408)) (node (lf 1515577) (lf 9371900851529957670964) (lf 1515577) (lf 1515577)) (node (lf 6510157849) (lf 8781695128555888640080) (lf 6510157849) (lf 6510157849)) (lf 3277113)) (node (node (lf 963853893275631750) (lf 9371864807339775852568) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1040447) (lf 108860778528776) (lf 1040447) (lf 1040447)) (lf 15906709733) (lf 3506557)) (node (node (lf 88859811120685952419553314) (lf 9371954881531346681884) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4899528713) (lf 129752305074196) (lf 4899528713) (lf 4899528713)) (lf 1040495) (lf 1008892084880957468))) (node (node (node (lf 13490004103) (lf 900825489529700416) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412517) (lf 7379508373079091216430) (lf 64324987412517) (lf 64324987412517)) (node (lf 102158438002440724053245970) (lf 127554489745446) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3162371)) (node (node (lf 29139004465171) (lf 810731499300388888) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 9371900852629469298742) (lf 12953526455) (lf 12953526455)) (lf 6510321741) (lf 3375437)) (node (node (lf 101715094462613) (lf 6715389547731715719196) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115624304824) (lf 107761266884616) (lf 106115624304824) (lf 106115624304824)) (lf 7986798663) (lf 878301993096364056)) (node (node (lf 57728185999399) (lf 1008905279020367912) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 130851950936086) (lf 128106595147913) (lf 128106595147913)) (lf 202317522370664) (lf 123151745089571)))) (node (node (node (node (lf 1597573) (lf 810743601377476654) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1144037459110920232) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 1949806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023543)) (node (node (lf 11610988683) (lf 1008916274136809507) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 7896107279136445759534) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 130855037943876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490077)) (node (node (lf 117108257235077) (lf 7527055291976643887128) (lf 117108257235077) (lf 117108257235077)) (node (lf 104466222563498) (lf 8265060189303468556360) (lf 104466222563498) (lf 104466222563498)) (lf 15101321425) (lf 3514795)) (node (node (lf 19193643030) (lf 7822230220953321111580) (lf 19193643030) (lf 19193643030)) (node (lf 125908377182341) (lf 8707908112678497615880) (lf 125908377182341) (lf 125908377182341)) (lf 13355938164705535279146) (lf 1144021517937393688))) (node (node (node (lf 10000343173) (lf 918833290969448500) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 9371756731943835041836) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 127556637229126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140204310323383)) (node (node (lf 122891) (lf 963886874261880899) (lf 122891) (lf 122891)) (node (lf 101717107957927) (lf 7527136372163099492404) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108003719927611542) (lf 7674728341350577111096) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457325)) (node (node (lf 3691175943) (lf 9371765728147973521432) (lf 3691175943) (lf 3691175943)) (node (lf 12685058205) (lf 5534689829625983565832) (lf 12685058205) (lf 12685058205)) (lf 1892515) (lf 3162487)) (node (node (lf 125905692565637) (lf 7527172387765978988572) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035937878814244998) (lf 6789077440436839301140) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 130307833233612) (lf 900827138327379996))) (node (node (node (lf 10134560903) (lf 918834384642531382) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 7822338316140471222316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794705) (lf 101166076067876) (lf 794705) (lf 794705)) (lf 2089087)) (node (node (lf 13959790728) (lf 702645107438092312) (lf 13959790728) (lf 13959790728)) (node (lf 35737953558569) (lf 7379562420672666271798) (lf 35737953558569) (lf 35737953558569)) (lf 1549291054011318296) (lf 3350935)) (node (node (lf 963870385950048390) (lf 9371909843336049639448) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 130851011411976) (lf 12819292335) (lf 12819292335)) (lf 16443613413) (lf 3408255)) (node (node (lf 127005875364007) (lf 918828887084204072) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 101165136543766) (lf 44535120437257) (lf 44535120437257)) (lf 140203773485231) (lf 1144021518205829148))) (node (node (node (lf 110511187370117) (lf 918839882200670272) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987297813) (lf 8264952088618760306734) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 135251071254566) (lf 14430134419) (lf 14430134419)) (lf 3326211)) (node (node (lf 29138736029701) (lf 918817891967893528) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416622745) (lf 7527172407557188288576) (lf 12416622745) (lf 12416622745)) (lf 761941) (lf 3359055)) (node (node (lf 84122707067016) (lf 7822194192156302082076) (lf 84122707067016) (lf 84122707067016)) (node (lf 680003) (lf 129751499767816) (lf 680003) (lf 680003)) (lf 15638257863) (lf 900803493189935128)) (node (node (lf 57727112224777) (lf 1008906378532012072) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 91270471270436) (lf 128107132035209) (lf 128107132035209)) (lf 7986913395) (lf 783720896249823267)))) (node (node (node (node (lf 1597575) (lf 954858784151683107) (lf 1597575) (lf 1597575)) (node (lf 11068532857727317475340) (lf 7379481350381815316524) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114897932) (lf 114361557975096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13798700558169410289718)) (node (node (lf 112711552835723) (lf 1144024269602144328) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 7896125293534955274286) (lf 1499191) (lf 1499191)) (node (lf 5839151127) (lf 127557308317776) (lf 5839151127) (lf 5839151127)) (lf 3440927)) (node (node (lf 117110136348821) (lf 9371729699350954491928) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575901) (lf 8265105225299742343240) (lf 4362575901) (lf 4362575901)) (lf 942183) (lf 3260771)) (node (node (lf 319523) (lf 7084369465202851627036) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 127552744914956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943819) (lf 878296495806578716))) (node (node (node (lf 11074117765) (lf 963869287243235380) (lf 11074117765) (lf 11074117765)) (node (lf 11142328842320922066958) (lf 8264961094718503436332) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436399631) (lf 127557308317776) (lf 5436399631) (lf 5436399631)) (lf 2023657)) (node (node (lf 11745222795) (lf 1144030864524427348) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 9371810779537410097204) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167561) (lf 8560226100085774745656) (lf 5839167561) (lf 5839167561)) (lf 3506479)) (node (node (lf 100615582834835) (lf 7896071238244798824472) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592303) (lf 6789077433839769534472) (lf 4362592303) (lf 4362592303)) (lf 1990851) (lf 3449251)) (node (node (lf 1026919682161262724) (lf 9371846795140289593372) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 107762072190996) (lf 44535120453701) (lf 44535120453701)) (lf 1067481769849749676) (lf 954852741669879836))) (node (node (node (lf 11208351879) (lf 963877534855512118) (lf 11208351879) (lf 11208351879)) (node (lf 7717969971) (lf 7896161321232462676012) (lf 7717969971) (lf 7717969971)) (node (lf 123709085556937) (lf 8560118002699601379364) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884563640382)) (node (node (lf 12013707411) (lf 7084252369413516525592) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 8265006136212335362102) (lf 35737953542169) (lf 35737953542169)) (lf 1810643) (lf 3506497)) (node (node (lf 1677910037) (lf 819740897712603164) (lf 1677910037) (lf 1677910037)) (node (lf 1441187619047702584) (lf 8560027915313891016712) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443547813) (lf 3539327)) (node (node (lf 1035927981531652258) (lf 900815587817930792) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047094345) (lf 129752439291926) (lf 7047094345) (lf 7047094345)) (lf 131407344877742) (lf 98959536488483))) (node (node (node (lf 2885787659) (lf 954870336271843392) (lf 2885787659) (lf 2885787659)) (node (lf 93091568025198314593222676) (lf 7527091332868290822190) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 8707908129171172032550) (lf 46734814781461) (lf 46734814781461)) (lf 3383707)) (node (node (lf 46732801187861) (lf 6715389545532692463640) (lf 46732801187861) (lf 46732801187861)) (node (lf 499763) (lf 9371846814931498893376) (lf 499763) (lf 499763)) (lf 761885) (lf 3342675)) (node (node (lf 101165338624136) (lf 6641611578635998052380) (lf 101165338624136) (lf 101165338624136)) (node (lf 1728707) (lf 7674674271766769500168) (lf 1728707) (lf 1728707)) (lf 16040911015) (lf 918841536568459288)) (node (node (lf 3154485291) (lf 963875879145439272) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747592) (lf 127554355527716) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2007157) (lf 819749701120606252))))) (node (node (node (node (node (lf 286739) (lf 954857689941966892) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 1144024264971190312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246155) (lf 127554489745446) (lf 15772246155) (lf 15772246155)) (lf 16443662549)) (node (node (lf 13624270987) (lf 1008913531800387648) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 7379562416274619760686) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 129754720993336) (lf 117112149942421) (lf 117112149942421)) (lf 3326231)) (node (node (lf 99516339626131) (lf 7895981166252251250712) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414164371881738282) (lf 7896161332227578953792) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 14832803997) (lf 3391835)) (node (node (lf 103364630315148) (lf 7822203199355556839452) (lf 103364630315148) (lf 103364630315148)) (node (lf 117111747322053) (lf 7674728314962298044424) (lf 117111747322053) (lf 117111747322053)) (lf 1908841) (lf 963877532842246168))) (node (node (node (lf 7158066364012550996100) (lf 1144009973803499566) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 9371729710346070769708) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 135252279214136) (lf 114912724033677) (lf 114912724033677)) (lf 17114783927)) (node (node (lf 13758603405) (lf 963882483530252364) (lf 13758603405) (lf 13758603405)) (node (lf 30239992635415) (lf 9371900848231422787630) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 129757942218856) (lf 65426780905495) (lf 65426780905495)) (lf 3195173)) (node (node (lf 7822230218758660702340) (lf 7896017195049270280216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094009373) (lf 9371900864724097204300) (lf 4094009373) (lf 4094009373)) (lf 1925349) (lf 3285391)) (node (node (lf 1400995) (lf 9371765730346996776988) (lf 1400995) (lf 1400995)) (node (lf 56630687883271) (lf 90169483231246) (lf 56630687883271) (lf 56630687883271)) (lf 893029) (lf 878300893853155356))) (node (node (node (lf 1543577607) (lf 1008913530995081268) (lf 1543577607) (lf 1543577607)) (node (lf 131404458746023) (lf 7896071249239915102252) (lf 131404458746023) (lf 131404458746023)) (node (lf 1504262754050588686) (lf 134156257230956) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 16443580601)) (node (node (lf 14026924169) (lf 1144031961552699427) (lf 14026924169) (lf 14026924169)) (node (lf 9076626847213796245654) (lf 8265060178308352278580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256201) (lf 8560226107782356140102) (lf 6510256201) (lf 6510256201)) (lf 3359031)) (node (node (lf 118209782145171) (lf 7822338305145354944536) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 1114120) (lf 8523341879) (lf 8523341879)) (lf 7315693637) (lf 3416479)) (node (node (lf 56628003282983) (lf 9371900838335818137628) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874311) (lf 134150351650836) (lf 57729796874311) (lf 57729796874311)) (lf 7449960495) (lf 963877533110681628))) (node (node (node (lf 1122313) (lf 1144014369366499382) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 9371954890327439704108) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 107763280150566) (lf 1728595) (lf 1728595)) (lf 2089153)) (node (node (lf 1220629) (lf 8264843990133075312664) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 8265060179407863906358) (lf 101717107974297) (lf 101717107974297)) (lf 122060556353738) (lf 3162439)) (node (node (lf 3825410057) (lf 1144000075715117084) (lf 3825410057) (lf 3825410057)) (node (lf 175926223011896) (lf 8560036922513145774088) (lf 175926223011896) (lf 175926223011896)) (lf 7047274535) (lf 783709901133471768)) (node (node (lf 22542605918217) (lf 819754091852234792) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 108861718052886) (lf 110514274869385) (lf 110514274869385)) (lf 7449944145) (lf 105564055535656)))) (node (node (node (node (lf 1138821) (lf 1008913530458210348) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 1008922871206674472) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1704016) (lf 44535388872717) (lf 44535388872717)) (lf 16443416757)) (node (node (lf 42334217805837) (lf 918844288233209928) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 8265006131814288850990) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 108864805060676) (lf 990909030104334484) (lf 990909030104334484)) (lf 3391773)) (node (node (lf 99516339658901) (lf 6715398552731947221016) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 9371909865326282195008) (lf 1564851) (lf 1564851)) (lf 17114587351) (lf 3375457)) (node (node (lf 990895282651824268) (lf 7084360458003596869660) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125907571875973) (lf 8560181037701221892104) (lf 125907571875973) (lf 125907571875973)) (lf 128108541542600) (lf 1143997876691820568))) (node (node (node (lf 4630618117) (lf 864790095440904244) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 7822230229749414133804) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 129755526299716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140204310421687)) (node (node (lf 112711552966797) (lf 1144026466477916236) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855654) (lf 7084369478396991160372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951430) (lf 134156257230956) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162411)) (node (node (lf 3691192343) (lf 7527091320773662916632) (lf 3691192343) (lf 3691192343)) (node (lf 12953559213) (lf 9371909876321398472788) (lf 12953559213) (lf 12953559213)) (lf 1925351) (lf 3482023)) (node (node (lf 88255274414891845003001860) (lf 7896071240443822080028) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044231) (lf 135249460641806) (lf 127008023044231) (lf 127008023044231)) (lf 7315497005) (lf 864776894858919964))) (node (node (node (lf 4764917767) (lf 864791188510081078) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260774) (lf 7896107278036934131756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 663629) (lf 6789149506826970382372) (lf 663629) (lf 663629)) (lf 208914994659388)) (node (node (lf 114358739894408) (lf 1144037461594194016) (lf 114358739894408) (lf 114358739894408)) (node (lf 35737953558581) (lf 8265105214304626065460) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634376) (lf 8781713156148537688168) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3359035)) (node (node (lf 963870386017198226) (lf 8265096191712208519192) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953575607) (lf 114358336749576) (lf 12953575607) (lf 12953575607)) (lf 16443580645) (lf 3539325)) (node (node (lf 88859811120682653817520134) (lf 783720896249823272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 8707745989688981749780) (lf 57729259986953) (lf 57729259986953)) (lf 8523735087) (lf 1008913529384468508))) (node (node (node (lf 110511187370119) (lf 900825483422752832) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987412501) (lf 7527082325669036064814) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430150867) (lf 129753513033766) (lf 14430150867) (lf 14430150867)) (lf 3187075)) (node (node (lf 15944596496389) (lf 819738698689347608) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416639129) (lf 8265105215404137693238) (lf 12416639129) (lf 12416639129)) (lf 794717) (lf 3391821)) (node (node (lf 101715094462601) (lf 7084324429206577840156) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 108860778528776) (lf 565315) (lf 565315)) (lf 7986798631) (lf 864780748853870616)) (node (node (lf 57727112241161) (lf 1144013269854748712) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 135249997512726) (lf 128107132035269) (lf 128107132035269)) (lf 202317522370640) (lf 123156241842216)))) (node (node (node (node (lf 1138823) (lf 819750793317302307) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 6641611587432091074604) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827885064449117683724) (lf 1998964) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 69826975031351)) (node (node (lf 13758472331) (lf 1008916274136809539) (lf 13758472331) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 8265042160611307880494) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 127556637229126) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3522845)) (node (node (lf 117110136316053) (lf 7822203197156533583896) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 9371864833728054919240) (lf 1548349) (lf 1548349)) (lf 15101305041) (lf 3539297)) (node (node (lf 19193643022) (lf 7896017197248293535772) (lf 19193643022) (lf 19193643022)) (node (lf 8412670172896167502018) (lf 1146892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040960235) (lf 89620666974236))) (node (node (node (lf 11074084997) (lf 918841538447507508) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 7084369473998944649260) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 129755660517446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140204310192311)) (node (node (lf 3154239495) (lf 963886881576763476) (lf 3154239495) (lf 3154239495)) (node (lf 105015777091735) (lf 7822284277342989189172) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553853078) (lf 8560172056890246201400) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359023)) (node (node (lf 5838659591) (lf 7379562404179991855128) (lf 5838659591) (lf 5838659591)) (node (lf 12684992669) (lf 81372987424776) (lf 12684992669) (lf 12684992669)) (lf 1990891) (lf 3211639)) (node (node (lf 810742502000967812) (lf 7822320292945868685340) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486466154191170060422) (lf 90169885884436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130307833233580) (lf 918823944650850332))) (node (node (node (lf 11208302727) (lf 954863187500105782) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 7896125292435443646508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448841) (lf 127554355527716) (lf 5436448841) (lf 5436448841)) (lf 210015244697710)) (node (node (lf 1543675923) (lf 6346382606463792283672) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 7527136373262611120182) (lf 35737953558553) (lf 35737953558553)) (lf 761931) (lf 3375425)) (node (node (lf 1253401) (lf 9371954879332323426328) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 6125057697579801018376) (lf 17114325175) (lf 17114325175)) (lf 15906676933) (lf 3441023)) (node (node (lf 127005338427527) (lf 1008900880973791272) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047028805) (lf 107762206408726) (lf 7047028805) (lf 7047028805)) (lf 140203773452463) (lf 94568939094056))) (node (node (node (lf 13490135177) (lf 954868679756480547) (lf 13490135177) (lf 13490135177)) (node (lf 93089501971846011145191444) (lf 9371756733043346669614) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 8560118003799113007142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3482023)) (node (node (lf 46732801155093) (lf 1008889885857480728) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 7822320312737077985344) (lf 12953526425) (lf 12953526425)) (lf 6241820701) (lf 3408207)) (node (node (lf 101165338640532) (lf 7895981168451274506268) (lf 101165338640532) (lf 101165338640532)) (node (lf 1614019) (lf 134149546344456) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 900803493190197272)) (node (node (lf 57728185999369) (lf 1144014369366392872) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249747652) (lf 1343524) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7852679251) (lf 783720904101576748)))) (node (node (node (node (lf 1204363) (lf 1008901980485435427) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059404) (lf 7527055302971760164908) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912724082885) (lf 127555697705016) (lf 114912724082885) (lf 114912724082885)) (lf 13798732086115580952630)) (node (node (lf 10537246853) (lf 954875282128011340) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796967) (lf 8265060175009817395246) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667591) (lf 129756331606096) (lf 7986667591) (lf 7986667591)) (lf 3473695)) (node (node (lf 117110136283269) (lf 6715425574329711493144) (lf 117110136283269) (lf 117110136283269)) (node (lf 532541) (lf 9371909869724328706120) (lf 532541) (lf 532541)) (lf 843843) (lf 3309923)) (node (node (lf 352291) (lf 7379517370382741323804) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 82472901722126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943787) (lf 783715955829489692))) (node (node (node (lf 13221601413) (lf 963869282075697204) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 9371765739143089799212) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449747471) (lf 129756331606096) (lf 7449747471) (lf 7449747471)) (lf 2023609)) (node (node (lf 11745222791) (lf 1144030862041055299) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 7896107282434980642868) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167513) (lf 7674737355146901635140) (lf 5839167513) (lf 5839167513)) (lf 3522863)) (node (node (lf 118207768879251) (lf 8265006119719660945432) (lf 118207768879251) (lf 118207768879251)) (node (lf 532543) (lf 7305586267904576503816) (lf 532543) (lf 532543)) (lf 1990819) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 7896125283639350624284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 114359142055956) (lf 4899528773) (lf 4899528773)) (lf 130307430383788) (lf 954848888547205148))) (node (node (node (lf 13355835527) (lf 1008906383028650038) (lf 13355835527) (lf 13355835527)) (node (lf 12282405043) (lf 8265096202707324796972) (lf 12282405043) (lf 12282405043)) (node (lf 14027432137) (lf 8707691955289546227748) (lf 14027432137) (lf 14027432137)) (lf 17114783983)) (node (node (lf 14161191059) (lf 7379400274593406222360) (lf 14161191059) (lf 14161191059)) (node (lf 31339638497305) (lf 9371810780636921724982) (lf 31339638497305) (lf 31339638497305)) (lf 1810635) (lf 3522881)) (node (node (lf 1677910025) (lf 864776894657396764) (lf 1677910025) (lf 1677910025)) (node (lf 1441187619047702584) (lf 8707601867903835865096) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15369543845) (lf 734172511369134104)) (node (node (lf 1035923583015338118) (lf 918829986595848232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416009) (lf 130851950936086) (lf 5436416009) (lf 5436416009)) (lf 139654017663150) (lf 98966985670696))) (node (node (node (lf 5033271307) (lf 963875879145463872) (lf 5033271307) (lf 5033271307)) (node (lf 101716973740197) (lf 7822239238048180518958) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852433477) (lf 107764488110136) (lf 7852433477) (lf 7852433477)) (lf 3178761)) (node (node (lf 83418980840614172431630340) (lf 7084324427007554584600) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499755) (lf 7822338327135587500096) (lf 499755) (lf 499755)) (lf 15101305045) (lf 3178841)) (node (node (lf 1286173) (lf 6715398554930970476572) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8560117987306438590472) (lf 1613893) (lf 1613893)) (lf 16577781959) (lf 954852741401444376)) (node (node (lf 3020251147) (lf 1008911876090232872) (lf 3020251147) (lf 3020251147)) (node (lf 1044949476249731208) (lf 129753378816036) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7852679221) (lf 864785697394393132))))) (node (node (node (node (node (lf 548883) (lf 1008900880973791267) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 954875276826345512) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 1507384) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662517)) (node (node (lf 909820592747806859) (lf 1144019869408149568) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025317) (lf 7527136368864564609070) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 130854232637496) (lf 121510330671253) (lf 121510330671253)) (lf 3408153)) (node (node (lf 117108525670547) (lf 8264916047727113371672) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564861) (lf 8265096213702441074752) (lf 1564861) (lf 1564861)) (lf 14832738461) (lf 3490139)) (node (node (lf 120956816359564) (lf 7895990175650529263644) (lf 120956816359564) (lf 120956816359564)) (node (lf 125907840344261) (lf 8560172030501967134728) (lf 125907840344261) (lf 125907840344261)) (lf 7047028777) (lf 1008889885857439768))) (node (node (node (lf 4630585349) (lf 1144021519413788718) (lf 4630585349) (lf 4630585349)) (node (lf 846771849111306380) (lf 7084360466799689891884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323533) (lf 108864805060676) (lf 130306155323533) (lf 130306155323533)) (lf 16577781975)) (node (node (lf 13758734477) (lf 1008918477656555596) (lf 13758734477) (lf 13758734477)) (node (lf 65424633258007) (lf 8265105211006091182126) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 130857453863016) (lf 135804116164807) (lf 135804116164807)) (lf 3309863)) (node (node (lf 7822230220957683957892) (lf 8264952076524132401176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499757) (lf 8265105227498765598796) (lf 499757) (lf 499757)) (lf 1990885) (lf 3375473)) (node (node (lf 1466531) (lf 7379562406379015110684) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 91268994875406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 893005) (lf 819744752848519196))) (node (node (node (lf 2617319431) (lf 1144013272338382900) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 8265006130714777223212) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504262754050555918) (lf 135255768875116) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 1908921)) (node (node (lf 14026907785) (lf 1144031964036055126) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361651826838) (lf 9371864822732938641460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 8707800060372300988486) (lf 6510256153) (lf 6510256153)) (lf 3424567)) (node (node (lf 118209782145159) (lf 7896125281440327368728) (lf 118209782145159) (lf 118209782145159)) (node (lf 516143) (lf 101164197019656) (lf 516143) (lf 516143)) (lf 7852564549) (lf 3441021)) (node (node (lf 30239321546759) (lf 8265105201110486532124) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535120453641) (lf 101165002326036) (lf 44535120453641) (lf 44535120453641)) (lf 909415) (lf 1008892084880695324))) (node (node (node (lf 9740205143286557491204) (lf 1144021519950659638) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929043885775664726162) (lf 6715425586424339398702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 108862791794726) (lf 5839167571) (lf 5839167571)) (lf 1843393)) (node (node (lf 15944596496403) (lf 9371648634557661675544) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416639157) (lf 9371864823832450269238) (lf 12416639157) (lf 12416639157)) (lf 1810525) (lf 3293511)) (node (node (lf 10330428896601853558792) (lf 6420241642551826022428) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575609) (lf 8707610875103090622472) (lf 12953575609) (lf 12953575609)) (lf 7986864231) (lf 810737553325326360)) (node (node (lf 57727112241189) (lf 864790088797028392) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 114359276273686) (lf 128107132035271) (lf 128107132035271)) (lf 7315726417) (lf 116561319460904)))) (node (node (node (node (lf 1204357) (lf 1144008874291871788) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 1008923970718318632) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 1900648) (lf 59928820162573) (lf 59928820162573)) (lf 134705544077493)) (node (node (lf 9887797121270128132100) (lf 954873085252239432) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 9371810776238875213870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 127556503011396) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3440925)) (node (node (lf 117108525703317) (lf 7084333434206809341976) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564843) (lf 9371954901322555981888) (lf 1564843) (lf 1564843)) (lf 1843297) (lf 3408225)) (node (node (lf 157234323701774) (lf 7379508363183486566428) (lf 157234323701774) (lf 157234323701774)) (node (lf 125908377247941) (lf 8707754990291166740488) (lf 125908377247941) (lf 125908377247941)) (lf 1925227) (lf 1144003925751349272))) (node (node (node (lf 4630814725) (lf 878307492533633076) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 7896017206044386557996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 134153572876356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 135805995245751)) (node (node (lf 1171471) (lf 1144026463994478659) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 8264961099116549947444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 134156391448686) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375405)) (node (node (lf 5838675991) (lf 7896026202248525037592) (lf 5838675991) (lf 5838675991)) (node (lf 12953559197) (lf 9371954912317672259668) (lf 12953559197) (lf 12953559197)) (lf 1990887) (lf 3178869)) (node (node (lf 99517413499013) (lf 8265006121918684200988) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575462789314) (lf 82473304375316) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 130307900154029) (lf 878307490923020316))) (node (node (node (lf 4765048839) (lf 878307492667850806) (lf 4765048839) (lf 4765048839)) (node (lf 1071952929991475342) (lf 8265042159511796252716) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223433) (lf 8560036937906308562980) (lf 6510223433) (lf 6510223433)) (lf 208914457788476)) (node (node (lf 13959807116) (lf 1144037459110920259) (lf 13959807116) (lf 13959807116)) (node (lf 31339772813353) (lf 9371909858729212428340) (lf 31339772813353) (lf 31339772813353)) (lf 1549285556453179416) (lf 3391803)) (node (node (lf 7896026202252887867526) (lf 9371900836136794882072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575599) (lf 127552476479496) (lf 12953575599) (lf 12953575599)) (lf 15638241477) (lf 3359103)) (node (node (lf 88859811120685952352403462) (lf 810742494416699432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416069) (lf 8707754996888236507156) (lf 5436416069) (lf 5436416069)) (lf 909359) (lf 1144003926019784732))) (node (node (node (lf 10268778629) (lf 900827140743299136) (lf 10268778629) (lf 10268778629)) (node (lf 64325255864357) (lf 7822230230848925761582) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 130853024677926) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 29139004497941) (lf 864774695634141208) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288703129) (lf 9371909859828724056118) (lf 106115288703129) (lf 106115288703129)) (lf 6510321693) (lf 3457357)) (node (node (lf 101715094446217) (lf 7379472334386467536924) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 114358336749576) (lf 581699) (lf 581699)) (lf 6912794663) (lf 864774695835664408)) (node (node (lf 31338833158153) (lf 864791188308672552) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 7305739397988488773654) (lf 114912455598217) (lf 114912455598217)) (lf 202317522337872) (lf 123158389325864)))) (node (node (node (node (lf 1204359) (lf 819750800632234030) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 6715398563727063498796) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 2015350) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13798732086116386390102)) (node (node (lf 95118293049483) (lf 1008916280780783688) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857884217955877012) (lf 9371846805035894243374) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 129755660517446) (lf 1761367) (lf 1761367)) (lf 3359007)) (node (node (lf 99516339626117) (lf 7895990173451506008088) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 8265096218100487585864) (lf 4362575925) (lf 4362575925)) (lf 123709958095056) (lf 3162467)) (node (node (lf 157234323701774) (lf 8264952078723155656732) (lf 157234323701774) (lf 157234323701774)) (node (lf 7822338331541218279556) (lf 107761535320076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726091) (lf 107212853018652))) (node (node (node (lf 13221568645) (lf 954862087988478004) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 7379517379178834346028) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436432399) (lf 130855172161606) (lf 5436432399) (lf 5436432399)) (lf 9372058511608756486326)) (node (node (lf 122887) (lf 1008922871206674499) (lf 122887) (lf 122887)) (node (lf 101717107859607) (lf 7896071253637961613364) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 8707746009480191049784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408175)) (node (node (lf 5838921751) (lf 7527136356769936703512) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 82472499068936) (lf 1564735) (lf 1564735)) (lf 1925315) (lf 3309943)) (node (node (lf 1026919682631049378) (lf 7896107269240841109532) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575395639430) (lf 1212436) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1067481769849749676) (lf 918820090991370268))) (node (node (node (lf 13355786375) (lf 954870335600754742) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 8265060173910305767468) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 129753378816036) (lf 6510223437) (lf 6510223437)) (lf 210015244697662)) (node (node (lf 5570224147) (lf 6420169582758764707864) (lf 5570224147) (lf 5570224147)) (node (lf 31339772715033) (lf 7822284278442500816950) (lf 31339772715033) (lf 31339772715033)) (lf 190221686292554) (lf 3408193)) (node (node (lf 13745439023113) (lf 774704900767809564) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 90169080578056) (lf 17114325167) (lf 17114325167)) (lf 15906676901) (lf 3473791)) (node (node (lf 127005875298439) (lf 1144008871808172072) (lf 127005875298439) (lf 127005875298439)) (node (lf 4899512329) (lf 108861718052886) (lf 4899512329) (lf 4899512329)) (lf 139654017663206) (lf 107213926793256))) (node (node (node (lf 900803497552822404) (lf 954868685058244672) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593337380) (lf 7084369475098456277038) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 8707691956389057855526) (lf 1744981) (lf 1744981)) (lf 3514795)) (node (node (lf 29139004465157) (lf 1143997876691861528) (lf 29139004465157) (lf 29139004465157)) (node (lf 864792845495992472) (lf 7896107289032050409536) (lf 864792845495992472) (lf 864792845495992472)) (lf 761933) (lf 3457359)) (node (node (lf 828746454143238280) (lf 8264916049926136627228) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630403) (lf 7231952413996934955016) (lf 1630403) (lf 1630403)) (lf 16577847527) (lf 918817891967852568)) (node (node (lf 10920940896786378440712) (lf 918839882200645672) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 936859236700815496) (lf 101166076067876) (lf 936859236700815496) (lf 936859236700815496)) (lf 7986896979) (lf 810742501865848876)))) (node (node (node (node (lf 1597579) (lf 1008901984982138926) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856010252) (lf 7822203208151649861676) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724082829) (lf 129754720993336) (lf 114912724082829) (lf 114912724082829)) (lf 16577880279)) (node (node (lf 11610988677) (lf 954875276826345539) (lf 11610988677) (lf 11610988677)) (node (lf 31339772698647) (lf 9371864819434403758126) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839052823) (lf 130855843250256) (lf 5839052823) (lf 5839052823)) (lf 3490079)) (node (node (lf 6641530511650192507012) (lf 7084360455804573614104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074925) (lf 9371954905720602493000) (lf 4094074925) (lf 4094074925)) (lf 942147) (lf 3342691)) (node (node (lf 417827) (lf 7527091322972686172188) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1163278) (lf 1630279) (lf 1630279)) (lf 1071986469458493610) (lf 878297595318222876))) (node (node (node (lf 11074183301) (lf 1008905279020367907) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594819598) (lf 7379562415175108132908) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449698319) (lf 130855843250256) (lf 7449698319) (lf 7449698319)) (lf 16577798329)) (node (node (lf 95667109314694) (lf 1144030866671910996) (lf 95667109314694) (lf 95667109314694)) (node (lf 7010591510958326464662) (lf 8265042163909842763828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272585) (lf 8707755023276515573828) (lf 6510272585) (lf 6510272585)) (lf 3375413)) (node (node (lf 100615582834823) (lf 9371810764144247308312) (lf 100615582834823) (lf 100615582834823)) (node (lf 8523358271) (lf 7674521149379438624776) (lf 8523358271) (lf 8523358271)) (lf 8929278100447367282850) (lf 3219847)) (node (node (lf 1368103) (lf 8265060165114212745244) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 127553281785876) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 954870333855924252))) (node (node (node (lf 11208417415) (lf 1008906378532118582) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 9371900847131911159852) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 8781478931584518651940) (lf 15101206733) (lf 15101206733)) (lf 17114718399)) (node (node (lf 12013723795) (lf 7526974227183351070744) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 8265042165009354391606) (lf 35737953443865) (lf 35737953443865)) (lf 1827027) (lf 3547567)) (node (node (lf 3825410071) (lf 918820090991149084) (lf 3825410071) (lf 3825410071)) (node (lf 1441187619047702584) (lf 8781388844198808289288) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9003074085041038983332) (lf 878287699444989976)) (node (node (lf 1035927981061849222) (lf 963865983540641832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028745) (lf 135249997512726) (lf 7047028745) (lf 7047028745)) (lf 139654017630382) (lf 98960543219752))) (node (node (node (lf 2885804043) (lf 963877535526600768) (lf 2885804043) (lf 2885804043)) (node (lf 101716973740181) (lf 7896026214343152943150) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704818709) (lf 108863999754296) (lf 5704818709) (lf 5704818709)) (lf 3178765)) (node (node (lf 86321931657363) (lf 7379472332187444281368) (lf 86321931657363) (lf 86321931657363)) (node (lf 516147) (lf 7896125303430559924288) (lf 516147) (lf 516147)) (lf 15101305037) (lf 3211609)) (node (node (lf 1279072873654419468) (lf 7084333436405832597532) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 46734412161093) (lf 8707691939896383438856) (lf 46734412161093) (lf 46734412161093)) (lf 16577781927) (lf 954870333587488792)) (node (node (lf 7181017131) (lf 1144019866924613672) (lf 7181017131) (lf 7181017131)) (node (lf 630859) (lf 130852890460196) (lf 630859) (lf 630859)) (lf 7852564533) (lf 918828892922937388))))))
set_option maxRecDepth 524288 in
private def p25483 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d225ac4b50dc2134a709c057076d384602b8df18af235da6d9c5551b6534461a98d108e6b015439a46a98da61aa26f7c403086137262868d8e9acf068c15e8d668573068c15c857f03b51cd60d187349b6f1ab41ad4d5180c63542243c4871b910e0e1b683829a93068c15b8d488e7f01741db47358afe37ba38cc5951b6d1a162cb84e4895316542d944a78952129a2c8c6a90a421b4c38f45678a06123a1d9c37700ae0eca023c1e9008e15b46f840058ace164430d87350e721cfc36987190d0a148400281389c1f15c42c64e0d841a092a366c7510d9a0c12705c331052d16de2a585b69c130ddc2b983eb0765381e0d18d489be31b9c2f9861b1be21aa2702c62b058912560b480768923124426d84949c070cb41134e018c5612ca1cdc375073537fe28281869bfb14942ed4dfb89c613842564df98616092a341c73d0d0537de151861a9b670dd401e8df684ff0a0c13f83128dcf066c6d946a78d4e1b9a6fbc4290731129e25384e49beb050c0bc4df387c616326f8c6d30e71077e0d181de8e5f1cbc399c73d0e6536ce2b68db28b6f16542db4def8572077a6f6c5950bb5187634686988c33083c189451b8c3a146c30c4deb804e12d20e6c19b0ada0aa40e64de98aea361a353c70b0d4d379e270842a896b0db42a3847d070512ce25984df096935a60318d689bcb11b425845df86ea177a252c56b094a0e9a163c05300ed0b16162830d058d378e007800b02913786005814a875f0ddc1d7429980ba0eca14ac29906120a526efc6571bbb339c0c94ddb89fa376628485169a93018c6a44dd7821e14142474dd588b616f20a8c161177105360a880170299374e0d0803b0369374616e82cf05b224aa5d7cdd11772057c5d74dd182c6056c5e94dcf81b2047a2dec4fd0a2d16e62de85250b7137363a486b38e5a1aca6e5c1fb047906f62ae81bc9b9312142724743847a1d0c3a286b69b8f0d4c15f4dc581b2052a6e0c5230a4a176267fccff04791ac66e086b09b87155469d4c9f81b2049264ecc9d193e178464d4dad860a36b43a04dc18e8a1d4a6ddc1071b7536fe1a78d589b7b0dd427e84ff07391b463ad83050dbe1b423aac7550d8f1cec3634dbb8a0a06226dcc2bd0c91197e32f834f0bb136de32e85d69b6b069410480249b670a840e64731869e0daa392c7250e6136c612e83129b5f010409046e5834615ec29f467d8dca1cf433e4dad8ea21b326d5c33b06b936a618e864a9b4f2fd460781e718013696191864a9b4703640904da18a060e142164d9f868604b40c94d9d868e02e40ca46c986761b226cdc3270b5a193a6ccc51106c2106e38887130db5105620a84d50835365e27b85a70e5104a624081808247048c0078128850f068401a855b050e06ea6cac041072d364e28886591b23339438646898e761a226c7c3570cc136362a783949b1715442c64d878346361a6c4c1a30b0207726c3c2b703bd36160d1857503b9360e13283129b0318343244d7f84ba0b02364c31d06c11a9635286c88d971c9436541d9834607626bec46d09c935ee2ae804307311b8e38586e28d4b1cfc35248eb859a23aa6bcc5731aed350e06d83128d2f350c34b43b186ee0ec26bbc377076535a61bb8d689aeb0c2c1284d5f9abe1a5a6b9c5bf04a135c633a869c9adf1c342884d01803a052237bcd010ded35b62ca85d69ad71bcc3a04d698b020eca6b3c57f03bd07860d181e09acb03640a44d6388b6145a6b0c33506c9357e3a8870c9abb046408380249ab7040c08980249ab3081c12843658a0a0d926abc503091935562be83b786ee0eda6a9cd450a2135461bb8581076d353e0d1858103c1151627f845b085915062a085450be1353617a88f68de71d4437946818e4a1a026a5c4ff085935262c081de8ceb19d437b4d478e8a1ac26a2ccf90e1d350e3a887409a83141c69fc32f03151bfe1968d1c8dc31b8439f86fe99b3141c66c4d3d8356315269dc5950b6934e639385ec9a6f1b0c39d87469a6b081c1264d338a5e14d42eb4d318a4614942eb4d2f8cee1d2a696c0890e9f168468e45ef8bde1c9e3a787510e4d34ae08e8391092934a668a85a90e9217b4395c6750e5534561928d149a4f33943a046558b961952692c32d06d5348e1778cde9a4306940d383129a3f0cfc2e58d1b9a360d7a68ec2070459346e66d865899bb172c66e46ad8dae1a363a2868c8cdb342c1ae42058cda1ab410246c18e8a1b0268cc37906f6139268bc0e50bf6123a68ac4fb1a2716a43274d1184ba343e10383310625343627d81809a1733e436b4d09866604340c44d078316061c19981249a0b13ec3264d03822a05ea2efc559073517762ee852d0bbd1b761ae86798cf21b7235ec6790d791c5e33687170a4133fe67f86589a031cb43ab4cff8eae1ae639686b88d6b1d4435a4cfd81b2009267dc46d091d1ca62f6864f0e5233e63a2874299ef0cf41b08cf5832a33ce36a8cf18ea21a5a677c5cb19db0d2c675c65919d30654673c7590d3f1c4c34f4ce58ea21d3a671c0890459338618482c08cf71d3c3ab867b0cea1d0437b864f09aa111266fc32b06d5337619f865906c2336e3a787510da933660568693866a062a33bc6770d25335e229851086cb043c0c4436386ca0be41b14cd589de0c6c0c04cd3867a064a668c4010855333e16a833906c5) (q (ReplayFast.packedGroup 6 0x1bea69cc5a91a7134262808d0899b7336c32b4f55814a061a7a9c34f04993d462bf81da84f3180413c4f4f86a20daa7a6c0ff08e6038a67fc34b19fd3cee1a586151e753d2e02d81d8847b07ec05c823c9e9317347a24f4782860b0a7a2c34b0cb119ee2e5867a9e8704340c24e9f847a3a7c2224ed181ca3b427a0c34f1a453cfe27b864e9cef07ec73b4f3d856e017c6b24f3b826e196c79ccce7032d35ce0578d728d5f1b3435782189e270d2c7894f378d7608f2751c3470172173c1ff844d1d453cd62ab81b69d7b06ac0fd8ebc8d771a7c35d4f339a2a3cc63a08ce51e5f0d1476f4f2d83f61d043a486b50d661cac11c821903ce17aa6a0c0a51a813cae0fd821c9e5316b427b86509b3713dc6cd4f2787fe105a69cc33f1a713c4e3278f130e81371e0e88dc69e4b01bc0694f23867e195a717c34d1c5d3c8619186010c993c7e19a80a3030a03fc08580691b6a3b6a78ec74119ca3c5a78dc45f09fe145a788c09f1e213c66103835704a13c5e1a58ede9e2b0b641ae4f1399ca3b7a788c09300493c3e20184311e1b10b4785c55507353c26367874a9e0f04ac1624f0584b23bba781c5a71e030d7477fcd0b0c9d34e62e58d389dfb169c3254efb8b4e0ffc77cc64f1def1b4c2094ef58c2a0abc779c7550cad3bc61ff84129ddf18047594727822a123a2f4c7270bd13ace1918eb30c993bb6363869a9dd715641cc4ee98af6076a76ec3351db93b9e28585169dcb11bc0714ee383ca31aa770c1d1017a092a76fc5cb0cb13b762808e989db7028c0c2822d044e042c76b4ed9844e3b5e2ab81ba9dab0ca427d85a10c9d3b4e08682929da317ec14942ad83820ab2767c3ff08893b362ef84309d97039414a4ec98b9a34e2748c5271d2119ee33d86589d8f014405f4ec58172065a761c0611ac934e669c86589d8335c42224ebf869a0bac1b54ebd8b52345475dcdcd04313ae630a82590da133a61a58ce90cad1bde37b84429d6f0ffc7584ea39d46111275ac0ef03013ace69b82789d63196437b84449d5f0a5c18882289d5b0c3c1144eab82360622754c6cf0eb13a9e1a782509d4b185432b4ea39ae2065a750c57503b53a7e35e86f88d0f1a1c0b346918dde1a4274ec03500ed15f62be83b28da71b4c3a54e9b8ab606da74cc0a303151a1e34686869d2f089c74ac20b0b653a4e020871c9d2314d42d94cdf869a0b8c66f4e8f807e06d2746c34b032e195c745c12b0c260b0a744c551036d3a1e0db81b50a46002c0ee4e8580c20ec2741c1691b893a062a88e7f806a06e21dac3eb076937ce2a78df28d4b398c13786a499fb016467e4e7d81ba0092133c0db04cd39ee04080be9cf3037408f4e3180b638c273bc6cd0d5e0872734c03b037115762ae8e689ceb002c0dd4e738aba010c7214e7183ba34440ef4e6f807a0e5a255c4ab076d39b62ae8043073939ae1a68d229cd3010c1cd43ed8a9e0fb4212448980821222212c03d0849399e14281ba9cc709bc7314e6580c235e21f3c57307cd398e2a481988b3f10042cf4e4584ba0b0a352c6a505c10f9e1f382988cfb017c72240678cfa019a730c05500ed397e3358e5d8cfe023a72dc55b0375396612e83530585395e26c84b09cab0cc468e4e53814e10ba728c13d01c5393e029816d00ed39362a881b89c97137c28b4e498c1a1242723c49f07860e9a722c5750aa2390e0ef81dd037634440dc4e418aba06ea71fc32d06d638f6187822c8da31b4432d4e3b8aba06e271cc0350369382602b8e089c6f043471ac3331c67141c0c444358d460662217c42f09ba10d2718c2470dbd38be174836a9c5b09741474e2b8afe0772714c20f0a7d389e29685b29c4b18342454e238ae237b2710c3550625387e2bc83b69a5713fc21546cb8212038a004c6cb00111d4601b87458a9e0e6239ec32f03111c263848c528e77141c0c3472d891a138c21645df89c2145a244c4890bbd1c8e02b83b0876b015c1da47218806021a38fc54b0b191c762aa83988e370d4c16047138ae216343318d308e230244012470b8a02061a384cc5503d6312a36fc57b03b91a063408008876b15cc1da412989de04a2212c3750849011e1508046894b0dbc25241ad8a0634aa0ccc19903590e061b68380839f066c0e743a786de0e9a0e5c19b03951a8636f86a08d2b1b7c34a46cf8e261b3a378c7130e211b4e38986f08ce71b4c33946718e1619c2380c70b0e01164e39685928ddf1cb437746ab8e5a1aaa361c73b0d851c1e3a287068cdf1d1433743058e8a0c12376c7450dd91bee3a886fa8d8b1d44362466b8e7a19aa2c9c7230b251c1e39085928a431c7c29047058e3a1482381c71b0a41135e38484d68df71c0c26b46cf8e0e135a337c70509ad11ae37d846a860b1b3c18240098cde0022335c66b001119c633880088ce719cc004429986ee0a620dec1a1037936561ba8d949c3b0d3c6924d8d86ea36326c3c05f1b0d386e2ba8d8a83bb068c0ee41db8346076a203c379080d06ee0d081ba836f06840db41b9834206e21cbc375072d0e761ba839c876b0ddc1da4267834e099a23ac37b08e906d60d081b49a0b0ca4682439986ea0e621cac3750729359e02f8d669bd3017c6f44d4f80c6353a6bdc3751af5109621283989c330c4418782c09c2f009429881dc846311b4256422b84560c2c1184e1581ca) (ReplayFast.packedGroup 6 0x11cc272508386320d82453c8a711560092344c60d0a0a1a22734c55b1cd20a3a745c34b1d15156e147855b052531560fd8c548d13046c67d41678d361a240b350818066048283ccce50ca93cde19f83609dc7342c1b04dc79a163412215c503085531562e78f36983b19dc3ac4b6583e231aa5b1c69520f12d565b18b5503e22d92368c6d1168e300c0f68c1c989713d46e34b5796ae31547718b7096af2d5c0f681f3189541de27a831b1b8f03c40c04b61827e371a13ec33104fa41da5abcb5703ce2d8283fc5310a6e175a6efc34b04ba0b0483d86130256377a806c3291a19181e238861f0c0e403283ec0af19dd37761a58ddd1e8933ae1a58ceaa0930ca4824507b84ba0afa839c08920e541e63a68650a0ef088418950758e8233947524b9f98022e7c11b8c12853b014c0a44235853a08d2602c311044d2fce24080fc96870d2c75281371bb92d065a081ef03d22fca5a0cb4303c62d02368c6d103d607a45a746d1980a07d45a1468786521a1c686423586820a8411a86d0a0e719dc7cf46578cae3b443a9507184ba18941604ceb840e092c69a80af0b7e33aa837c251049615ec836c05503bd41ae6738f489fff0d5c7ff506989021932157c12d055d3f9e2828fe6a0cf3d446a781d900be12ca319c0e50c65419683282df05aa27ca832c93105a623d2831c31d0c99418631a8660a0bf04ac0c9505d8c1a045414a505b8aee18da6c7c5d51b1d3ffe2ea85d31ffd4166044822ea0af318c7508c82a0ab0cf481c8360a0a7381c259505182820eac2594e8b99e2339432a8e8b0325413e26d84e3086541360d39000a0830cfc8204d739e8a35cc0ca504b9a5e3e7a824ccf90d1a13ec7cf864f0112168472a5047863a3372822c20b0625410e19881b10c160a42820c7410e9a3ec436e503f8b5207ec10c4ffd815a3ff281ec5e30c9d40ee8118d0ca07333cc0c9503788da375a81ac4fb0c9d40ce67c864ea063097c687502b89f60ca48158180a05f162c816c60b0c9140ae6978d04a053017c0ee5027820a045c012502589b20632811c6ad06c14086364901f8daa40766788d9ca037148c6fe501983820b4c631501786220c2c7145015826e2542809c31106160a42808c931025e2bb2807c4f30c9d403613085f8a0170a441499009807e06e2803c809101a14fa802c5a914ad400e27b84fb137d37263118dc8a003097c0124fff8662343c69082610a7d3f3e28183851f9e122a79bcd9d068e3cda7fec507031918ce2fd82968c5b18cc3164ffb849a3fdc1284ff9807a0ff2714cd211c520c4a7fbc05b03bd3fd66c48d9e9fe700f41ce4ff1968a3fb46004e1387fa384c1fa4fef96e631b47f6c05503b13fae13e83129fd316a46084d1389e6344a7f3c11b03193f961988507015a0634142c28504553f8e1b186d719f23f8618e8f3e9fbf175429f462d8c5a14fa2cfc20b0b3d3f7619c866c9fb7341407285fb09213f6619e81949faf0cd4056822c9fab174c2cf4fd38cf20d82755c3331d553f4609b81929f9f138c2154f3f8b4e3cfa7e6c11509213f2e08d8fc9870a12427e3c2df06c53f1629f862903a60b027e1c33d06c118a631086290a7d3b261a48ec89e3f3eb478f4691864a1a427c1c60d1f053ebe2828fae9e8f0d547a34fc188da3d5a769c3331da53ad61908eb49c8f0134723446b86e611aa102c19d04090236192808c9d4b0d147524f9f86523e7a790c4f31e4137ae1eb8dea895715e42554f3d82d63cf2741c0531d053ca61938f289d330cd474c4eab8a0a3aaa7dfc66d1b493ef619783649c77010c71d475187e21d420dec0430379364678b8d9119ad3eee09584b09f7313ac22b8510811b13e40464fb79af636cc1134fb5823206327c1c25d02363e0a768c32909f61a3467c81811da234127d9c4f301e20ca40c04fb199e233940c982a30cad3ebe08d860d091d3eb60518f429f5702947b04fa9825a334a7d3c625058503f603c802901f93e9609781929f4714446c9870d0b7e33c46df8fa1815e0652393c60d0e4d3e7e27d81829f3b141c0c54b31974a2e9c0f28b309f37016405f4f9982a605d26a9cd530c9d3e5e2bc85da9f2b0b9c179814c844b00ec2ab822503713e4e29685b49f23017c15b81d89f1f002c05f4f8d89f60ca43274f8b9b3a3626679835e8d03018c6c444238d661b6207ec68101f90fbe2aa803707de108a7c4c62b05853e1e2a584a89f0b152c69d4df38ae637ca20dc41b19ad3e0e17382928e3315dc38c4f818082373a372c5950dc912961ba837707f1019e03384a49eff06bc113442388460e627bec079011d274e2d389d29c2f068c70b4f7b86363de619e835e9eef188c2564f6d825e0642739c58100c639ca046c08d03051a4622584eb011a060c3488f6c9eeb15542a9848a9ee7166c2724f71834a068c1254e4989de3ad208ec11d1c913dbe1ba837908553db62758f269ed70ff41fb8573076d087e27184e10961086e10f82fd04350f4e1dd83d316f13da605780ce9ecf165c2034f658b9a32aa79cc34b1e713d8e034817a9a6f043414a4c6196ba31840f68c5084f734dc13d425388c60342127c253061e093a7b0c10f1bfd3d0e1998f4288f70ffc37d847b0831032e04480ca9ebf1b3c3a58f209ebb198c57d4f5b88ce1bea7accf090c9d3d1e31a8f469eaf043c246447988f2))) (q (ReplayFast.packedGroup 6 0x12d285bc017216d4606053822a9f7f0c5c2d48fbe9eeb13f467d46859eea1a142d9517fa01a18740c9517d9d6a18747d2517b863a16a477f9082a2f30c840c0517580b636128a6c34b032d39d60ed81d90a4639d20dbc1b5036e002c29181dea0e30b9c8384f578a0a3d5a7e5c60d1f953f561a1914c841f083c7ea500389da400a7c1c3331f0539261908e48895701842554fa386963e8a23dc4f108f53d6618e8f589d730d1475c4edb866a3b6a6a9c4ed1aa539f61c586cb0049389618d9174823b183485e811d1c4a39f42484953928612fc4a9517782863802448d177112212e44475033863a40ca82ec2f320b945de25f84c5116945d66db81829abf04046af517396d631940f48c7ca2e334bc6cd516f867a3e928b6c05f1b89338e7688f9f0622338a8b5c70f0a212df65be8510a2d324242658a509acf00f41cc4c4d88523132651cd670959328636b835c96df138c26e848e808f32045b78c691946011c6505167861a0c1c1485165821a05ea7f9c1a11fe5458e19f8d92a2c30cac398515f862209747fd4fe786663f9a365c46f0d9507b65a28c0f03da30028aec31b03053fce0d282289e6f0c7479b4feb825612ca6afc4731abd15362a6855105213bce2a7839a85630d1477982b09d5f3abc49c84c116093abe26384b91275394619f8ee28143028401246cb84be1b2a4ecc34713b138862ab8e7e9abf097c7284cf5860e198263ac30d01c5316e1988eae989f15541ca4c4d8aaa3fca5becd5f03252d6e19e8cf485030a047f54b5984ba38825aacb5b16fa2d640f381f316a92df65ad81f503d62d525accb5903da31325adcb5b16fa078c0f78b5496fb31d40f28b7c96b7316c62781e916b5456e188830b052d40060f18bf49a4334848008312a2b3015c06851579a160d8a771c31d1dc6418a7cec0a51f39455619e91538a22357c0ca42ad86820ab20a8c15116d135ce6728cf1040e0d4c6b951518a0a3a628a7c0170016049a8a6c137032d430630290c08d633cac3588f48a2970d1c7d25149845a00fc76b46af8b521aba887cd5b02f540d6194868d19f23e7c81a8089221d451e7a491459a4e3cfa88fc5cd04b20d1488f81fb0ea61a6435b865b03260aa411c51439a4e193a861c4fb218634528a0c13f03a20b1280acdd31d1e0612808d01520210abe1a182ae9f8314147e0513f8a0a062a89ec05f03c140560969014a18b43144f989eb059a27f289dc505091944e6054810b030937f62b88dfca26f06ac4fe45918a0e042c2c85135a0ea3452899c1371de944c677681969ffb0cd47fe418f825a063a7dac505066a02a47da50fd81de43f2897c35321b544b674d8f351ba606f474790ac82cf059c0c9456983562fd22b2c5650ad217aa2c8c0ab030d072e0cd8591039544ae53982cd150144a636a912799ca42ea892c31d0c9d448e5b883c916d90abe34d86c7055d44861a1834b15e1447e0fd831f06090abe12c82d1055d19461918650a23b33e479f511b99f2192c88ccd47060a09ac10c51179a6212a2802c5a72009434667990cc9a1b43446865115844e16542ab85b2a227188c6f251118c4a1982887c5a1045544360728492a21718d46f25109815e3f62883cd2d0dad08fe1a7832d047d44161a58ff484ef096413b4d1b867e346a881c48d091e18241cc51018a6614e42eb50ff99e233946b94eb38c0213cc07a8eb2a1d3343468280e521d143f607a89c2a1f70c8c79f50f9a19e34bc79050e58652439287bc2db1b6e3ad2872c7530eb61b7613886dc84af0c0c12b90e4a1eb172c2e78aaaa1e7148c2ec50f184c60b0a12accf119ca42bc7a280af04a943be10a86cc84ab16fc12a506186aa4182876c309058543ae6728f488cbb0c4432e50e98bf633ea0c7c3430d8a33c4155818f21cf06fc057824a84e30ca413850e5858206fc11c4ef5868a3bd2871c22721c3155c86e403b840e3474114803b21bf15440dd50dd806a06ea86dccf119ca3a2c1888d72847f081c69687530d3235ca11dc23f060208ea86cc62b0286381434084b2a1af154411550d5a132138c6d042718d1a33e468682711a0909e607d8278a1a718243028fde9fef15d47fb50d184e63412867c32109ea03ec0c04eef89f603ec77750cd86720d7a696c32909f61a3467c8d2c9ae70d2c6b950cb9e6a32127e8c3431fa134b67cf8d2d0c9d43263468180a18f010c720468f8d1e1b0c13a50c5a18a2abc16c8adaa18b0b3c1698ab8a1871d2c33b8eb4a183182429f4b6389f60ca45b18f9ea17f138421650bd86f60dd42455079a0f21b5285dc33f1dbd42e618c82189fbf174c7ef421d8632087285bc00b024142d6149803f052142ce1a58192a1630d2c7d850af86960652856c5030866138c24950ab86661b4a854c5cb1885429e2ad8035051d3e260958f888da704347348f42882b10543698d9aa14b33cc6cf5065a0ca2b6c49e82d713f9428e1d483faa143083404c87209d9717ec765509f8aa2153414a509d8b7e02bc127509b88da42661c28d56a12f423c3a050938aa616d232ec65d2125425677682aa8ab70a3c2ad81b8a127090c160509188da140c1c2848aa11f339484785bf1e89423e1a18cf119ca065415380af0d9a07e4128508da112017c125508b8a0633ea153c3450caa0a9c0c9508984a2092c843c57b03bd35f62818d7ca10b) (q (ReplayFast.packedGroup 6 0x21143f78cc785b23de23f4c7a9087a0dd41bd86d719f21fa466388451eae3c8445c4cc78fd21b6c37886d719f21dc41bd84ed20c617ec6eb8c5191220ddc1ba8511089231441fb47e98db61bc4205843d0f9a1ece2768cd68f531dc4205843d06ea1ecc3e687c509da1ea436b8cf920c617ec25c8fcd0f7d1ea63d9840b0f2e0c743d482d321991ece17987710046006c1bd8faf021a1fa43d985fb1da609747cc4c51a35e22423f4c43d0906314444b47b38ee20c7427690630e9a19e43d490cd05a61fa425c87e68f530bcc3d48f3704ba102c24185310a52006c0098cc70f66226c199810d10ae390c1474cc7863a102c21e837706ea01d48b283f70f9a11748cb87b890af0d5483847a98ee2102c21e837506f621843d4885b1eae12e442b4cb785e6314603a91649893106c866487f8de2335a3b8c8a106b210f43344499887a22141ba837b093210f44508668893321fc25c84c110f61dc47ab8498988333642da4c3f88161eca5ddc509095920062d385a91001126620587ae89072eec1e4849906ea120c6154bbb86ea12641bb8c2689330ef424c4ba38b4e22aa450c50d11412df61a18b7c974311fc5e0443d881614dc2948d19087a13fc28085b30f72169c5b1c44d187910f668c840b16c646ac61f85370a620ddc1ba851707ea175c284863b087a2e8c21c8c48887b14dc29885d706ee30dc21e8ba11776172c3e94ba3887610e45d18bbb093a1f1261fc5370a620ddc1ba8c310a2e0fd42eb8509187e18ec620849d23392eee1ba837707ea0fdc011801300ea0304683864121792d8e5b185370a621ecc28091ab113631445dd85d70b9630fa628d1ab113614dc29883770bae172c61b4bbb96c646ac44d843b087233b25b1cd1906ee120c8d3477f8a2a1392205c40b06ee0dd4241877f184e0f24615477f88160ef4205849986ee120c1ea8c3289070ee429885290b1910ae697900c811b45c4046440d89f63bdc7c6440b996e120c206840b16c622e2205c40d02fa008c0098ff906ee0dd423083f700ea04841fa8cb708162d8c3bf8bbd02c6191c60d440d98a2120c215840d0a06004c011801f0036229c46885370a5241fc2d985a7215110ae241840d09b210ac45088c2881b0dd41bd840c88570dd4241840b1ff20ca427d85370a6214a4011801b002614ec00f842b08ba229c2d983ff1e7e169c3a4874b0dde19dc20b900d011a022407290070922183472d822a8857120c23b840b065213ec29b852906ee2eec21583ff0b663cfc2d38741198e126437d48a186ee0dec7bb4483881613ec28888a109063fe41ba870f0d1a33e47cf8f8d0112168422e842e914332dc450870f0d1a33e47cf84111f19228620584fb0a21120e20584fb0a2232dc1ba870f09063f6c4504cb79ede102c65b8ff909f60dd48db8fdb0e1e144477d51b7a37e46dc2058cb7237222e28dfcff908ba3dba8dec503217946de20584fb236e144438791bb8d1a33e480684811a0946e68da88a0a36f3dbc2058cb71df63fe28dac329232d32de65b8d198a26145468c51b38cee3ece072900c9df70ca427d80230036004c00f845d1df6229a7b7c40b196f0dd4614440b88163fe25ddc8b9085622aa207c33f06bd102e229844906ea0ddc1fa91b10816103c27f8f6e881f14dc29485b302fa008c0098c5102420ca41ba840f0d2a1d3479f88a10ef603c45b18bba881f3e7c0448cb71f66103c3bd4cb7881e2282205c449065214dc29480230036004c1ba801f0f1646cc2d988a708163cfc2d3874b0cee191c8068163196d46ce29b85310a5214ec1ba842b11723ecc34a874d1f1a34542d08e53200d46c6224837506ee2e5e03a83f6881f102c1ba8b97081e30b25cbc375172d46be8d788b5098e01d43c251af8972130403a877ea2d713ec66b4fdb8d1a33e47ed900c881b46bc245440b881a102c8254d2f9a5e3e32241c68d19f240342418d049ff33fe444b845322d53fe68d88ff90ea546c63318f17113531461ba837b09fa31448d7c48d235b17ec072902a98a30dd41bd8c50a357142c68c516b89da3fe48b54f6f86f20dd47b7842d0b4246a6044904ba0963e325b1c47d08fe40aa215c37906ea0dec281848b085610b42fd85a101122d8a7fcccf90d1a0dd4682900d0bf603942408491111d30e60188ff880cf16542cc8250808b01140334bdf864e16a4276864e893f127c5eb84a11871127e24f849d17bd30be6178bbb08fa2f12617c48108fe30ba63ac46f18e9469e8d38c3b079230c28d3c3db078630ca8d2cc0f03e2301a8d1cc9b03e23202879c59521e616ca8d0c3290cda3e328cfc2e71b01399e01f8e66a33b172c465419b833617cc15485210d52073a8cdc5cb152d466631384aca32f115c2d38d52a32b0cbc0c251938b9a364a6ccc33d1b31315605c8c54a3230c9c2d48d52a31f13b48a941298dae1a3467c81291a09343e1988d0f208a176a24ac053006612528c6c40108611a960f186a48fc71f8c3f282cd0fb9133e0ae849f099d462e5fb8c0303ca2d1a117c331014e08ba81dc31d207546268118cd499b71a3463bc70f19ad317619f8cdb1e6d314627e848a96d72dac1de8b6c96ff0cbc89f4b5d89c6137424541ef83de2d745bf81e316cd07be62e81ef03d2314262ecc5d03ca31da8c3c1ef18ad4616281848aa30701540ee44b588fa) (ReplayFast.packedGroup 6 0xb9472c4499862e3c5223fc87f0e9510f620d8f78881f0c5c16d835e8027004c43d437989d636421bbc4ed1b210ba6287866880270de42878012852f114c142c5cb22c5004e009866883df0c6c207401383de20bc3bd82850026129414b82e8869302bc5cf42e989320ba214bc1ef050a14dc29480a31a8216cc17a8e3e850b07bc19685370a520a5c0518d410b6638f4142429786ee22441a4843d052e1dec288870d19e214c46ce847e8a6322441a4843d052e1dec288870f0d1a1c3467881ef1f461e4c6cf8e4910ce337c425447f99ca3c5c413437791220d2421e82970ef614443868ce503de1f4c7a48fa30f3d0d2621e84ed052d0a160f785370a52028c6a0878508fe46542d9828485d31f9c406906b215d0b8e2778d9080470d341bb401f85c635fa00dc3492325004e0f7882f0a62004c1a7820705d23fea009c0230036004c00f8e16894b0d3c69a4499815e20bc5cf880c8817028c113437b825a2df20f7c40b087a0a5c0f7879b113611248c8437785c639120f7cd4103dd0dd6642918716e507be21e889b08c607bc1bd84991136008c00d8013003e030c8ca812505e2458405f41ef865e3afc400843d052e0de41bd84991136112441785310a520ddc011801b00260dd40f783f9018e46540dc81df024a093c17887090fad07be1bc85370a5216d4224882f0a62006c00983f31c9a077c12787d70c8e07ba1bdc89b0a0a34fc0638d4106ea0dec450848b0c821292384c709110a078c5b247d9a1fe35ba3ebc7d70fe21f642d48ec89143226c21e8462913710f414b889788a63032448c43d08a60a5a447c0a70859223662085b2910b318c0f38c8290f710f414b42e985d23872437cd8922dd216e8a18f44909f0cf484146918b561a42417c5370a621dec2eb47c5865e191c3984785865e0daa3bdc43d06f20a5a3b5c07508c51d7e8688fd0896f45bc6798f7886f312dc332849911421d7c1bc831d064620ba1bcc379232e1dea3afc40b0ebe13043e2437986f20dd40528507086610b42d084491aa51d7e205875e896f12643328023003612dc011801b05ce20c4450814a896f05243b5837706f6143431184b68ed7114c27685110e1a33c442787851fa21daa427cd9f10b60cf4427485b9b3e3e9442d486189de0c6c6cc485189da0c746cc4845a23a1b5a2adc25d0ab5208e18e9196901b102c3cf47ef8742110a3bdc8a509821dea249c50309251f361a3917c8f5f18347e647978e5611442c385f08f1706ac629453b8c022f1223fc02300260cd40519151024a061214bc2970a6e14c4294853b08161f3423f831d06460c9c4428845200e350405185b317462f042ddc2851c7d11fe20587cd0046006c009801f08fe35044538f3f0e8219942dd4771889a3c9a2ddcce508161f3419788d11d7e3cbc430447f910a102c3e685370a520de41ba85bb08fe14143b8878b05b60d8c36b8cf91e7e22ac052843322a216d223fc26908161f3429b85290a7622e4308860108fe14dc294837906ea141c05284331d3216d22ddc40b0f9a0de41ba88450b763cfc4558507014a10cc7f385a1201e22e22ddc8450b761e2c442840b0f9a1d3433c8ccf10c21e5c7c188b88f2f21142dd878b097a19a445088c28b77102c3e68333052e14dc294810d1f5a38cc2da90051781120e0528fe688ff16cc5d18c4488f73e346938f44852f1e5c23f848301ca12643c588b901ea21141998e331156019429b85290026061404480a3018220340dc85bb0f5e0a5c2fd8f290e821d24377847a852f1fbc00d8295052e0b9c186831110c2422441181c11fdd1e5e3cb87cc89070394437447f81ca0ddc1ba8483112e0fdc22e87970f9a21bc45c88510a6e14a41ba85b3174611fc5c4486f86ea0dec89d4851893205843c5479789321e2c07283750f2e03bc248860d10891ee619587b8906b141c7aa483184ba0d547d347f987822d3a3f4c2f50f7d1f86191866d1e411efe03a817a8d5b1ab40c047b984ba0b8c14947af8b5a20323cbc8b901e21e2a24cc771087a1e5c44284ed09320dd41bd840b0f5e3d5c43d8f210e961bc466b88848f2f1264134843d0a5214ec1ba837b0f2e102c3e68f57117218443008c148f2f1994276879709320c8c3f0840b236214443878cf91e4219343df85fb237a3cfc3dc47e788161f4a3f0c529093209a417a83770a760dd41bd8f570c221f843f888bf0c0212e461188cb059e45dc43347e189320dec1ba8f57069613b43f08c510e1a1c3c6788ce519f2064c32a8f21094222d23f0c34b06ee1ea46788ce503261954095861309651ea6276870d19ad1e5e17a849904d210f4241852906ee14ec44b87971f7a223c3088601184622444509177113621441a58fb10e823c823cbc483187d12662418499187e120c3b8849910de20c47de810d1c6e223c241888d0a6e14a41ba85b30b4e2e8461644998ee212641bb8375172e102c3cb82f50a6214a400d80130fc201d4398916503ba1ea23f0c5370a5211742d987b90b4e30423d4c1bb0fc21e965a0918a8f2f0cbc19587a48ee31ea418e843d06f20dd41bd8797108a13b420587710f4a3d5c628870f19f2193c2d091970b5220d43fc8507015a10ca3cbc7e7063a102c3f48cc70f2d1f9e18e87a90fd23464276877106ea0dec7ab8d2f0fce3c846a28c509a5f0b641b14d19887a)))) (q (q (ReplayFast.packedGroup 6 0x1d9e135834d0ff60d3c40b835110c614e4299852b0bb216a42da8f648cbf0c9c2d484591aa514ee5d38bad05522e721b3c5d101723cea109c26b06ce084c276834f06a20cdc0d0853b101e1fdc3fa83231e921d4c67c864f1e7e1ffc6a0877d103114ee29c852b0b6a14cc135865f04260d3c1a8853b108e204c2d48f648a7709ac1a7834d06a20cdc29d832710c6209412c8bdf03f636b229dc5390a5616d4299826b0cbe0d3c1a6853b0b523d9440b453b9e622f7a109c21304d60d3c1a683511012233442e881f223e21021b4c2f106d509ae13581a5034e0da4189426b84d60dac18a832b065e14ec3fb87670f32068c0d381a10cce199431d8809101e0b043fd83450efb13ec41d87530e1e1db632c85e30a211d9e0d181a11cb514ee2d4826a89eb316463881e516e909ae29c852b0b6a3042109c667002103d61cc848c80231f8c008802101ea20b43b682130cc6221c88085cb04d63b7408f87ab01de20a2135c5390a561ff42da85a91885084e3b6882d0a560044010853d0c22049429d887681eb03d433184f5063a1f8c29c852b1dba16d410987631176203a109c663063a16a41098c450c96190c3a68c1f0cf20b6c79b878e842716a40d08bfd063a09bc1358363067a1b5436b86cd19f2084c43580a5173113d618e86630ef903d63f1852b0022008429e811f113a18443b380f50f4220dc07884f481eb22c407a80ef0f7522c65e286010cc6349a44ec66300421f8c008811f063a20a444e88b10eba1f3c45dc2db1a3d22c60778f76913b0c743be48298cc644045e18829113a2efa414c1a1176a13f43f181a30c8e190431d8bb919f62f1477d88ad04de0b1441448ad803200840a5489d8a7214ac2f285e1177a2f0422f85b28a7703d429d477d905a337442347678fc61d9c3be4871867e44a478a486b863a227242ac4ff1d9920ee3468cf904e234345fb48338a7214ac66c83350b663fca38dc1a3034e1c6a40cc5a90f311f8e40c87e30cce1f9240cc7e30a6614ac008801910320bd441d883308c2191c1fd83fd1b7a37641db48338fc6206417a85330a5620ca41dc5330a5601d4419c58d10d6161c33185390a56221c419845f220221c42d985cb0b4e3332419c83310d52066299852b0346068440c80750b1a1c22419c8872202172c2288cca903314cc29581a3003200840d381a102f205ec5aa812b0b1a118433386630c76221c4198dd902a63c5c1a582c10eb20d4c34f8ec5103120ce008802109fa140409347e3985a1b5436b8cf119ca20cc3f1866310751f8e67c831d06b20b641388f210fc6198c3e788bb1f563cfc45647e38596068c85986550256184c16287e2906720cc0d08bf70cc60c7436b8cf91e7e1a3436a8ce510763c8468690bb0f9e22b47d588ba907742ec42348338dae33e436a8cf1063a0bb442a88291fa23cfc41d88330a123c6a42ac6d70d1a0bb442a8cf9067a0c740d091a11a1a198c3238bfb220217845ff48558dae33e436a8ce51e42215433188b121761f3a458c31d1f56227679f8cdd1159215636b8cf90daa33c418e87bb10aa140479f8fd1113a22c422f8dd89a4f1eec69388ba8f370c5c3cd4f9984b23bba7c0c33d1e42342c2074f778f1e0cf48728f1689eb068c3b386631eee13d487c882d108e0cf4356917f05963bec095812f1052381441d4f778f421eac3e784f30c0239423b3c76721f21d727b7c6130c4619543e74f5582863812793c7591dbd3c7e19090f69e23068c0d08b550f293bfe28691129df73bec16882cd0ed93bee3b382d510593bde0088021034e0684148828f0c1a0482769c33d2072213a757ceaf180d2d6e5ad83629d9f304410bc21717e93abe0d181a120023002054c353040e094419a831304c609943c980970152009273ec44d1d9d398e12886e50495396e38487d49b1336240c94e4189e619ba715c3a1088d38a680e868a9097212c7904e17a23219426f0c31d1dfe0d823c9c2070f2536d61038d590f27092c68e8793044d35be17981748d5b0c6c35681ee9abb1a3467c90e89ab70394346900c9a93123c7c0848a9a5f33c46694d27867e348618b84fb21ed345e3468cf9201a345c3264d199bd235241fa4cfd856e3fb2110c22104460c4a673ce630be61a8c399861a8547142c2ee429f85460a7c6394cc797da0a845f04073889a365a036c07300da0092628c0810072004a620c5710e3d30fe02e83b0985b0c747e140fda01a03f47cf4c15827604fc0504ba38b2e020c2034013802633f25d0c0131cf92e5e009904c96cb004c8874b4180263482468c013204d232e00990c09187004c7ef48bf8026434a45cc0131ffd22d60098e289157004c80b462d802618b2372c0130dc9229e0098fc48c53004c31448a58026356a450c0131ab9226e0098f109123004c78f4885802636d229fc0130a7d0096009802490ff35dc2968406808b009c1e0804490f700dc1cb48679c560b0c0ec484ba1d61d02417cd270ca9209e16690cc901b15f425748018b52169c51547f185aa44123f3c9bb158243e458c47d78aea41b23e9c5cf0b962aa23cfc5cf23351e6e16d84b68087010c71d8e551c81086e0d5821a8143004c04a80a08e23004c04e871082af2f4c5a38157177114de75785368f27004c2ab86e48ef7003c6f04537960e2c2c25e893c8a633d246738d9c8a53) (q (ReplayFast.packedGroup 6 0xc743f847db8a0a228467d46219c0e328a0d7c1af172d126e0198495004a037425844158c42099416142b38b5a10520a7c00f0016053a054c2b70566038a004c3531ee2081c12581d1102e2094189832d062a02a46ac8d110b7e00244f3895d09f6126c33189fd08a6335c87c91971aa61c3c4fc89f70b421a3481a88bf1059126e4ff8ddd13fe126c477834b02560b0c309865b0ea61a3470a900c89370d2c27d80ef22fa45fc7c489fa80130d4c7b882070496074440b8009067a189416182e1901e417a004c3531ee2081c12581d1102e20941898315015235642df800912ca37747a28e8b02561d4c3ac874105861a7c31590af12c20b844b180cf1e7e117c4af42e189da126c8b1400986a63dc4103824b1ab234440e888170b7e20c419e829b1bba3d14745875921ca1a2c36a869f0fb61f7c7cf900d03de42bc03c80d5005205641708049001120c627d833d06a6081c12581d1104a356468881d313da3c7c47b80c91a6634c40378e631c8608aa416d00d1053431c281904f221920961a98f71040e092c0e8881711360c4c1968315014e02240548d11104a0cf441485a713d2257c27d90f91e3e281c4798103027605d2414c825067a0d4c825895f12b23cfc3a0874d225e19e44b2840f11a604ec7d3482593ee257440fc5a7209520668d18bf8902f0d4c184826304ca226c6da481380ea05e23fdc50d0ff5126e21b849b0cdd203e18e880999e21b541b0480588a636623ffc31b0daa1b5c678868d19a6056c0c0465d86aa19723fecfad1db51fee0a1910a8f9f0bb47aa401f869a007a3e4c2e710611f0618788aa884310845d147bb8aa243722cfc5af0b3d0fa61f48e1085ff0c7c88c4235846e08d212bc2ff04ad1ed61a988a68f670c8468647af861a457a13cc32904f11eae193903e8f4f09942fc47a588de1232222c33b09aa111474f86f905fa3f4a3d0d05d1c761eba3cec33d13b11e6680e870c8f1f40cc36b478186ae0c4a205c33508151da612c913283473abc0d181a10c8e369a3b3c31b23111d8e346870f1f711d7622988508d0f114c430465785da4362319c5cd1bb9148632387a484ab03bc16e8686845f17fc2fe852080430ca4169835e80330cf46c44011845e008432b8019045e190c331835900220b9c12a42838bf61d9a12ac4fb059606940d082550506218c3a18339101e378471283310b424162141c2cb067e18cc0f787ab06620a0c36b8f7519f23454402425589f61da43c783390c660cc412a4743a2ae345232bc35900220bcc117802186b20044331833d0342008432b46ad867a45ea299c1fb0b9e1d0c68a41a7834e068470540198cc6006212ad17b0ec5006600c8359002214cc165822f0342008627d8e511e6e17ec36b8d5b052900661ac80110a660b2c12a8ef7060e068c00c8021034e1e3c16a878110c5095629982cb06b200441178255067a195e27d917b0eba195a12ac22f04aa14ca29ec45f10a9095619f82cb06b2004400c80210a7a054c0ba82cb0cae0c1c0d181a501ca40343458ce51f6209547a488168caf069c0d08291235a0a3a29ec33f09f60c6c0d181a71bbe14f418386130cad14f60d181a7034214f2299c22f0a661ab23aec331101d14ce18d833d0a661d740958d888a670d6400882f30a651d760d0835900220bcc18d81a320f6459c2fd87e28a7b0b14160812b060e064c147869901ca4322299c5330a7a18dc6128359002200640d0875d118e12741db8c188d5b0d64008853303460064010853d034e1ab431b82e71dee0c1c3c0c14b057d1d7619f831b09f61e62319c33f0c651ab61ac80110eba08bc18d8781067a1ab4437878e8d5b0d7c36a8ce51d4a12dc3b446338636069c0d084fb0fc618cc356478186b200443ae822f0636216446391050f011e663f18ecb0d591d760d182e7115a0b1238dc2d51fe908be38d8359045e00443ae831d0f320d8c36a86d719ca33e43ce8819224a13cc3dd833d096e36243e0812b0a123dbc6f2479d8f320d8c36a8cf10eba0cc477b82e71b3e1e9a117c7c909da1c6c3ae822f0f42106e16d841b06c508be3e484ed0e360c740d281a10f320d8c36b8cf91e7e44943da85a1045e20623ccc75d05be1e5238dc71b0f4e1e641ac81a120ba00443e4831d06721e84166835d0db61bc43d947998f7613cc38d87a70672069c0d0879d0bf618043d082f305220cc48bd87988f3b1eec279871b0f4e0ce43ce82d30f291e7618e866d0c991c6e18e8359034606841768f550f820cf43ce87c900221c6c82e87fb0f751e760d182ed1eaa1f0418e81a109721eec82e87a10f3a04ac19e8d8905b21e523cec1a3034e0afc16283550c2631743e7471b83460bb47aa87c1034e0684008833110ae417414887cf0f7617ec279864d0e8233c467286550c26128438d819701721e723fdc4f30ff612e43e447fb83460bb41ac801110ae1f3c3fd874119ca1954309871b1e921e723fdc8192249085e7678b99042e2e523fbc2591d651fd627690628fc7371c1af47ab863636dc83b477da15e42747a2476781ca3dd2154c4ed1dc509ae1939196842709ac1a68213060e069c0d082f105220a3c1548767034618e414f42a981ca17ec1788019004205243be810d0c8240ac788429f8f560a7c6638be2853f0aa414f8c628f57322c14f8bec8efb006401081690291) (ReplayFast.packedGroup 6 0x1de4001869311521f2c08d8843021e1e24207879b0daa23046788ce51b3a20843ba8f17119d1dd623685050c463bfc2868dc9095a018427285d30baa1dd2349c0030ef21f2c282878f0b5a1a4c405478f8ef2000c27b87cb0236210c08787890f1e103a055c099015600923e8c38508ba2d7421647c389da1ab23dbc323232d1ec616688a68f2304346af8f430e22050403481728ef313b41b983710df61ea23bac7ed08061f6a375c00309da13dc4544419901616b437d86eb08311cbe09d813f0e211bde1738e4486df04ac876400786e60dc437d40038cce001c3978667000e000c436836f06e2114437b472f8cc62222141ccf90d1a40341418d048a3f14246f244d78f2a00941c8848c800f1f74001800709ae198c28f831d10ca1cbc0d1c5910345135e33184d68e5f1cbc45744d78006135c3ba872f0f611dd619f84fb1091135e3e8831b09f620f2003c4d7000e000c3ba84ff08be376477388c9098622623bac7dd0cc622ba003c791000e13fc329851f1bb21dd2003c7910fba001c3db47758006001c3e184c30f61001e1b9837109f61bec003868b20ed135e3ee877908be13fc00187751dce135a3c8c00310a61dd433184d788a2135c3c848538a021f7400186630a3e37644298f9d10e60c54432487389861cbc464486599ba2262429c88b0986228a397c45109ad147e3ee844908be22bc26bc36f06e2135a28cc3af0762148c0058398800f0c741b883730d9e1d2c326833f0cde1a6436d851f0a323e9420780070e5e180a3eec44d06da0dc43ee484d86e60dc47548ea490930dcc1b8884c907b0cf441cc37306e21b3c36d836090573cfc89387408fbf0c7422685cf1b2d1f7618e84f70b4e3be23dec25d05ca3d1a396c3850e5a17ec7e78b5d0b4246a46d047ad889a3ac23d1c5fb0c9e16847e744d789ae42ea37bcf1709af172c37b41a186e60dc426b86a10325056e097811d8b963772001c6670006198c0ad81a10f5a1f4446584f709e61edc3de838508b613f41b6836f09a2376461384e10f863684097879b012a2f543d1806102391eb60d0831d06e60dc428087ad1c8222b427b882b0fbe04bc41c87dd114520e6268838509c202942a2482b8a02227c2308f9d1bb20ccc459879b10711f7e19e8d8905aa0b7c16d87de8f5b0cf434c86d70326057c1b141a182b61eb4444834b105622b427b8873034221f47d2869f118d068622d81a090571d4c78b47df8fbe3e0c7e5885282b70dcc1b884fb06521bec337868b0daa1d0434c900d18963ad43268d9f01ca17ec0ad882b025e05647bc88791eea21f2415d0b303260cf4444415b81ca056c85988490f7221923c1c5010a2d1dbe27b86fd8b4e378228ec5a10dfd000e33380030a3a1344285840906e60dc43b7888906963b7c3a98e41115a21e427d88be8a3b0dcc1b886630cce21cc44484f71185134627f8d62827301d40b94003867a0c741dc850f0a3e14743318003092e134437e8733208e1e4430b8c170c7a04e434c81930d0704ac409413986e60dc467c8e41115a3cfc27d88ba800f0cf428f851d0ea61a6436b8655032637dc7bc40038cc60c741dc850f000e000c469882b09a21e0c3e188c90dfa172c68486831a36377441e82cd027120ae18e882b09ee13cc66e88bb8f221f4445788bb117920ae19e837306e21bec33786d50ea61a640c98fd102561284791882b0f21234e19e831d06e60dc427d88d30df619bc34586d50ea61a648068f7903260394165812b094205d4791879091a7232c46448d186e60dc446148cd8b4e3e32206c5a70819232e1b9837109ae19e479b48c78eb23c5a461c34b109b1b3c793482b80ea199c0bc82cb05e60bb4415884d06463de245fc8bf0f6e3ef443948bf9baa0e1433384df1eae1eb245dc10f1baa137c84c48b1865636c2314c6291c8922b61b883730cdd22ae1948d528e5b140c8158d0501ca1d2c839872c914f0c747ee90628dcf078c37348a586320d7210ac301042a408c0c1414f829e393a450c20d010d22763238c069137009408f8125012e44fa41bc03f21bd20c624e8c368edb1b6c37886d519ca0cfc276876d106d154e2a985970a55004600888308fb700443ed449b8022126a443c01118a101b6008806c90ef004460a471180221c42050c0110141004e0088012823b004408e486f80222e82435c01116c920ce00888d08fdb004446547e58022230a3eac011117d18b6008862c8f6b00443da4629802218a23cac011114914fe00888a08a73004444d452b802214fa012c011004906e611081b8839b012c0e641a389fe145c2708fab014a3c3429e401183460042109c15b02c22ce20d3c0a5034b117406941a18a023762008c1a5034200443f684ed034e084c3f241a7867a0c740d0917b0faa20cc5fa83610f2a069c36b40118a7214ac43587e5002220cc3ea85b51fd121ae0d281a10427084c435832d106608a404487950b42412a435c1a50342380c10941e598c221ac63d81e5172521ae0f981e716cd218e1998f9c90c3114c6a9444588a6173c05c844522a921766cf8cf3199d1f762308dd88f67317c5c081e518f1069e67c868d1a2a40343d98d050faa03943ee85fb034d21661938d9b0b5a3aea428c2590609211e1988b589083407c1b0483789da3782418c8cb0fb520b671d803f0921209632381ec902f))) (q (q (ReplayFast.packedGroup 6 0x3f844894dc7888a0b2627682c9150e243c288870d19e2367c53b91970f6e0be453481931b8304ac3e44db78f6e247a51ac4ed0a221c346788d0f0e1e33e46d88d9f1b3628d2687c9371b3e2b52164c4ed17e5045e1aa86350a1a418412e8b59022e041468788850af6051c1644db589d62fce1a38bf29b6324dc44c88fc9b5b29244d8808d160536ae19888949b530c646d54da5865245126c4c6070c1614aa6b8c63d096531a631e84b0912b33e444a46818cae419a15cc68105720adc2594bf998d22fe26b1c0370739225676a88949ab737040dd4c519af63edc11440ad9ffa02b46284d45910a089a69fc5950ae217625d2cba51756079c5d34c6998d2079c64d4d339b3e2b82693c281044d347e2a590d69a2713646f34d0d8da21a041fd462f9bda18ba685c1eb18d1338e2869060999f413c8c24b81806e00cc246462f9702176a238c4710c5d2c966678b248f4f08b462285b28c5f18bc3d34ccf898e252a666c5792331332e26d84d92331331e73284ac9947081c1968ed90dfd1a5e34b8f8c82a305440b28163166931ee224915298f3148c7134c6385d618f4630cd8720a52ce60af8b3898bf413c2564c5d9d2e08aa07ac60901e90eb61d680530965316626d89e91d8612b2628c2271cce31161168557044d30de0e881471c0930964948c158f6e252a5ffc6810aea40a47004bfd9a9e18ec2ba913d09652fee1ef83d517092fce05c91528f331e6466b45838752160a468c25d0c560d4c17388d11c8a0a4c85a8da297db051c0a288f292b3378c6d1460f8c1e25625eac46d095a01846f24bc5852e262a5cecb9d19ad2f0e23f8f20977f0e1c2954bbda12246b484d4bb58cd619fa5d6c4ef09d226aa5d1c4b1095a05046f847ed8c4e1fb25d0c55d04552e7638787150cf222ca5ccc2d913c51fe634c8cf10daa22ca1eccb9907b20efc3fc43d998660f645a54b99984e30ac1e68b48972b00dc020817291e723cc04d80249703082c1164781840e1e025bac5a722492d566bd854f16a92d9e291839c96cb08b4115803f1109281e02c8d648b37166c4ffc085080d27ee80982268db71b6c3788fb893db45dc6b487ce8b6316c47e049e989b6395a2d8ceeb206d0b2612e82c88b5f16c42d7852a91e723cc01246398c7218f414949d9910a021a2c5c5890b1614aa3f6c46d0fda001c4acc38f230923ce442872091a3050c2944827862e209a3fac14111a10016672865519e2334c3fa912506c617cc2a190b10009234e57e8f211565229e1668601114d1c9e0e082aa88f311b4281872688271d043a486ef07fe11e420948d1827a00921d5c3ab07ed21361a380b91099233e113822b0a963a523fbc2d10fed232e00b800b024923262638b2c918f116c1c283f69187098c16448c186360c5c4ca477588de1dd245fc5cf1b9522f61738e58917713ac14b48b78b9e39f2459c31d04e23de2457d0c7092122b62d0904e915313cc27b8b2091470cd489c489f85ea3872338c6710e09226627685111a8a366a44ac68d19c5222e2d385a914a91c9627991248e070cfc19c8aee8c07180c3928702845f038c0124003800608ba07ec00301f9066e001819a8397000c0e5488980062fca339c0030ce519ae001866a800b000c002470580061c12381c0030e051c5e00187168ce3000c338465189e6180432848839b3a2a2a43ec343025a03c48bf4879864e344a439c5fb1b4921b67378d950e15219627d8eb485ff33e417f8da88f470c7419d835b0dae16a40fd82ff1f7d1e4e3d1864c8d571cb457b41f78d5607da132c25d1da1088668e82270f260994110485f9a2a342c45248538c023efa426c5d108963ada424c14d17a1210e2e780b91b3a35c473e42af855e367a41ec6d70d9120e618c8cdc905b1e647dc4821901e334c0ca804909da335c05980290e1d202e02480b1816200a63468cf900511f761a384530172463a3edc4ed22f51f2e2d4832710c11e3e27d86ac8053000c19484fb201a060c79f80d50052397a153c34b19e2339415386cc8f1306d474d882c8ef31c347dc4775820e42623b6c76d1e6d1bae17891608c3f1a643a986552166184c095802286e70e247b5437180ea35da08dc60d2121000e3bc800280db18343dc40078c4e187c295400380da13ec0368003000e220c18d811b119e0cfc41c40078006046c467806d06e60dc427d80070d9e1d043ac8f2f1a2a217c4058693865a3afa25dc075047b0e1422e83fc83430c6c09b8d888237000c3328883067a01b419484fb1071025e2e78347047901b600187790f960dcc1b8811b116e13cc0d088c1097612f444a87890df61d0434988cf109a3c8442f884305da0974199810d1e8605d40bd8e690276025c036469380061de43e5811b116e068446084bd0f121994441837106e613cc37d87411e42449442185a70b5204344548ffd101506860018779023622dc279837306e21a4c3c486eb119e1994441833d063a39040d086d702be0d7a375c7790006046c45b84f311a11a4e0018779023622dc279837306e21a4c7af88428d27000c3bc87910f95106619a80a30319046e3bc8003083222a408d87cb0a0a1cf43ee88828833046c3bc8003106a1f2a1b6c45d21a9046e08d808900061de43e5836d06e60dc405280a311521bac20c411b80061de43e58505023634fc441411b867a) (ReplayFast.packedGroup 6 0x1c0c0ea835506620974189820903620b9c3e48857051e40a40eb88328363028c1aa833104ba0c4c1049045036218b41738e451afe40a40eb857b1066409433047038e06001426091b513591c0e66f837b83aa1c0c1bd86650982001470884c716090dee00286db098213ac3b1837a8e07001436d84c1105a2a2a36dc66503a90dee4d68eb5156d0756382837b03aa001436d872709822bbc53182d506321c0c7fa8aee8e4f211c26080a30e4d211e2608acf22a23e0459646db8e0a0dec00286db09823e0c46446db800a07541bd84c1159e0cf436d47279fce232236dc6db081d1c1600281d506f613040cd89c886f722ec0ea4303862e06ac85c830304e90de616b872683ab00140ea837906f61304586437b800a13ac110845709820dec57742a786f62b62142cd270e0908861978ebe83ab00141bc84c109d62c344e48fb90e1a1c3c678868d1b3e3ad45778cdf159d056674182c4800b13b4423828508a605640ea8937000a0a9c46f833d22aa144405787150cf2420c48088bd04423c6449688b9104e248a153c28502b2075449b800519ae1f2c3878715120219e469683311166248a10ac33f1a1e0c7482082a7042a3e32687c6d521050a163ae8284908f075417447a9867a1c6a142c00502b2075442382851a1e33c43d44285964a344470882849a87336c72448478eba211a697c0af0011211e0ea8159135213bc00282e316062c941038cd71a5e1c3c423868d1d6a2aca697c9a91a1e1a643468d2d1d6a0cc45594b258f962902563c1ab0b52315a0eac4ed02b207543328d9112950756002834f02b219941bb8ac7065e1e1432382f1164a282c38281d4958f19944e084ed19ae1c343878cf10d1a367c7248ae7158e0bac195826483ab37dc6dd81d518c530960d5821895bb3c746cd4a358356315a0acc159146a19942298add09d614443878cf916ea36c256ec00509d6056451a84530a221c3c67c86651b92174c4e78c2506622dd456e4c2588a6199427585110e1e33e45ba8db6946b28d40ac84eb06f224fc7dc870f19f22dd251ac159146a00143758c24946b114c7dc870d000a1c3c67c8ce50caa184c1a790ff040e34bc3c282eb146934be44c8dca95bb34b446d4a3599ca33c4859877d0256414a4e7c335014634742d988bd866a081c0518c449137081c205411986a60cd410380a31a22102c1108185007e02f46a1889a820f0464083865d817602f401241599f7213ac3878cf916ea197422b8e05146a056432e8e05000a0cd410380a31a3a31143868cf11b3e33942d985951b922b7232ecfb90cba0cf40ac80050e1a1c54678867919a60654207812b015e088431588bd21063f1c4e7422186a60cd410380a30442356232ec1591c0a00141bc8fb90e1e33e422984eb1132360c6978a4906660b9c5ac865d1b91360e1a98335040e028c6c18d1d188a1684731864f015e0be48a94e11866a081c0518fb50816382e76b8d1c9a5f226437bc7b7144d056670280050dee38447dc833d0e1a1c3c38a8cf10d1a19e46cf8cd3081e04ac0ac8e0b1a5e213c4b54d2f8c5634bc72c4e119f723844135896c9c231c3c67c88cc9a5f0b2c1738f79063225a237bce05000a1bdc7dc8623000a37242df850d0e1a13ac2298e008def1bdc7dc419b863638440cd8f790d16057c69746f789d61c34387871519e21a3433c8d9f1c4e334c0ac86f7052e2692713c70d19e2367c67284eb0dee2b7678b8adc8def18ac37b4e15860e34b2708ccd50636066c0b18f788def0d4c386870f0e2a33c46b9868d0cf2384419e8cd3081e04ac0ac86f71331384634689b11d6a34b41988aba9c170cf4207884f12d13816002834f1c0a0cbc3c28ebf05e21c1433284eb1f721c343878cf119f2367c6cd8d9114791c1610387049b770cbc5bf8dbb0e21349e0518d269c0b00148da86651c0a1de46788d9f1c160bac897826b12f1382e135896a9c0b19941a782070dd638143db89989c0b43fc3bc42c9825a0d0c1644e038a7231126e3c30f0e0936d6095917e8e0b0cbc051840b22924652002cdb5000a0ddc3ee8dc68dc71b8c3824df7a02a369a6e3c665153d36d622580050cca36d427585110e1e1c346728cf11b8e2ffc6cf8f171505371e002866519f20d3417587851b8e380c6fb4dc7869a0c241968e8b1b8d380e12e8e8b1b8e22544c54e018de60ffc221839f095a119437d4df7919a1edc4bd4d33899634ca6f3cd691fd5377e6f884ac9bab15ec8144dcb919a23526e3c98b0d2228925ffcd9112351ffe22c89b2815b0cd4056462797fe2ff21d6c627075906861a181a08fa3140c3e8414f82da053a0dcc5570371066e27787fe8097012c0cd42b98572419a458c34d1161349e70e8207069e0cb4693483b865220ea6aec3291ab91f8e18d87e2833715b40cd4129865204a2010c3390041133e1e584ce97e7112c2278af2859303bc8bf4285898e2bf2002c453092e0b245f98dc709da00146e584ed0509372e27685110e2a19e41b182df13c5001648d833f22c64554288870d0e1e1c546788cf90cf2064c02480049b8f2fcc1648a8706f22a3a5f9c44517e5056618d8cd502b23de25f9c2c917e613ac2988b0294f7028c7f342c985920cf46e384ed0a221c34387871519e233e433c81930256372c7d4840f1fc229ec3e48a6c9b9713b4288870f19f2)) (q (ReplayFast.packedGroup 6 0x65453380af17da131c53740d581aa045c276866517fd045e1538665022e130426382a915421cb44c342a9898e132c17882a7022e0cac31682a91cb6225434c861f1b3e29e2154c4c709960a9c178832b055229e412e861f19f23b44731462d93162a945de8a968553131c2658d9f0d32397c30685031aba42444c041179a820a9a06ac11714fa235c06a82e31235035608b890f067a29f446b84ef0eca203c66981950256012447487c90ece0aa448680d5111218b253ec117121e0c748cb88631225045e08b81b10982132c2638a7d0336261c72dc9810236261253eca8b150a046c54441178362045c24184ed098e39a4544411783620ccc71984831cb6131c5448e5f067a0c7408b871b14f93a5e09b8b7c9cbb19ac72e41c9839208ea74ac7091c721b42743d197120122b67cf8f8d011222b2571c2e70c4a2b8a73ec4c10972253a734c2971549398e5ef896691f31f2c47c4e5f8f96287a396c72d08ba397c73189169cbf13042658a929cb7396c26084c715411cb672f89170e5a398e25f89109cbf1304265872d1525396e48a84b9122d396622e872c9caf08243904e518c1a422a53cca7d023629e26e7c5031ab900e66e78039006603226d8cd411ab616e462b4b618b2220d47ce80ff06122d846d84e498a1a372431185d517aa00425d1c50d1b92188c3ea8ba29c870d1c7624d0f89f6343c8d090ef1c49135e28184d69ab70cbc80a422f80de05bc1174c539ab6314c2c28e391d0e1b4213dcf210c0203ec13d4e4186423af269dcded0a4634ea70bce170d6d37d66fa8323223537f66fe8e0e9c570d5431282ed1c4f04ec8784df58d6e37d270bc32319f2385a6e6c3851b9a3682708c33d0d921b5436b8cf1032a202c0c94e0589f645ea701c46d1f7537d605c88be9bab0bb40bb4dcd880210bc84987d09b97173c05c823b032e06fc7834bed9f6a2fb477f4db1804a02ec8504daf832606545fdc0b3009200a25e0c2ff0dad2e1e007800b02a5211e5c38bfb108d2e1e1e783db07ba2e1a5a8cb5102c22f025c8cb9107922e2a6d2c04107312ec60068f8e966b01c4035802490cf03646d7421384262ec40ae8b34857f219c15f47558016047a32dc13f027614e2156c2590cb61d5415642a580be05e2120c34b03f6174405c8305054a09026c1d0a702e135fe38f8d768207098c0818ee483df41e40f74cff9ba638e406446b193d609644f940cb83f633fc0578ec90d6211240654d7385da37d26adcc831d12314a68bc76318fd32862288e2a974742445d144238632108a130c31104c2398a41bcadf026e2c6a37ac1ab13e519c610387fc833f0cf40cf466f863a0b3417f8ca08beb169c7894547812614e43fa806902f1071617681c485fb0b644f0420384b20b3489941c58e5e05e20e1c83702f5035e05c85cf089a0ffc2d384f7068e39f474f86f50df20bf410082030dda33e433786a10d7a1dc47788efd032e08ec01685470bea035c0e181c50ce122de45b8d6b21f533067b0810f0e5e05d212bc6b504ae1b32624c2d9180d2dd61aa9110965b01a40124b219d1e38e40bd4aef817222da571c3551afe39146ea866095bb04ac0bc41018202044401244158c4a0d5c103841505861f9418482631c05067e801917a833b06740cf86cc958704dc46c49bd86520c9c46a45e98b9a17a24a4c32709ee216a3d6c3ff0b961eb2211c4231e5524ce2e6885a8847108c6d442a5854a4532475c7710dde1d247c648c991920b4c47548c991da0b6448e48bd89fa123a45dd10706c522ce1948d168ec71d8c1d74851859a0682423ccc107ae2e4214ccd77053245623b1cc3f0e3f15e46b4824e8b770ff42b983f6807f1c7c4a485a7007e13e62dc8c10807f211c27c832d0e3e25242d380a3050a061448c876312aa173401f90f3182500fe11585bb188600fc6ad484789f20cb438f894911ca23343a08ce50ec6255475f8f2f12611d8e33284f88e3f199c27c47058a9616cc296871e8e070c8c42844f98ec613e44a487050e0520b606a80fc89f3198c27c482b866a1e023b1c4f90cc624f227cc4f90ec6255449f894b067a13dc8bd8edd12111d8e27c8763127a24dc76e8add11f91d8e27c86db12923b7441c890089f313e449f894b11ce2334382c74d0cf230b227cc4f9208e24dc46d88cd011a1d0447e8ce51ae63d2448746db863a20aa27cc6db0e0a24cc46c892b0b4e0d2c27c8de08e0b13dc1a187050dfa24fa382c70511b61c9e6d28f168e0b13dc18e904116e91c0e7f0893c8db724dc4a588df0d2b0ca466e462d85a638921bcc5a912e106c626084ed054e0de40d8800515c62bfc18e82d51891112e18b801886f3106c1bc81b1000a3e0c26084c71641086e2d48bdf1b9a086a20dc005036201b4260866515fe2b0c1bdc4ed08350de600281b1054e130457f819b13790a9e332806d800a06c403684c1165101b627684c103620014036876d15fd01b600281b100da0884571814d025a2df42638ddd0bc62c845ed91510b7101b6260806c851f0cc40eb406d89da06c400289bd0652131c0cd8b2115fe099475a900d1586039403682f1029a2eba132c68b0d1a1a54672870f0e9a3d1481e851083af0b9c13241d584b207520d8c8230db606c400284c104d629120eac34106f106c60d880050db61304275844b054d06c61bd8d1106f6) (ReplayFast.packedGroup 6 0x188c6e485d50ba61f946c4909f0c91187e32a90b30efa184c6f3460b95fe12e457e44838c0e188c6e4902f0fc90c9601e8eea85d3381c0ef857507f50aa6703889903bd067e459870e803f007c13481a51a22067a132c2d31175067e192801f04d206941308331033e06b427684530a221c343878cf104ca273c415852d0ba61eba132ccf9000a0aa41328cd31fa20ba4561432584d21bac0d242e9919a24b2154cd2d11c5099640888db1a5a1a62130c01f04d206940d8819f035b0d5c81883310f020cc410380a711e6206c1168c4504c200920cfc269034a1bac174401f803e06b40d884ed000a067c241833d063a45ec743419f8a1e26f48cb8901033e24da0d6c665035a3aac00f879104d206941a782f1036239f45a1826504ba3a2c38684b90fe509963ff826b11f506b600f81b10cca00140d6888908ae252a08dc31909d2201200fc863023613b400f826511b61ab446a42658f9623f43b0833d1041046e00f811b04ca1f2c260897484cb066c13284c1148909968c8844909820aa208dc01f06ee046c3e5896d12f20c7419e871b101e334c6e0896a8237066c26387cb1492046c52141ad865626f4132890511aa2d0c0d688fa84cb09a40d2834f17be1d0467c8cf119ca187c85986550942423c497401f8cca007c27687cb1b22242200fc01f0f960c9413284c114c5099630684c112ea09940728fc909962932192c4c1098e296a00fc01f06ee131c52f860d212245a2132c4ed0652099200fc60704d206941bb83250c56182c00f432591a218348488e510e5a0394192868b19e234ca468cbdf0e8233c46cf84c715d5182e315825d05e20cac305854d1b022342486c1b1000a1ffc177490ba2de33cc4274791836200143c8894691e7083405d8403012a021a474c45d166a034406980bd014122d622e8da084c302f413048998afe12ca00fc25d069e0cac00f81d31169225666885d683eb31fc5b681f5192922260d88909036222644a548338a9a402a192c32509de0602213c0d1084e032240dc20706623dfa40ad013049518de41981848a4f149c291863690233f4449547db8fb6240a241c50f11fa464422b8937090614da3ffc92d1686252a3f9c1b11f7225123c8c26b12091d9627787988d07034406780690141006e4e085cd0036377434187fe8e5b25e432f89ba82e3357c0868f430122027438887f500d205c2132c26503011b2e0378b2c8d571efc22e807501fa034423cc88702f10bbe0d8894684833d243a987570eb21ae434f824085c3033c76380d28553143c49d853709961aaa0ebc06f004906963ee80d4823714343118eff023611b47288bd5095a35946bc919e826316a4193893282531e3c70840d5804203541548a6881ab0084098897b063613bc19e881101aa05544078cd3032a30b436b81290d1a20b2098c13100420cd47ce882314d904c601080d5142a04c453482f5064e465c32f8bdf14da29ac3a58d410f7e19dc7d9897a826300843e18a1481fb01d40d2402181aa008407e84ed1b2204c20d6c1d70c3d04c6276813106560bcc7d6898b0652465c54f8693014e2a0c44a83430d321c3c0ca8511015e1124067413185e604c419482ef035a1e8450f919705c22a62177c13106520bcc0d6847905de465c50e42ef86960bcc046919108b20bbc548447985e604c40d6832909da11e4132900d01ca1efc2628a1a88f30bcc09882e103590bbe3df807501ca36d40bc42e186960ca427685a91a2a09948258741201a022467880e505dd06b6512865f1a2a2a5c3a591b30f7d04c60d68e37021a0b84229813085c328941358a9e835b1f2c4b3413189da14443868cf1216604ac6b740fd8cca008601082e880930b4c0d0402181aa012423c8fad067a0c74276815505c2008407e881512fa203c66981950e5a20b207ec0d5009211e401080fd067a0c741799197101e334c0ca8fd1025602bc5508a9b0d96045430681ad111205da07ec0d5009211e40108fad067a05544078cd3032a04ac09881331dfe206c4c280fd0e5b1a3408bc6d7185900867d682e10042045a170c33d05c21f2208bc97d01f304a461640219f5a03e425c8987025200844ef40f98c4613143038fad067a0c748cb880f19a6065409580af01f204a401089dd022e276a07cc9811306117405380f888f33eb44bf8329232e2a1c3968a89022a183423c8fc9151612fc542472d8e5a12e4545472d9f5a25fc1949197150e029c27686070f7a188c53b84c5150a117407c812b08a62df207cc21f13d212cc21883a90b5d012606a87a101aa012407c833d09da1cb43f984ed067a1cb418e87910eca04a41b040f986ee2a3a024c7a101f20cf4276872d00921fce25c917b1441012607c87910f7a0122396d17b143d012619e831d09da45ec8cb87f312ce012450b40f98f962862024ccd709de0cf4386870f19e21a34669819519aa4574024813101f21cb23b2c765178920b6024882d0301222603488f28ecf012403cc07900510bbe177832b0326065409580af02e2360c034806f06221c845cb476589de13a44c2472d9efa01e45da462d88ae3a5a20dcd91151d045e03a845d014e033206ac0d5022e0aa6332837714e90a9e2748d90822f03544858117098229c208bc0d514d2045c3b68a74822f0354485841b033625ec19e84ed063a45ec407871b142a))))) (q (q (q (ReplayFast.packedGroup 6 0xe143e888b5085e16ec30285528dbb022422480d28bef0c8438786dd0e2917d605380fc89d71e64547441b88a6364c2e8841a894713bc3ec446b887e02dc05986fb0ce6128c2fb846a85f30324115806f0375044e83780c88037044c07c801b034b3eb417a8dc70f09006e00d81a50de6044c33284eb034a0be42fa898a83af075c435401b834a03e4089836d05ea1994376801b134a267c2e680a709da0c8c71f85a110b5006e07c8113034a0bd433286ed05f2177427683230e5a173442d85a11c7e029c00d472d92ca173c1678c868ddb03e408982f50cca069417c898b130613b419180a71c7e115e2d08f12834b069408982f90cca169c22b41a585f203e4089832d05ea19941b581a5061e029c11685a108af114c06a877d1d92266217cc0f9113e044a0d2c77d1321044e07c81131d323eb43388d6119b2136c26c84e7034a1cb43db87ce834b044c07c80a31d32139c66c8d610ce21ffc28781a508ae4554057876a834b11145e18a9882271d740d2881b09da0c8c17c87b7135223cc66b870d0e1e33c467c8f210c9a26ac2fd8141022626b47e887f313350be63ee897e834b1d7407c898d103606944d484eb08ae3ee438786ed232e169c17c9153015e1df419882071e3222e43b88089188906964c680f9035a069240dc75d06ee26c23ffc44501a91f3e4698a8715fa1d0425c8cf119ca2bfc7a48b030c4612c40958e428de743ec3a086f315dd1f0e18e8f028ed703243b580ce828314342368eff027a0504272427b864209ea11cc33b04711ec62798f04823319c408c41399f5604e2177c00505dd1de6229803e8def027c40d4691865e1cc21b6c32d1c5d0d96276803e84c3035453941bd82aa098204dc09b1cad0086134802080db055403641b182aa06c20d1c4d918b1046e22f81a281f31ec41b6807502361f2c07c81bd0d221de467890b3054f04ac1b241bd854e046c3e58fbd037a1bdc6c88a5886db0db43d8c66502351a463db8a3286db1f2c08d82a71f7a06f42dc86f70a1e114c2318511187a1c3438d8cf10696364c85785bf015e1a442d3836c8def13bc2758970837b0a9c37b811b05ea1f2c33282e309de03e45198c770a061a3467c88b3037a20ea37bc2a702363ef43e584ed1b2219944bc4691869e35d413541bd837a22b2340c5871a7913a6062906e854f1f2c153811b06ee199452f4413a1f225e2153c7cb054e104c340811b05ea0cbc3988d410d2213a42fac3230be91a464258a1c88271f2c153811b1a821a0433284e914b21c6c790845708251a0607c811b0cca28cc19782f51a821cc4515860b909a0352153c11b0cca1f2c15390f912f216c678e8f20854f03e408d82a70cca28ca262ce09096511e623c817a86e301d423c87be86cb0bd40bc431f835636c2135c2f50e61032e2e680ca82370d94348811b148203e437b411b84d6046a10dc4a119d1046e07c83650d22046c10d831f15aa074e3e791771ae6015434081d306e10c7e09c8ab315fa234c30087470d8627dc13bc31f035609da10dc3650d22046c07c8ab30c16043c6ff8089043627da1b2c8230ffe046c3e1869101f228ac27684c500ea0d9452986010f6235cc51c44c58d221f0c08d85b11496131452947ff904603e418e87c30d22046c5158a550ebe12e451c876114a50d960878fc106ca37fc1c580910fe91e46897874086cb043c23683651bfe05d40b98309012201a411745b1821e11b41c88dfe8273043c7e08dff007a02442d887f502711d9616c83028ec30bb46604277859e09da348c11b01f23eac34884ed0f96289c5e18a428d23046c7ce830b106a03fc2c880a51f56141c19e84ed0d2202bc32e9153089203f406980691e1e02fa348c721004a01a40644687961243e455d444f81aa433c544436d943a113c52541038276040a0c1c3390f210606547844f15f5046e08d86870f9625b43b28a1882371ffc34380f9023620843488b2482371ffc2778687023603e43e58a2706421d8466b870f0d1a060c0c0808901ca0db451f84bf100a29123b0c4ef0ec1208637b8a4082ef0bb409f81768fff1a1c3ff47f38c4a1822343c6870fe5067e66b846d033d20462778b9c8fe703e43e184ed12d21fcc66b480588da2e8a3f9c33d0e2a19e424c87f2889f0d1c05c844f22a51cb63cc80d48237046c39688038f96290a396c11b175a1cb43ffc7cb12d91fe63fc8d9c8f170b643c54791863609643c8475f859a1d7a08dc68702351cb666b872d0e1d046e08d87c312e613a45e1411b81f2264c08d89688fe70cf484189568f5f364455d47ad9dbe2662304c2ed22820d4c713802489cb140c272840309ad0e4608785051bae12343048d668227044c1c884908f230b34687478191e623a2341c8f30d0602f40508f2500491df613481a481f309a407c81a4868b0d143d646778e821d2c67886770edb064c369ccf1032a067441640f9803e1e8400f80f905e604341998f43012202743698f63172d1c6e2d38a5881f31c6c3e5801f01f225e47a0876d12d903e638d87cb0efa03e43b68a5e8efb1c6c3e584ed003e3d043b0cd9114911c6e3e5801f0e363d043ae896c8e371f2c2768269003e0554194871b067a03e4401880f19a6065466d882c8e5b0ca43468cf920d2060238dc7cb003e3d0452182f3097213145228483147d1ab6179862b8c0e) (q (ReplayFast.packedGroup 6 0x15403684cb014a09ac06a82850f9628fa06ac055036201b405280cd01aa087a135c32310c216840d884c700aa01b406685a9014a290c10fc3351a3906c61bb801b0446015449f833d09da06c48bd89088363015400d80cd003e24a4111893f062e00141038fd701ab168443040cd86ee006c3ee80551236035406682ef131503363ee80550036246c06a800504462a3c3cd8aa9098e2a9403f84cb152d01fe052845d0691015602a866500fe007a02ac75d00aa1994276801b000a247c22987cb19ae289c38780a70d1a33e466c898d098e22ac682900d206a2ad42d085fb1051015602a82ef019a0c5c02a82db09da10f2066c0cd0cca01540d887dd12fe0c8c2768453098e14446a9919113561c3c2d0896d0a0633e4053864d045617ec0218b5d086503e66be84011f2e37ea02ac0f9043e20441ab833d09da001400d8317019a335c229880f22f61c548aa8cd311aa19e4057812b014e081c4138f791e32092c06488d90596015420a421f81f2006c0668811088a235a07cc0cd0cca03e4276801b000a236c49d90f91272140c0cf40f9819a199427683230972006c00288db1272113c05387dd19ae114c487870f1aa61a3467c85a1045645e432680e50bf6010c85640cd819a0dec1c840cd800a006c1c8826901f20334008831f09460eaa066c0f909da001428380a500360e4413588f31d320c7c19e850d0c4637243ed85d51e421d043a58cf10de2064c7ec8511025602bc224821f096603348428b35076509ae2768bc3083503e62768005014a0e4413480f904d6128c142833d22f6006c25f88fe8947029419a8fb51c16226a135c33704d503e625c80050a0e0e4474c80f88837111448a43ab888a245a07cc0f90f360cf43ed4391800a0eac1c880118c4614342368d7d095a10042018bd5002214fc2bc8cf51c650e4600d86650722200c263844e872319942768005014a0cd41918391098e1e64229841b15110eae33283ab09461f2c52244a38cca006c260844f8f9623f21d5c323000a0294332833507561f742298a8b08371d3c6a943ab8cca00140528323066a13041c8c01b0fba114c6a9874f121d0d961858720869322d4201909b070a1dd459a83ab0a7d0cde66c8004863f1f2c48242ef89de350a142c45d1b9909ae3ee80f911f1088e6a08004843710043f6420f9ba63a3c0c341b38fea3d3401241818d1e45e20bfc723076204ce02e80c881630e447b040219cf2122a002c0050cca0602002c01b000a06c400f802102fe2492010c01b003e06c41b2818100420d3c0588923125218b47dc891d0e1a0bac86d40b18362006c60a81810042006c00f80b1065e1a4475f8285036502c60d8801b0f6e0b8c46f40218036007c0d880211246182c49440218362006c60a801b036204cc0c080b10042083c110890c841f006c0d8884d026502c600d81b106ca21343bb85cd1e9204c46ee8753026a02c410d41b3859606c400d81b312961da449641b38302356c16581b1003606cc4848d4d0b4e0c7a0d9c5b903621da42d388ed146a23ea0c0c1b10036007c0c08db7126d060600d8181003e06c441189228303006c0d88365062e1de46cc417f8f6e0bba099c7b71225008646f88d7109a239a00dc0f9003601fc19682f506d60c3418783370266029c113822d02fe43840108449019e02bc0ca8ed10d31008607c807f065a199413582f506d60c3c09980a7044e08b40bf90e100420db47f6801b066e13bc8a985dd069105fe00d80f900fe0cb417a836b061e04cc053822d066e13bc21380d3015e31ea0bbc17502f201a43ca413381f201fc19682f506d60cdc00d84ef026601d43f4817901ca04ac0c9869919e21a34386817f0dba1442099c50f08c6225a03fc453003616ec0c080f902ee106c03f845d026606b427785110e1e40d46968223218e394a099c453089d01fe07c8177083623cc0c085bb003613bc3e584530a221c3c3468cf9089e06b481a8d2d1a0a157418482230bf622b410781b3237613bc288870f19f23414346900d06521c3443a8ab515ae09b41a18b7d02661b348a9807f005106ce17686250c1217e40d987b4889f13bc288870f089e4124343444f840e13bc28884a31c2a1c3a20dc01b09de16ec22985110e1e33e40c080f902ee34b419888cd11a506460538552830303e40bb801b09de114c288870f0d1a33e46969035201a341419880e50bf622ba0bbc41b01f205dc053855302ee140c2dd801b09de17dc0c086d30e1a113c3028cf11fa20642369d16b0035181631282ed0a061c3c3468cf91166341426f88ad0bf62dd41c78e0f0c9117de28784eb8ca619a2227c70d0e1e33c46ae888282ef05dc20dc453003616ec27785110e1a1c3c678868d089d05de2fb841b08a6006c03a85bb09de03e4288870d0e1e33c43468cf9201a3e7c68280e5011217ec5b78491071613ac0bb819116fa3f440958eff110506463ee8a7682ef040c6ea8177025600944428191015e021a20dc5bb003613bc1a58653083517de2dd801b09de2fcc288870d0e1e33c434685f7089f367422745f7803613bc2dd8bf30a221c3c67c868d01f20ca4682864f201a3e7c2fd85a101ca02242488d7b045516ee229801b09de0554288870f0d1a33543868cf119a633e419e831b09de17dc68284810da503d627184dd01ea2dba2a9c07508ba) (ReplayFast.packedGroup 6 0x26ba235c0051395116600289b888a700143e3444f800a26fa222c005132d10f600289c288670014509441b800a283220ac00512c5104e0028a088757001450143a5800a2a721c8c00513110dee0028aa686ef0014546436f800a2c3a1b2c00515550cde0028a648607001458f42ff800a224a17ec00516250bee0028abe852f001454a426d800a293a128c33d05aa04b43f88d9f05f64252102c207222a3472101c6311b1d072628484d083231f0412840f7860e38f2075c005016a2ae44d78a8d01d603dc0028a4703f60d1c27d80b90b52385c45f40f7800a2a3458580b901ee2b6c7ea869d0cea173c5778ca1160217d457c40f7800a2a3405c83471572189417685cf116e2c0405380fd15f2328437c86a10d7a372a075c005016a2a3458589af09f62ae41908b0f0b9a3d248a381310ea61d5c5808a4719f219d40538d051e4217ec58387d115f202e465040b5800a04fc0c880b5132e2b3455790c5034102d60c8813f016a001418e89c70ebe268a036c13719e21b1403640b5800a04fc0c890c5016a084419e807a816b001419e808f059a1e3c51d408f90be01ee27d831d1ef638943f191a10daa1b5c2fe85ff0b46169c35a819d0d1a403407580f704da1b3403d808f0cfe19ac1028717016a17240e44191800a04fc0c8883f132e080619e878f185a06f636a86d719e236ba0cacbfb0325064600283370c4a0bb409f8195037a08044e38963067a0b6424c87e119161b5c4e18cf91fc226fc24e81911a2d080609f82ed066e18940ca81bd06aa080416c827100121a64884420185da0c7410141bd800a08044bb8963037a16a416c90ca84031e3c002831d14c2275416c8302832b001419b813f052e06548108988832b084419e83550c4a0bb414d831d0ca613ec0ca86c91bc23b8c36a86d70b42168c2d385a50bfa067434682711f3e4034645808901d603dc13686cd03f20804116808f061219fc16087330cd61c5c6a8851b074a31fa0cac005067a2a9c40e82fd063a00647bd81350daa1b5c0148cf10166065214bc005052e262417f8976852f001419e84fb22f60a5c5114337827e19a2181cc8b09420062101c01906de22ea0dec00512c61e2c4bb413f8cc6080c3c78839133216a418c833d066e270417f898b027e27140de87e0827f23cc27f845f0a2e137c2d4813f134a0b344138fbf0dae17ec6a386c10ace03941818964827f0bb409f42ff867a16a40fd809705fe1ada19bc4f7037a3c0209fc45f020616f40bb84df027e135a101c203066e1a5456784fb118a0c6c19e8a1105b230b400c8e2516b61d9c36b43499d0a0ec4391914f02e50cde101833706ca0d244288413147a297c1768789185a20ec36b436584060cdc1a48365067a21441bb837b08be029c067853d01a602bc8708195206a1a621bdcae714160bb4624437790a20cf47f085a70e82468467882cb05b2065469789f486cb0d2419e8365014e14f42d08f8d0e9a19e424c87f913c50d9619e87f9153e169c5cc91a0869313ec18d8155067a30b436a86d7237633c4346876c866f1a541014325a0fa033a18fc6771fc1080e10188c113922654438896084070c7c192833d0692080c4bc80a70a7a259407e85a1093226ec3cb86d884070cf410183651e2e1d6c19b895686cb0c5c22f84ff0a2e138405382ef0a7a1a0c07e800f1e16040c438895a86930d24810898a86930c5c66e43378cf21262192c33d12d226643d680a7063a172c3a987570a7a33e433a85a1224a192c26a84f30bf6264c3e8898f08a21fba18fc31f062e0c944e0887112bd0c9619e8fe10e821d346728679093242ec4b2431f867a26447f0874119ca1eb2177c4ff111d0b8e32e80d0852f0cf4135c31b1081088e0028a311e42297204cc10f206e3d847e083250b2205cc39d80990fe902ae28380ab004a0d940c5421f800a2d5c501419f800a28c43f08a5c8337001452391371571033676c8e3e80ff0ce44294055800a0c8c51d8a5d14ca1804279805480db3f5487382aa80ab41d4326401b800a006a00fc5a90b4e290200dc6f514750016002801b003d001600282e300d9001603f806d09de31dc0368005019a01543468cf91f3e2f7c7c680890a3a28ca03fc07f00da13bc002805503361eba03fc005003601b403f84ef052e247a03fc0551576066c494406d80da001427680551b222662002c00505de01fa002c07f09de001410f85031cb2067c00d82e300aa254a10fc07f21f2006c02a894f09de001406684530f960a5c4558903063e24e203fc21f0996131c19184ed000a01b4066807f044609ac22987cb052e354c4b7831f134d088e276800500da015411189ba80ff0c8c276800500da033403f84530f960a5c6a9897313560c7e2d080d4843f0154036801b11ce0c8c2768005019a087c13588dd08b2197c6a988d50b42035414b88da84d70c8c27680050447117423f8792843f13b400d806d178623820dec2d912c906c66728cf1069642bc8598f450caa067423540d5814e1bfa03fc06d00aa2714263801b11cd01b602a81b100da06f406a82230982132c10f826b09da0cfc19b917b145e01fc514426b959e01fc560422381aa06c40de8055098e0ddc565421f844603540d881bd00aa01b410f822301aa06c40de84c71569087e26084cb156e01fc55840d583620dec11183230362))) (q (q (ReplayFast.packedGroup 6 0x190c32388ed08b2161c60748ed82aa2edc41681232122113a475c00501ca11b447586430acd23ae2d3844e91d31bc432b80ea91cb11fc318808d09dd238618e832709dd237e46c85f50636111246cc317064211fa00dc01b0df1235e00285f8831f0d0c36681f9031d235610188d38c4631823fdc7fb0cd120be199825d06aa2d6431a8ce31c320b0c2bd88ad20511fae28186308e3f1c7c1d947919792179c5e546818d0200fa117c069045d0de62d583788d03048c0a846559952179465742bd8cce00e2110c88100ea1fac06841038c0a366c2ff403984421a4c32a80390c26040c20a84bf105e10ca081ccdf02060bac01c863b0d02195430982bd11a51a0659091a517ed0af666f803902060bac31d8e95057a46945fb8e8f175d1956312803884e316a430241038f220d3c1658e1d0f0a00e43098cdf0c4a18ec59088d502062c842198569066d040e32a875319f23c8413884a1087a10546cd81030d02113c3c0845891ab1114302882f0b751e461658e1d069e1e1401c861319be189445588d305ba111430285bb0b521e42469c51d0e5a14fc417c82f1a2923463c080a7001e328a180cca50bc6329a01cc2eb06a61e1401c873106120c2c1618ea7025602bc1808667118a22e6332846a860300e4398830b1d4e02bc1a98309058604ac46286671c3a0c04359c665066d0c0601c8731062a0d4c18482c306163a9c45c812b015e16a468a87410e9233c43598197060230943ed48c59e723c5a45cc66700721cc41858ea7015e0d4c1848e1d19be181468a874119e2339474686650b751e463c88f8c90ef17f4563872c80730d4c3c28cdf0e620c2419682c10586091c67f88b911e6199c43b80391156231446886050b5230445fa8f852349234616e8bf7177206ac07784a0918b17f42b4872c90ef21dc71386cb019122e633388b8918316a44e948b98e620cb445ac5b90ece30420f8cc8518ae07c465248af86a63b82456c2431c3122ae25f84d7082a430c263489f8982098416c8376800315b4000489b91362fbc0ae8b789137057c0b28b3c878332cc65c83c116f5226616a82db0df11fde2fa86b70fee1bc244bd0f90a3a1fdc37f489581e217e2449c6310bfe0b3437a488f8bea11fc87c86b69113222465983db196922261ea83cf197522162d488850722111416d833b03f62f046d4488589f60c74327842b0e9a03bc33c86c904c1220e2fe82d909ad220603a846101a5202e2e68f491bba33b4405875290f32fc40ae8b7a90d721ac1ee83db07862e3243ac47f0c621adc2d380f1085520b618e882c90e30ddc42e870c90d72e441ef83cb19890d6e19e831d06b61b5c67c8fe120420e9206bc4a30c9a035c1bb42ef88be0bba430cbdd02be3082428c4db1c952136785853c909723246e8891e908b0cf481d48418c7a198241fc5a711d520ee56e8e42906f4084548482d908a30b2415c33d068e0dda06bc0d70c6120a62e585cf151d177e05c8ec11c85137626e85de86cf2c0c5438aff06ce2b523d3c9e91bb11e7627f90bf1e3509ae25184c10f3a09ac20a44058412024c04384050f4d208e034806f018e03144ec86ca90433424431803e824b11b42398124903b2da41e583d707be31fc63e8df31905206e29c8d1e902317d432f90c309dd0da61958368901f172c23548078c82459a401cb6b07ae0f2c64647ffa2460f2c1ef8c948f3f17743cf8c128ff3313c5d047f393023b7450d47f186b2117c3d08ddb01691fbe6cf85108fd7030423c44a189421fac333896c8fd71fac82389788fdb429441347eb8cc612823f4d06d054a077a3f1c4f308791f7643c85f88fb7199421947d98eee216a3e7c7770cb11f2e2918f928f8f1f1c0b2816316651f1e59d816117651f066b688948e3716a438d43458866104c1a284b88f6f1fdc20d4031806600c48ca47b581720982189c0b505ed06be1988313168206bc04f87988dfb113c80186fc8f5f0ddc0e086f08f5b169c1d2421f87b2087a13dc2cf04f51e661848c04845f05b41174797863a3c023c9c5a909dd1e2e03481dc8f0f36741bb473988fe0ddc714900c8dcf19ac7e886f08c370fc401b839a80030a842f98ce70c36000439c86a90dcd1df62858dbd0a2d001600290fc8ef3001441b4777800a43d2358c0050d6100fe002803e896b001425a4775800a40423b6c00521891dae00291208ecf0014802475f800a44aa3aec00520c91d3e0028aec8e670014403472d800a241a390c00514451c560028918899b001426644d3800a134a387c00516551c360028a808dff00144d146f9800a2aba37ac00515c91bce0028ade8de3001456d46ed800a2bc236ec005162d1b4e0028b228d8b00144a646bd800a2ba235bc005160d1a860028aa28d1f00145974687800a2982341c005163519fe00289c68cef0014593466b800a2c2a32fc0051279193600288808c630014580462d800a2be2305c005107d18160028a308bff001456245fd800a249a2fcc005159117de0028acc8beb001455c45bb800a2b422d2c0050f0d168e00289508aa70014498453f800a255228ec00511c9146e00289408a23001451d450f800a295a277c005148d13b60028a5c89c300143f544d7800a23d2265c005141d131e00289ea898300144f044bf800a275225cc00513e5128e00289fc894300144bb447f800a) (ReplayFast.packedGroup 6 0xe6024813f05fe00e414b860f0cca0c0a08dc6650cce012409f815b1a2a1d0408d825106060bd48588c0682b7009c136411b8cce009c1368049027e19941818d150e8233947a48039052d01260248d410379012608b811b00922bd208dc1170c5a06f422f85071bb22bdc25e811b1269012608b862d037a117c2838ee71bb2012457b8fab02b624d20dec1bd05fa0a0c0de82fd022e18b410d85a71a4e13e210dc1bd05fa0bec10d828390860a5a10dc1170c5a0cbc75f825106460d3c33290fb212e0c0a0dec667022e2bcc08b8edd147e366c3a08ce51e2e3d7209ac46d0d09045e4168117026a20da0cac33d1c0a06f208bc11708be13fc7739047026a408454b4135832a045c82380490a120cf409a8ed322f61dbc09584f3162a2c646be821b0a3d04d6823819514a2045c76e813f067a411c02482e50fce2b041418d210dae250c413813485cb045c76e813f208e0cc468888bb04a20b4c50241958cc6045a0a3c33d032a3f6208bc359022e0cf48108147052e0944172813f1c0a09b4688836c85cb051c1289021052e0cf408b867104da45ec27987610db9051e14d833d022e408414b8147027e19c41368ed322f620e4095877909e60c0c77f86dc828f051c16983aa828f0cf4702826d00f622ec19882fa826b27b412841178a360c7408b868305ca12da08bc33f0dba11b408b8303026a18d42868ce31dfe051c6ef433f826a045c1818ce3067a146c2798f8105f61f2442b81470af645ec738826c826b146c42e8250822f146c09a8117075504d628d813505cb0b7c1d541358a620a5c18e833f06be1b546788ce50c3d045e16f831d096e1a0c0aa831d0f52045c1284049826a04fc1bd80491d562b02024c04912862c74172879b15f50dee58e8049128612f458c4135860604d43338afa826b012458e8943065212dc16f8a0480930b9457d8049105a2c52024c303163a0b9457d811b027e04d40248a0485cb199c1814213842600fa16bc2d715590ae615c82df05ba17d215cc4a305b6131a002c0050a3a17f407d86c4800b001444a8444827f0ae44d3866708b104d61288135027d0ae615c904713750ae63318458837b0cf40de413f822e04fc19e82b9094245ec3b784f313661fc44da42b98f1e01e209fc9b70f1e293209ac251022e3b7409f82e51a2204d44db8a931b5620f209ac1352042260209ac21100f30cf418e8cf706c21b5436b8cf1033a1a340c98f9f026a01e208bc33d022e0ae41bd86c9109e103c3f9844b0cc6411c528444b9dba34444c7437b8daa1b5c6788d470d8233e48b78fe1136e2c4476e8835149a218c07285a9157a1d9450042b991ba3b7447f884f0daa198c6728f171285045e19e8e05022e1dcc47f812912223444490807b05b223c208bc117067a3484702831d057212dc5268abd1a22408454942b9867a348470282cb057229346d58abc85730c7419e880922dd094637982b904a22b4a15cc6670de509463318ae10de620e451b8edd0d2a26720a7cde906f60944069814f027a017c0688081004a30e401e8847056e028429c871105721164136808d05f90ae628488510c41094615b805f03be0dec15c814f1bd20adc02f81bf214616042bf886b02560b2c0a480e1095a1424181851b0de61dac6cf869b0d8e0aac12c82fb05e20944316437b8572053c6f482b700be05b467e90871b0e0dec31084d90a12378c6b28e4f1a32112c17886688897148c17b81bb0e7a112c6b18643091d112e291852f2132184446887cb1156327443b86550f22120446b437b856e017c0b680e102910ae60a7850d056e235415c414f9aa212d46f4837b07f6053c15b805f02560b2c0a68f9505ea18f48438c1709ea20c422585cb15c113d608e8b1c88971854560844b15f512d66f4837b07f6053c09582cb0cc61994316831d00310dee15b816d0299053e6f482b70772053c435437187fe3c2479442a7854e1c5413483710d420d643b087fb01690dc619e8359064609a4790874d0cf2227c1af436d93da02d2153c33d06460b6c3cd837b1f023de435086d519e233940c9812b1dfe1f3c1b2422986ee3dec1c841c389f60e4427984f70d423eac1d241a5864607ec0d586ae804f009c69183511e8203363bb85dd1825009e01380cd05ea34941a8832d0e620db473a81a503861b420d2c4c1086602e415388c4804f0bd46928351061e0cb411380a7045231e439887770bba0224066836d034a05543b881db0f66202c36883b906e219040688b3109ea0fb43da826f22e62d7c01384b4819b0bd46928351061e0cb4398836d034a01a4037807503b2033404480a7018e1e7c114880b8e0a1c243b8479f8f7643840dd901b193a11443cf4771882a207c20946f79db203da11dc0b90475183e27d8131101509963038dc908da183c3f2422188c208820d7c663035b1bdc1ab90310cba081c0d68331080a06bc4578d59040a02242e989cf0ee21bac801883f082618c413286f48ee31bdc1ab90310cba06b41988d59040a02242e989cf089e13dc2d387710dde1d247f086eb08fd0d8e1b1844511b21b546788d9d1b3e0e4468886fe91b33f1c23f436386c621ce23f82df180d0d8e23f82df11da039400288d90cfe23ac2368363105a1b5c2278cf910e6159a46cc8d908fe0b7c25b48ed91b211fc16f88ed096e19fa476c47f04d2)) (q (ReplayFast.packedGroup 6 0x4467180f90d6e3c843a08cf10f0d03e61bb80f9017222dc31840118cca197c02386650fee1bc42fa80b9059222dc23f80110c6104562fa8377017222dc318844b014e1adc79087470d86336407e847f11d227b43b6825904f1035e023866501ae195c3b6882b022a0c740a381c30e4216a47804147808e045418e866501ae195c415876d0a1a188c1ae86d719f2051c0b8810308961f720b8c6650cae011c3b687a2828f067c09c82e4822b199406b86571056011c37884a306ee13bc2fa82590349035e023866501ae338c2df88e1028e0454165817106ee13bc2fa819b068e39042d481fb10b211fc796863100223c8435b4171808e04440b885fd0f461cb20b8c33d0cca23841ae86d719f2011c0b8860502061f74008888482e31994470835d0dae33e47f080470f4634840cf84a10022143a0a3c4c709ae128c26084bf05b61e8a08ac665008e045432f819b0572314a08ac66501ae238467185bf06aa011c311833d0222312430285fd1f8e07ec12b86d482230a9c13040d7808e199417b876d01ae314c0d4801b03360bec80c81c11dd2076c7f69057190e1f2c2f0837481af131c26b84a30fda12e2039c6bb1c85011e02382e705e6198c03980d70d120cf418e82cb06be1b5c67c8115224a45ec2d08147035e3f9408841478daa33c43f7872c822b0c7427980190d8a04b435e41059fc21d9c39286d281af1994331804705e601cc17380d70a3a105437f8363025a3b4c25040d780e6011c18e833d05960d7c36a819d032901ce33180470cca01cc0be847e80e7011c17986630cca197c17386f1025a0d0c25182cb0d121adc0398e3501ca059c6cf84c900ca1a7401486b901ae0d5c1bb87af0b9e08ea06bc45d008e181c28686230cc209fc323859d07fa428c5df40738cca198c31880730cc619941ab80d680e7198c332804705ce0bcc28686230cc216fc08281a31d3201ca082c333030a028c039c8e100e5011e08280470c5504163328663020a1434571875d180d04163328663020a1ef402386ad0c461bc40b8847f06ee419c14f812b01ae390c728869923761ada082c6630cca011c35687bd105605c408286ff0722419c80c826a820b0c7470283610daa1b5c678819d028d011e33186650c4603940238483020a04346af807520a220ac08a903b02b740841c84115821a0ddc23f80b90a6620ec2778699066214e467c8ed516c9041633180470cca120c07281050e72198c0238665090614345718114820b198c02386650906188c817882f020a045432f86f1025a0ddc41586070172390c34e86b90cea22fc57784ef0c62167c295858b20ce160a082c663008e1994311882f090620ac082833305f6045432f86f1025a02e4721869d0d7219d445f8aef09de18c4051845d0c5e15e42b890a3053a12ca08ad02105f5044601f876f06b60b5437a40478a1a011c1018dc90ba6362430387e50c4604446b486490052153c14688028223011c331850d040637242e98d890c0e1f94311866506ae215c088864900520a340d641119abe0444324865d0aa22052023c6630a1a1994311804702b6099485b81151ad237c442b82fb173e04865d883a102410bee4388714822b188c2868265008e056c17d815b008e188c2868265216e045442b83551c8a338c2bd814510ce37b40508c5e85f7188c17d426584ca360217dc9590965056e4318115808e198c23180e50cca188c0ad8d811b2a045441780290eba22220adc663008e00fc231802908a2039428686650c4609946ca8115105e04140ad8e091cca0a2e17f887882b712cc14e875d02b509966f2846d198d06b63ae881c822b00fc43a833d20761bf2023c50d0c46011c0d68307051619846fe8648808f044408a810d0f7a198c01486650c46125c1328bfd0c8209ac1468ef3008d0a3624a84c4808f45cc1e7804684cb043413241ad821a1ef433186650c4606b4132c649051a419c384826a835b00a428686230c8237f4330830d22ce153417d858d0ae612cc0b4880282fb0b9c17986650cc6197c378817d20ce11641bb417d8cca05f40d688e504ca21f435b44798b4e27da22cc6f1094607046004455899200a2225c46d17aa379409e84e48843172c219437188ce0dc21dbc61d0f0d0c0664e83b7060110766de8dd8876f32742f285e71955018e2c080630a120eda07dc9f912ba03ec4f3440f82f6054401f415782ae057c3e340dd81ba03841ec4213a16e084a1ecc173042502162108407010a03221e9c00f002e01da1e3c5390cba033a024c049181d0f0629c8d448757059459c42ff82ca0bfa1d0c01d002e02fa1bfc47901a50dee42383fd00510db622a8028867f303c181c5e718190bfe0af8b3e85fb00d402b87230a120bf419880771e36357c202802485fb0ecc29190dc85f735ec2ae841d1af90b96250873304010a5e320867d05290a0e0a6877517d109b61d0802884a303bc0788a2c8437186c1ce80a501a506f6021822a82b70f041e98b77078e32c209fc2b91106197a08dc553059a17f208bc527205902de1fd886b005102ce1ec802880730dfc014c117007218b40148f5c809330342f28c128053012409f84fb065200e408b88691e2e33bc2e58753016e02cc6ee885b0b5200a201cc6670072094408d851b009204fc33283030e4e367c5a182fd10fa1a643418dcf0db9) (ReplayFast.packedGroup 6 0x1d40b6816f0072021c428818905fd021e03a816d006e03141f781bb027200e40b780690312031c43d83991af608ac10b82ad0a461564271846f0d9607bc04381dd22b6369c05a89d082db0d040dd813902da05bc1da864509220bcc31f849f016a30bc5824341837601d43918186863f369c4e64187862e061a17cc279034630a2117c041187506ee176816d007235c4703805705e601d41178df10766382406381890a4631e403780c505f206ec1278b9f1b4e085c4e64317843e09e461342ff806e0e5c156c4fd220503ee07d89e713de1ec44fc4287866208b2117c50910a220343d341ef8cba22820c4c0391e36142428584df00d201bc03a84ff027205b40b782ed05e6190c189848f031221340ca418981420304071830d062241bc2ee88291825061e64781c3192904e601c816f0a020624184870b018e0244428822e824b0c3c18386f680730bb417a803880f7124423685670ea100e603d889100720bcc05a8103802219a207acc670386319201cc07b0de222440348075007205b416582f30bea03d47f680eb06ee1ebc008834106de17441568613096637c463740f585e601ec448816d02de0b2c03f80f5014e23cc28186cb0f4a3b94863879881eb081c034806f00ea05b40b780f502060f1c7728309061a3144844849101820a1c3cc4103840e05b40b7882318ea13a203dc2f31c7201ec058c19b17e901ee179816f05960cf418e807b0df218141ae86d719f2040c41a80b5088a004409285ba80f705bc01c82f3067a38e41658569093201ec36b84a119f220d47f0850e80730bd425182f30d62131c0b682cb0072105405a801108663bbc20d846d1ef607bc36b861313d204e201cc2f309720bd42518339098e0c5c358816f112220d425f84130b5a00e426d8189030e0c1c1858089018241bc73b84c08073224425f816f106a104c2d684f700ea0bcc26380b1083600e432887490dde0db477842fb87720e0a172c3b907010b361dc84cc854f0ee4269429d87720e9a014c3d700510a362c3802884f30f54014426588a200a212bc3d10051094e1ee80288477130c0144231879a00a2114c3cb0051087e1e48028842b0f14014420d878600a2101c3bf0051070e1de802883670eec01441ad874600a20d2c3df0051068e1ed802883030c840c0419d866227ea000c1e30001065622f879c831739bc3fc4183866618da05ac359016905f62a7861a828f027c2a34141867219ba09cc4fb1165049627d82148237002c1b9411985be0b6c16a89e4822b232442588ee8227140438580331a0d023e4328c1d1e2d005e00b8754808f00a44018d8d0ffd0046331801080830f3c0144011808e143433286230022372402081130bea11fc047865f111e03bc3ea8de508da10ac6a485a70fd5023e0e9808e82270cf40238041020a188c33288df0a1a0d8419e86d50dae067467c8f210daa33c419e81950326380c21e41058c160804222408f8cca011c02088df00220d5c047809d067a04641af86d519e203e437c8d9f0bf903e619e835f0daa067407c85531a421bfa07cc2590daa063c0ca851c813b17d4378865f059211fa047c0410022011c332809d100a023c3b6807e811f03e40208011013a20140b8808f087a229c37f408f81f2004404e8805011e43e416686bc81f31994023804111be1be43058445032a1db4866409d82aa1994023804111be00446e485bf0a1a188c801809d08ee08c41cf8105067a03e42ff831f088903e619e900301f21bd42278893030601ea082c5f50c6211341ff90fb1ad6110a07ccfe10e821134700408f867a023a04ec041008e19943b6807f067a0414108809d105a17fa04ec07b0fc210f203fc5f50de21adc7cc847e808300446e485bf0ba60d5c0238665008203e403f867111c2044c3b38115013a01bc08580d3030e11242738728820b238419e866d02090456023801106ae01043328dc90ba603e403f81130a1a188c08a811b0176166c32e87f513d2421208dc24b062208340d9806920a2094a08ac50d0406234c3f44113814a164441a8f9d01fe0c2c32e811280ff045403f8cd9139d01fe08c831d00fe046c3d486f882370cf442e851110a61af203fc1190bfa1cb4362807f0aa5046644c811a822b1fdc32f40f99b92174c2868623027237945ea8d011c91010631180470022074c6e485d30a1a080c1ab811901f2190c238852b008220d445a404180822f5446540419d1e190c32380411ae231a46bb8473024a1e041c685b90abd01060a282b70082009432e8e0c808300cc020855f0b721e046f8821e81f3004408c8dc90a1a0d5c0238623186e22b407c81450e22045432e824705820c247ce9015030a1d9c2dc803306ea085c25f41158e22032406783e91bf612b404384db166a126c0c340f986ae0b0c18482630e2227a40c540d785b63e2a008c0d70a1a188c0a0866100220cd40518e990c5e136c6664011808e035c07c865700220cf4108811504c21d7c03d83908283011c06b80f90282195c0088665028d05c627984fb0879051e187831d067a1db43fe835d0dae33e41ad80a701ee16848928f8d0fc5050602380f90cae00443328139028e03e40a081150749051e7f0874d0cf21f7c3af822881f30044023866501f20456810801081f31c5408888708023035c023850d0cca188c1bb85f5022a)))) (q (q (ReplayFast.packedGroup 6 0x2343a486310e5623cc17f86090d96117408d40f381d21894015801101d6000c27d8e2b111e03cc31888cd089a169c1ff840d0e8210ac1be86fb01ca1194248848d0faa13645ba40f385da450447981d681df000c03cc31b1f861e3c36b80791b561a1a074c003063600ac00880b50f9204ac82a402b8056194c100801101d2237c00182b901e500ae01586530402004407480030bea19ac44780ef10222194815842b040e1a2c2fd85a10b4e33c43188f6d015e22bc8c080a701921f4474e40f39ef61b5c34684b710ca17da074c02b002206bc00182e70772215c3e481bb03a21dec0a58dc506e6038414b91a5180e2edc5fa82df01e20a2471d88e509261ada015c02b0ca6080400182cb002203a407982df04d503ce1bb866b068e3e9434c8cf91b56345427740e98056194c100800301d2000c16d860b02520982074c65f0bea0edc432402b8056000c00884fb01d21d0c03c88450b4603bc2fb40e98cbe0ddc2fa87cd0cd500ae00180110056197c1bb866b22961a6467c8d15051e13ba015c329067a1d0c1af86d7051e1cb425b86868007000c23f802b094203cc07481af02b503ce001847f067a1114079801108d63c5c3ad867909321052015c0030cd2000c23f80110cfe00ac485851c8057000c23f8141088a00ac37f817107221054008867f063208442d48e2b02de13cc233864f1eb21d241ff872b089e1e0417f41718282111401586ff0f9204ac039414181e6004407440f384d2000c23f867f016a1e6c28e40e9800619a2015c00308fe00ac1698414805716a4001847f06720c6422988a50f2e1b5436b900302e213cc35a8d4719f2192c01580e907221e8c0fd87ab0d9a08e42a4825b0b8a172430140e9800611fc19c88a50db21cac36a8ce501e6000c23f8339114a1b546728cf10422050432c846b1b9203a20a0c00308fe0ce445286d519e2203c6e48fd10cfd03a66cf851d000611fc3d080b48057000c23f85a90672229436c872b0daa33943cb81712006114c0df80e9072200ac0fc80f302ee203c0df814082ef1964235814186ae0932079c5bf0bda19642f5844908d616142ea801104ca0e14709402b88a6000c23f85a90672229436c872b0aca0c6436b8cf90c96351c36a879709e6135410e81410d9a0864015825b0a9203cc2e1860281e7159438385eb0e2e079c21a40e98b520ce445286d90e56159418c86d719f2192c6a3879709aa1b5421187a303f61eac0e0802b0d9a152412d81990d461c5c2e28592800707541c883cd0dfe000c2228f410a3a04b4332846b101e3772001c1d5072206040c484a10006147417a866508d6172c2d4811d10b604ac801817111e605da001c3cd0dfe09640ea839106860d3c0c081890942114c168812d055e367c0c786990d361afc18286c703fe07f4155856d082a0b4412c81ab04ee071c13a800301e603a433941d583aa11140c084a1079a1bfc332911f08d5075619582f106d60d442358181094206241e682410dfd0606013851d065a0f340c081d50dd60bc41c886331e9e11aa0eac3cd004e147422283cf0722105437f81811b3e3bb40ea43cf91720f3437f8343004e14740c0834f088a0b4412c8d9f0d361b1c15581bf19d50f361e682bd07210f361e68693094207ec2d483471be90f3666f8444879709e40e18cc8811f06040aa8775025a023c07280ef01e21be435e83cb0dda1c9c72886f4879705540088774811f04b40c081550eea0f2c37c808f00221bb21e5c42b0b5214442d085a70dea029c806868b19e239541e4cd9d0e1906a66a080a3119d060609686fe800b001428e86c521f217f2002c005030206a437c887d088906a60028897030310f435e85f902e210ac12c82d1030216842d385a903521b4c8c084ec84cf14d41339044840730c4614820318750f1633383c90aa60f14396803f1a82147479983ba87930eec1e2872d07921d4c67c803f1a82345428e43c99e920af438a43c5865a168c1de83c51d7e154a1e2c03f1a82147419480a70a7e0cb4752875319f23e342d080d5045a03dc38a81f90ba23ae41e1c3690bf90efe27d8130877b194c1ddc3a70cc608061d3820107731cb401f86650cbe1e3c28e88630e5a00fc19e85fd09ae15a416c912d0fc21b12100c3a7007e169466c86650a3a080432f43a7874e24fc29f83b912123b74473878d04010ee61d3893f067a0ee43c788e687730e9c49f88f7007e14fc05288210e7624a407285a909321b5c6a386c10ec90e9e333853e874b20e446d43a3860e37e20dec1bd085d0b5e08a82d713de0b444f342d79ba20b5a1d0c27916910e7e5a581c316910b964038d228107020c172438d84da111a1c1cd35188208aa172c41f080d0b3616686e105c90e0601b83990a460eca153c47d1bd61b84153422f845e30aa04bc723187e0342039c073012d0c9601f80a708be0c921bacb4702ba2f4a1b9c14d0ef637142ad436d9c7634ac1128d4a86c73fb415281d886c3144416984be86b73d242194341887e10dc69442ff84ca0a342f841ef8e9a19e43a08cf104661b243c341a189de144434381a1094106ee25f84a30f1e10520c4c329064e12820b7c2e703761e840b7833d031106ee276878f0879062618e83610dae1a3430682e7201a039414a8e3b092105be28e8873082905b618790e301ed04e617a80878c8e) (q (ReplayFast.packedGroup 6 0x9c196819f01963874692864102da08bc00280a71a7e024207cc09d06d20bc440340f58cca0276000819f01960194334809d00ea00e40088e0901f209ac0758bf520ba03d207cc20706ae092c0608382813b19a4001875d065240d436b81a706ae06bc04e80f90209069e415835f1fe21ebc251419f866a028c66c88ce812300fc3bb886080f71a9c14e402f89961a1c2b485f680370a7c24f874e8003032c7408001012200bc31d8bf50c8e19043328c8b1912067c1728257034e006c30a829f02d22f1c13984810bee01ec2fc41a7869a3384717419f81963a045fa800300ca067c15e8e19058a22c409588ab04ea09540d4419f819600145f1829f011e154a002c053029a359414a807b0009040e219842108f500be048800101963a045fa81030a9616e43e58f850b6a10242c685991ea6032c1f883eb0006190431d8665005e078c0d3402f98ce31946388c73093a00bc23e82cc8207032c7408bf505960004081837903c61904638826f04e20cac8b3836a8207032c7408bf50122000c0008c6d0c8218ec33281e3195a311c25f84330a9217cc2b682a1065213ec42d81310b82072a048c00101963a046a0832f0ece16e475f809105961e14320863b22ce311c5fa8c6d0542006a048c0011a8216e43b386471909000606581030cd200440cf806f0002021e3ba814d0c8e2f8a000c0cb0206067c037863b0cd200441da8e81010e01d4320821b1a6e00043a8406f8eba1db403780691e86024419d419f8196040c3348011076a3a045fa81bb113a0b2c3ae876d00ea1e8407ac17d01e9040e0818159805619a2081c63b02060a440658e8100020b9c19981591c590006065819f1d022fd4000819a833f141c052854b0f9616d42c6859707e60fc4216400181963a045fa833d063a0ed4000827106f206ac0cf82d90d0e3eac25b8876800331b46238c970c8e19046428cad093a0002148c29b01963a045fa87670b7219a43a88c6d10ae32443238641005e321465682b90d4904a60018669002207a439084ef0e6604a2130c14d0eea191c1d58be283d334543a08cf10f1e1b9a0c7c32905a209640c78864835316ec3198260834f1384260860f0865032e32383730b4207a42c281a7044a034c06484490352032c70e8d2509820d441ad85e9086506a605785a1094606a414880031f1a1d046788fd88523128c19e8cd90ede104a0d4cf350b72218c0dd41a786e6152c0f481a9052216e43e581bb034e1632148c4a3067a16841488003206a412c34c80891f420322148c88d0416102a0d4c1e901960cb40138d250d2606a426b830d0c82000c14882c881970dcc2d081e9097e1f6c19380cb09821a4415e80031e6612e21b9c1e906e630441bcc5a70b52104c8c084be86e707a41b98379014e38fc07b8cd90cd200ac008838d11be128c3b6826b098e02d407c438d835e09aa1bcc3731d12218c0f481bb06560dac186864110650dce1b985512012103a1b9c1e90826169c1b9882d09450dce71f80890146412c00141e9904a300460381e916890b2625c82c9098d050e4f6814310250dc625b8676820f14146ac810708310d2e2b9829886770bcc5cb90aa8673028c44880d285b70b6c26340b1836a02c2190c4f70f850c1664081a3190503d610d81e301e90bf677982af806e0aba17cc0c1044d0ac60d28c94846b02bc19082591dea185475282b10ea606fc11a8cf90496345439042db9e42106a16bcb3702be0dd20b2c06502ca0dd216ace6d04561554254425384a608340208b8285a7083460c40218e8a008424842af807a034a0c7c18f0d150aae09685de81af0cec06b429785be12fa147c12b211a0aac05791308513031c0c24285897a1ada13bd0bb0b9617ba13ac4d70bfa06ac3964269898e104c20d84bf099613c4300837084b71e242b4411982320b5a118cc7f16d208c4641419f85b206ac0cf4257866e10cc0d585ba848308a410f81c3168a303c3a88c0884730ecc29182fd1cfd05de1e58177043e32fa117c3071d5908761cf80290452309a10dcc7d038631fa10cc219170a08a465e42198052070c5c542038cce198c1018b0d04322bfc2808e99148a16ac2e58949161908661018d41014a117c06780af0a023a6452285a910c62adc7ce83150cc62c341a585b10cf62c140fd82648407140474c82030892117c10c821b1a72295210dc6db0433198c2808e9914c6080c22f8b290b5613e2101c5011d32080c10c81fb0b72222c6084219812e0856606820d1815080e10a8835014a034c01985011d32065429e82031b86012210ac6630a023a6410a86db0b72298c2d48b62842b2ca418e85cb1152222c42d4211825a2b62101c54f0435080616f82d513e107fe27b84fb135107f6132838c83f7029414241d781661c740eac1d5043e06945c741d5972608a466441c78c8e0dea0d9c5a70b5228e20ccc199171209e45c9419980520694661418183022e3c0e18b88830300a41148cbe822f38e474081171cfd05de1e58cc282e314941c7840682df0de4250415b87422d3a0a0ce6f10f6034a08dc51501e70be411740e9840603a461581b3186503a612b8215184d00ae015800301d203cc3e4812b02360ddc0a08ea30c61050608d87c910ae017c71580a101fa0ddc36f84a31b0a0a342e78ca68237189471580111a22128c27785a91a2a) (ReplayFast.packedGroup 6 0xd6400b80110056001419e90831da61b5c0978cf91e7e45ec33b84f3014a1c3c7f3912d005d005e0028155002e00643ba8ed2803300440094017800a2174288401386b219a2002c005002e13ac1dd4005800a004c7d58e370b22029466c883501fa03fc01180270192197469d901b073600040da8e3116ae0de400c4027906a03fc66c80a50a0e1b2c01388f31a7637ba011c005002620d407f8f9d062a0c1c18480a501fa33642c88e371f56005c000802300d200e43658495004e23cc15f806f0609008e05881b5067a000406480230cba0b2c176835d1e961b5c5ab8cf905b5009e41a80ff0b2201a406280aa804706d400080c90cba19a4008817f005e08c4136889f0b9e3262009c0270072004c2dc8767002e00046528b730c86008c656828d03e60a9c5fa8e3b1921009e0008027002616e41808767000a005c3348c85002200d43b6876116ea136410781f104d100d61998eab021a3d0c65b82891cde0062009c027000a005c7d6833501463a6444888a3030a032426c803502f2004c10487fc806b04944208668804f001400088b50ce20cd405191510c5e0ce4448846305aa15e41fc40238596128c7f18412803300040cc4017800a350401f832f05ea1cc433280270b721d9c2ee877718850016002801702b2000c15e81d30cca009c73580190b760d9419b8e410865006627d8e2f062a39ac0138665057a006439085a90fb1006600081310b9a3d248a386870ea61d5c2878cf90cea088c25d80b903f9005e0028003077613ec0ac834d057a0bac38a81311a4a1cb2002c005002e0eec1e284ea802f000c00b802300321994013834f1e821cc41858043006a000425c85110df23a540db8568806b00d43c4803b04ae2fd201dcea50ea61d6467c869f1a2a011430282351fa900d601a803a8087000401784cb036e3a5201ad135006900ee12b84330b7609ec347403580aa181200cc017000613ec00c801b0f4200d435b86f10cd613bc2338343026e34543a08cf10df60d040cb4019802e19a41ab8003016a1db400c4023802e000c16582f505e619a405a8357003317d437884a30cd601fc12c801904b6068200cc343040e01b43a088cd1f1a341431885a10bf6029c8c08043199d005e00b82f505e603aa00bc003002e009c075826b0046006403c87ae8047000470381db1fda3d2c0ec8ee91ea2148c005802307f60fe46c0845d0739008e00081f5051a2eac2208ca6802f005c094401980021b4463580750519005e00b80010cca0d8c38481170da1005e00181bb0cca008a002c00300020044334800505ea009c00b801920ce008c38486d100ea38841468ca4804712fc26083bf086500660018017002219a401382f500023d0459081031d2a07c43e587e8802f004433482f5004e1d9c35580010b5214443b58017069e3d0439882710616096425f8b21059e1c240df8e070fd215fc14784b2802f004433480270a221c848338027000212fc0e0828d18d500160088669000600fc1dd8553065213ec3b58f330e5a0cb40538005002e216c7a285a10ea608b407b81f90e060f0a00bc5bf0b9a129438a400589f60ca41dd8457007e029c008866901aa03dc6a78d251f2235c2000c005000215d400c803b069a0af417581dd20521e1401180170aea40a48c1862700b60f12011c63b004500ee00c80011d423fdc1a7803b0f8a019c1b4808680cf152c03385b4810f00042ba81df001600ec726805f0fae001400b88ab10ee016e3238156807700042ba81df00163fdc7508019065a1bac6df8ca30076029c7c340198002001402d813f0c7619a40088d510ca60eec3208647037e16146458c8918fe17cc2b5849d0c2e19ac26585f70e6e0c7419e835d1f021c0436c8019099e07da02dc0010aea016c75090290f9219a202dc0050002006c320866900220ee402d87d704c1016e323825d02b20ccc419401b835e19a2002c00505da00040a1801b015e016c04882bd0176021c03a87bf02f20404009810b025602d401588c506dd021e00282ed0286000400d80911aa202ec2ba80870b1a04ec2a786cb0439024600091750037000400282ed003615d43c58575205205e200dc00505da006c40980878002001417681431aa207441a985750b1a386c31d85291c4e206c24f802e80370014176801b057a01d406481c502b1006e00080050286354409d81d1057a15d42c68e1b0a9e206c5fa8087213e006c3978b6108c6033a043c169043900160008575000a0bd43f440458a2204dc3434005800a19a400087d70aea3fdc70381df00be01140088086808b055406880c9014a0fb43b385b91922325c5b98be9008a18ec6234087806a13bc378866b0b5204dc5f484270b7100d600180350f1e0d8201ac33d0006217c0d0401b816a066a002c6470cd2000400282070ce20d5c0d78ff7211a00443b680b50de219ac09b8be2800b00043eb8575054a0782000c0cb000a1eec04382f106d20c3400083310c820a4c31d8cdf004e382401a806b1aca12cc00d4035810e032c00287bb05e218ec66f8001004e382401a80771b160b1c1d6801a810f032c00287bb013a0244334875d0022021a04ec0cb000a38243dd800100ea00e444880910cd206bc008826b01de19ac3d7826d18cd024642b8668800b00040cf800502b2000434980058c8e03e407a8001013a))) (q (q (ReplayFast.packedGroup 6 0x41c034807500b6023c1d88214820f01bc02d403b84f200ea082cbab04f22ea2000c77f0001040e101800082030db400040ff855a0002031c063000103f60e4800081f3044c00040f79a96000207acd2b000103c645e800081df088400040ed8f4e0002075c7830001039e0ca800081cb107400040d790a2000206ac77d0001033e26e8000819b220400040cb9e36000205ec2ef000102ee436800081733b9c00040b389a20002058c855000102be1518000815b342400040ab9bb20002051cedd000102766ed8000813716f400040918a8a0002047c5090001022e27e80008113142c000408788c20002042c45f000101fe22d800080fb198c00040798a2e0002039c515000101be289800080db1404000406789fe000202dc00100b63c6c6058075048101060208c31038630a2020c20d0082309a02dce0900023c6c03a806900b616f428b81410235016e00080c5018e0fa46b483b31afe31e411c8b9f042e08ac18f40558002144c1d882d31835014e0ba813902e501160228c31034630ca022c20d043e30ea021c597010900ee000845f07d20e0464885e1192500e61de80010cce000401d83a7007e117c01c804519de010c1d24045800200ec01f845f074e12846778043814a3da201dc02306520e9c01d85a919ba000419288fc8077172c23d4039864a000201ac31b1a3500c6605849d182d00be3898000805b07c40a78c6c8057000427f85711c4633442ed4027800213fc2b887c08047199c00040179776000200ac37502320452009c3f9016500160b282d68007231c000c013002a008c1968027069e0af400080a31a82005c8ca40018006008c01382bd069e000400a8013000a08fc2dd818f0dd9009e00080cc80470004334401784ce273a000c013002e199401580a3066a004400a800502aa008c1918027068e00b433585372296141434c818d19f2039479f863105720014097800102ce08ec032823c805b008c19180d70009009e0118013002e199401580a3066a00441aa8015000a00b43cd8f810222009c387402d8026005c332802b01460cd40088355000a05541bb8537004f041c66c8204804700443328015000a17d42fb831d057212da00dc5790033008c6bb4017802200140aa814d0eea2f4200ac00502aa006400b8027002a1d7400d80110eea2f8a00ac027002a1f2402f8856804f006433440158026009c05180150305006e00c800502aa19a4008814c802f004c0138a7b0596006400d8017000a05543348011105614dc18e832106e1009e00c800502aa19a40ac808f0022212200cc2f10031008e02b81328033005c66f801b00260da401180f718f2076c18690430952009c00a800502aa00640c18e9909b613645e88775025a12bc386805d173d0066013866519be0062013c2f10046006c66f800502aa009c0648a07081d009e00a80530306009c00140238026028c00180890036005c1788dab20961a646ce87ac8037008c00d800502aa00444318159011e2122011c6690037005400b801b1f36004c053800502aa008c6f182e1019211741634027802e004c0028dab0d32367c1e440238d26004a00dcd410026006c188830f04160bc482186650c52006200dcd410026029c19882271162008c00cc0170bba1ddc0168004802b005c009800502aa005400e82090032006c4588d410292009c2ee8777005b023c5f540278036005400e8013066200341e0820900470d441408d248037006400982090662024c11685a1003a005400b800502aa19a45ac88710eba05240f780111f1a1dd400180ad17c5006600982090662024c622822d003a005400b800502aa12a400c866916b221c40a480110eea173c5f5401980260cc4178836b05e200540098331041222c400b8093045a31e40ee8c4509520064057800106a20d1436880c500910066009809b0809005e375801b0027005c00982bd0cca008c002808f000600643b586970325004e0118003002613bc3348159002207a2011c01700460af40028155003235042dc8283004635042dc8017069e1e1419782bd00020da46ad802d005e00d401880271bee00140aa8c631c0e0aa46658c9f0e7900d60178019000a0554000803503ca232c79e82a8805f001401784b8806b00645a88004805f1edc263402d802e008c1a783691ab61e143218d410b7200640008dbb0a0a2dfc2368cfb017a0224245837d004e0344224846307c235c479e81e5097e0acc209402780ae014c6b840238026008c33486310946006427b801307fe11344708f3f0e921bbc20b8ef1005a1cac3a586cf0e82193417f8d970a82171c2e180110cd63d6c23486e305f5008e0098669002219ac01384a30026008c3354027802600140fd82848047005c000828d0ec609b464a401980261d9c00c8d410f25006600b8013000a16a427782bd011e04743594017802e004c002801906ee19a4008866b025e01ca00cc017004619941b280270032000a013c3270b52001468a84fb209610ac3a0808b01ce03c40d8402398aa005a00ccd411169005e3908733002613bc00288431b3a02e42e7850f0d321a746a0868d19f219d4001818910ca3e7c7c68d05201a312c30280890b4217ec07280e701da13b43dc90ad0a220e1413282ab088e01f40d68e5c8027004c1ac80050022005c34388e1052e12da00bc3190026) (ReplayFast.packedGroup 6 0x14066801501a2024c007837b016e30e402e80250052007417982ed0c7a00d4189813d01d900d60008069001e0dec00a82f3218e001406880b700ba0bb41748b570046000400a82ed05e601a40688005019a003c05b837b187200a400e82cb01f500a60028001001e01a404980d1016e017406b80150f2a007e32180f08037013c0268be0802b03bc0024013819e03d2004c07d00460024007803f0b6e16fc31d86470026005400d88c10e3605bc16f80348037007c6ee815f0035007e18e803d0c9e1d3433c8f7905be25944eb808d1415005600085bf01d6023c60b8103025e377438d8014802700042df801f188e004c075808f183e040c0af8015893a2f6c2558c34802706246d681ff10b5003e007864701dd002603e85dd00120054051800f0002034c0688647013e092432e80ef20621a02004c0150ae23e1c007807d000201c431d86410c8e00a42eb85dd0b1e082c06b800f07d601a4060806b007e008c00b80130f7608bc8448009005f301c16e82df156e12f455a40138466003c1f5806900d600fc0518023002639c46888e83093e305c0178c231806307c5e98543009500be100803a805315c4115802f0f7600a42ec4015801e022c020801507e2010a00ac00f00023e1c020804507ee0e2c011807d0c76190432380f101de0054084800105c6177200ac03f01e2022c05190c71a92047c11780db05860052022c08b001e0f8c021c6410915010600080d6803b000403680a50156007201ec4fb09ee270201dcb05135a21f456c403384fe048a017c22b1caa437a014c20b050d00866898078803b2d9c39f4013852a004c740825f0a7100660978211067a468400c401385260a541988e80800b00140098723001e0004022401b863a346a00cc8e3025a2682007c02f001e00143a8801300323a0c0338069006e398400080b90072006c00e824f004618ec32382c5047629fc55488171515007600280690072003c00983b502fa0004028809b0c8e01540af8bd9041a2f5a00dc00500d200e4000800f0ea2019c05c801300323a0c1da82330c76002e323800a8033003c002817d0ea2006426f86410acd0066007800501961d42009c005001e023c00980cb10f5004e000809c800b0004068800f00020abc0698013000a02dc3a282fd01ae191c320837f0ace00e4443889b041a0a2a009c08b00ce39ba007c001008200041a5800101e500360338d57170203640124005800201e404780968003004c0458005010e000400e817f0afa016c047846d1bca2e04163400b90c2127c3e94001800a021c064800b043a004c0028085010e00640bf852d13fe0002005c0870016148c2a780190041002e0098085010e36941cc800d0016003c43f8b6f0c820082007c087010a0e640058da50026000420783d9001e0bb4029400f810a021c6d280130732002c007800102960f62009c0130036007604380850482302a00dc0051c120f9c0644013810e006c6b48029002602140198395000a32945cd8c8f0032007463584110af20314391805b020a329c38f8039046e115454c401b810e02140198395030d004e043808500660e54009803b010e006c18b403b810e00ec2f08279192500ee043817700760662019c07d0a46001404280870026006401981870b0a154468f8647004600f40c0806907a600e407c82172102128484f8251179e070c5e6403d810a112400f82770e3500ce43d804680370014043801a8043008411482b080432db410f8b70803300140438018800b00cc01080c7010e08743238e6502f2001401c40338042031c043801c80530214043801280430fb404380851cde109429280830a46031c0104001811e11b40004021811600a45b8822900423252014c08b034a087c5b680219aee1464030808f094e379200ec15b034a00a461540138b4203a40398075004200cc05680130c8e00f43bd81d680273a44074806f0066010c0008021003a02b423a807300ea103c2428705002502b6074803300e601d40568c4f043900ce074807300ea0fbc3828186803b01bc00e80e11ece0002010c0e900e601d406e810707de00fc01081870c8e2eba010c0e901ba041c1f780c700e601d42dc80a318f2061c01980730c8e19046c5819d0042048a06ec0e900e601d40378e910086000406e80ff08ea0f6408584850a96004a085c3d91b4a087207fc0e900e601d405684b3189e18ec00940758b72028c63c83b3075e35dc02180ad00160184253821302f205cc179807481d331e414c80ff0e0a03a207fc2af0e39030e31d80168177094c10c40b58c7612ca056c08f011604d204ccd0b1935016e047805a8127033404080d080eb0d24093808f01ba12c2029cb8702a60e5c06e80fe807b01d403480131af600f420781791b2a36942448e931a06148c0ea805311822d546dc87e880a701a40bc840f01b208ac11781470cb6349405a87e90da211e201ec07500d2004c6bd80b70132062c037802300a6075c0ea8b95072600f42548c791b0e16cc0648c5d0b320c1c1268bb080a7062c6bd85a10456030c212803d012615640b880ad090e014a056c5a1045e08ac049816b0cb61fd462d80b500fa34c42d38d5906cd026603485b903aa23041468c0e80eb01a400980a3015a02ec7b08099021e1d846d9810302f607541658801036601f43b4871a80d3)) (q (ReplayFast.packedGroup 5 0x1940038009800203440698887000a002407e809d081e31340e340098002035c06880d300b2221c0028f6b0852313400f840e800f00040678005181a30440068c0f000e0fc407a85e30012304a003c00101a2034c5a28007002a05844438bb6801b30440008302801700046064007801e00e2001c005000e008403f801d071202dc2c58401001a002c32380028017019c04780b5210a189c02f88f30049000e00680070042001403f801d016e153c2c4800b1c76003c01c800302a202dc31d916d093e19040818123216e459c72282e8801b001c010800500fe007405b854f0b12002c71d85208017029c01440078002002c003806700f202bc024400b800a009c0008035000e003c01380010026019c03c80d71a2618ec112806b007202540508d8500160534741800d01be1904323829505820d34017400b801e00840038013004e0004015806700f2022431d800b0071004e04780ca800f00140098001009223cc59a803d070e00840338019011e11cc7b98007002d00664798b35007a0e1c0078013000200640a68353003600cc0df86e5067e00b2019c03d11e62cd40078019029a0d4c00d80131b4d006e86390311c75006600088f3166a00f401b80130032030412382490162369c863825f037100660078039004600f40108041093e040c1c38013046600040198353048a010c8638e3b014e395401485a10ac20064022801b053a10ec37486a9008d01160228c9480332f9c04c8018808f14ec0e78ba6808b319c5f281eb003100ce01e8021001e000403588f3166a0e1400980330496081c71d804397ea2fe45d2843b192a079c63340338002421c12182630586035c01980a8808300f41c387e5000223cc59a801300ce15dc82d852b1ada0d4c13184010862186406080a7074638ec39a8c0f03e2179c40c403d8042004c00083f50009004e0008013004f0fc400240138026009c01e824f0fae15d41a98190807b030401a40138a96004a013c7e5004d00ee1038d35049e0c1c17c4035819e03da010c005006a008405980631b4d00d60028021006a018c05940359c121482014c0670a5616bc8c640218042001401e80291ce607b2010c005007a00d403f80210a460ea4733803b044a0244271840306f604e473f8b3521c2097c071827d056a053201dc07f00250086002807f0076019c2958557004100ee033803a807b01fc033857307c61544295803b8802334411280f6806b001403f803b014e00d468683e501cd00ee0678100806b001403f80a7037a16bc2c086d1019e01fc08083e5017900a602b83e5006e003c03b401d87ee02ea00ac15d17a1003e011800100d2) (ReplayFast.packedGroup 4 0x4800d000a00045a2806b00060fac70f80488007003c0088bd10006303c01c815f1139000e0088bd1181600140068b4500e2000460680070b0a158c1fa8e470aaa035437486a90016165438c85d7182e15ec00181cd18010046004800f029a0a6c6058011046600140098c07056e0aec6008031009e15bc03d81ce80270024007800d168a3a0c5db81630071004600380050022004c00a83eb0017304c00584391815005600080070092004e0028ded015e02cc63c4011801a001c00080d1169a004402e8b4b08722d4c71180b6802300040688e7b01a5000e297800318f100260008005011e03ac04e80fd000e003c008801301a2002409083d88027001400080d700260fac0614013800a004400380fd18f237b400080488023001c00280fd0026004488b4013800a001c009800901fa31e403580010b7201c41e3814520da037c007808f01d602746d1820701ae093401d83071dae18e400b83eb0091004e0008007015627a438c863b009100360098015001a000403280d301a202040038005001e02dc1bd8c3900ba10a4626855501ca009405f803f004621bc6aa801905ee059200cc353118500560328007002600040698005016e0dec61c8d510aaa0392009c00d001e00e43238164801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25483 : (runProg 6 (evenMask 217) (s25483,get4 s25483 0) p25483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h15 h16 h24 h39 h56 h62 h64 h72 h79 h80 h84 h88 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u44 := (R (R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88) u108 108)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s25483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4336,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1056 29),(R Z5376 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1905 109),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u62 Z2965 62)⟩,⟨⟨(R u65 Z221 65),Z4533,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,Z5527,Z1344,Z1344⟩,⟨(R u44 Z2152 44),(R (R Z7635 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3417⟩,⟨⟨Z488,Z4957,Z488,Z488⟩,⟨(R u29 Z1474 29),Z5720,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2359 109),Z3730⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5105,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1734,Z6835,Z1734,Z1734⟩,(R u113 Z2617 113),Z4098⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4403,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,Z5425,Z1128,Z1128⟩,⟨Z1960,(R (R Z7440 u16 16) u80 80),Z1960,Z1960⟩,(R u124 Z3029 124)⟩,⟨⟨(R u72 Z286 72),Z4596,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1369,Z5566,Z1369,Z1369⟩,⟨(R u44 Z2199 44),(R (R Z7664 u24 24) u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3467⟩,⟨⟨Z507,Z4981,Z507,Z507⟩,⟨(R u29 Z1506 29),Z5796,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2505 49),Z3803⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5132,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1770 39),(R (R Z7073 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2734,Z4138⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4450,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,Z5455,Z1174,Z1174⟩,⟨(R u39 Z1996 39),(R (R Z7466 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u72 Z380 72),Z4675,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1408,Z5616,Z1408,Z1408⟩,⟨(R u44 Z2249 44),Z7742,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3564⟩,⟨⟨Z547,Z5016,Z547,Z547⟩,⟨(R u29 Z1564 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2525 49),Z3873⟩,⟨⟨Z941,Z5164,Z941,Z941⟩,⟨Z1822,(R (R Z7197 u16 16) u80 80),Z1822,Z1822⟩,(R u56 Z2789 56),Z4166⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4496,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),Z5494,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2074 72),Z7552,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z447 65),Z4914,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1437 u60 60),Z5671,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u109 Z2319 109),Z3633⟩,⟨⟨(R u44 Z580 44),(R Z5082 u84 84),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6806 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2575,Z4061⟩,⟨⟨Z988,(R Z5335 u84 84),Z988,Z988⟩,⟨Z1845,(R (R Z7320 u24 24) u88 88),Z1845,Z1845⟩,(R u56 Z2841 56),(R Z4264 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z5385 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z1924,Z1924⟩,(R u124 Z2986 124)⟩,⟨⟨Z247,Z4551,Z247,Z247⟩,⟨Z1351,Z5535,Z1351,Z1351⟩,⟨Z2182,(R (R Z7640 u24 24) u88 88),Z2182,Z2182⟩,Z3434⟩,⟨⟨Z495,Z4965,Z495,Z495⟩,⟨(R u93 Z1485 93),Z5737,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2409 109),Z3741⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5110,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1751,Z6843,Z1751,Z1751⟩,(R u124 Z2662 124),Z4103⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4422,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),Z5433,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,(R (R Z7445 u16 16) u80 80),Z1969,Z1969⟩,(R u124 Z3034 124)⟩,⟨⟨Z290,Z4603,Z290,Z290⟩,⟨Z1380,Z5576,Z1380,Z1380⟩,⟨Z2232,(R (R Z7675 u24 24) u88 88),Z2232,Z2232⟩,Z3506⟩,⟨⟨Z511,Z4990,Z511,Z511⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5806,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2509 113),Z3827⟩,⟨⟨Z883,Z5139,Z883,Z883⟩,⟨Z1799,(R (R Z7108 u24 24) u88 88),Z1799,Z1799⟩,(R u62 (R u56 Z2749 56) 62),Z4144⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4467,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1194,Z5463,Z1194,Z1194⟩,⟨Z2030,(R (R Z7484 u16 16) u80 80),Z2030,Z2030⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4691,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1412,Z5633,Z1412,Z1412⟩,⟨(R u44 Z2257 44),Z7782,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3582⟩,⟨⟨(R Z559 u79 79),Z5024,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1568 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2531 49),Z3877⟩,⟨⟨Z955,Z5182,Z955,Z955⟩,⟨(R u44 Z1826 44),(R (R Z7232 u24 24) u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u56 Z2794 56),Z4170⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4513,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1307,Z5510,Z1307,Z1307⟩,⟨(R u45 Z2095 45),(R (R Z7570 u24 24) u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z462,(R Z4938 u84 84),Z462,Z462⟩,⟨Z1445,Z5688,Z1445,Z1445⟩,(R u45 Z2330 45),Z3651⟩,⟨⟨Z593,Z5089,Z593,Z593⟩,⟨(R u128 Z1645 128),(R (R Z6818 u24 24) u88 88),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u49 Z2588 49),Z4074⟩,⟨⟨Z997,(R Z5343 u84 84),Z997,Z997⟩,⟨Z1851,(R (R Z7338 u24 24) u88 88),Z1851,Z1851⟩,(R (R u56 Z2861 56) u64 64),(R Z4292 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4369,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R Z5407 u84 84),Z1095,Z1095⟩,⟨Z1943,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z1943,Z1943⟩,(R Z2997 u126 126)⟩,⟨⟨(R u72 Z275 72),Z4568,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1355,Z5542,Z1355,Z1355⟩,⟨(R Z2186 u108 108),(R (R Z7647 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3455⟩,⟨⟨Z499,Z4969,Z499,Z499⟩,⟨(R u93 Z1493 93),Z5755,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3762⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z5118,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1756,Z6857,Z1756,Z1756⟩,(R u49 Z2682 49),Z4119⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4432,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),Z5438,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,(R (R Z7453 u16 16) u80 80),Z1974,Z1974⟩,Z3042⟩,⟨⟨(R u15 Z314 15),Z4650,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1386,Z5598,Z1386,Z1386⟩,⟨(R Z2238 u108 108),Z7688,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3528⟩,⟨⟨(R u15 Z524 15),Z4997,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1531 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2513 113),Z3847⟩,⟨⟨Z927,Z5147,Z927,Z927⟩,⟨(R Z1813 u103 103),(R (R Z7176 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2779,Z4151⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4476,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),Z5472,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7496,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4708,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1416,Z5646,Z1416,Z1416⟩,(R (R u44 Z2267 44) u60 60),Z3596⟩,⟨⟨(R Z563 u79 79),Z5042,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1583 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2552 113),Z3881⟩,⟨⟨Z979,(R Z5316 u84 84),Z979,Z979⟩,⟨Z1830,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z1830,Z1830⟩,(R u39 Z2807 39),Z4187⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4518,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1323,Z5515,Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R (R Z7575 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3325⟩,⟨⟨Z472,(R Z4942 u84 84),Z472,Z472⟩,⟨(R u124 Z1452 124),Z5701,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u45 Z2334 45),Z3677⟩,⟨⟨(R Z612 u80 80),Z5093,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6823 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2602 113),Z4080⟩,⟨⟨Z1004,(R Z5357 u84 84),Z1004,Z1004⟩,⟨Z1860,Z7345,Z1860,Z1860⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z4312 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1117 u24 24),Z5420,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1949,(R (R Z7435 u16 16) u80 80),Z1949,Z1949⟩,(R Z3022 u60 60)⟩,⟨⟨Z282,Z4587,Z282,Z282⟩,⟨Z1359,Z5552,Z1359,Z1359⟩,⟨(R u44 Z2191 44),(R (R Z7656 u24 24) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3462⟩,⟨⟨Z503,Z4974,Z503,Z503⟩,⟨(R u29 Z1502 29),Z5773,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2493 49),Z3767⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5126,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,(R (R Z6941 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2714 113),Z4130⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4443,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1170 u24 24),Z5445,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1983 39),(R (R Z7459 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4656,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1395,Z5603,Z1395,Z1395⟩,⟨(R u44 Z2243 44),Z7697,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3540⟩,⟨⟨Z536,Z5005,Z536,Z536⟩,⟨(R u29 Z1554 29),(R (R Z6767 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2517 113),Z3857⟩,⟨⟨(R Z932 u84 84),Z5152,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1818,(R (R Z7191 u16 16) u80 80),Z1818,Z1818⟩,(R (R Z2784 u120 120) u126 126),Z4156⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4490,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),Z5480,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2047 56),(R (R Z7509 u24 24) u88 88),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4909,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,Z5657,Z1424,Z1424⟩,(R u109 Z2313 109),Z3617⟩,⟨⟨Z568,(R Z5075 u84 84),Z568,Z568⟩,⟨Z1606,Z6795,Z1606,Z1606⟩,(R u113 Z2556 113),Z3885⟩,⟨⟨(R Z983 u84 84),(R Z5329 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1834,(R (R Z7299 u16 16) u80 80),Z1834,Z1834⟩,(R Z2835 u120 120),(R Z4260 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4527,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,Z5522,Z1330,Z1330⟩,⟨(R u44 Z2138 44),Z7584,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3339⟩,⟨⟨Z477,Z4952,Z477,Z477⟩,⟨(R u29 Z1468 29),Z5712,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2338 45),Z3688⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5101,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6830,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2613 113),Z4087⟩,⟨⟨Z1042,(R Z5366 u84 84),Z1042,Z1042⟩,⟨(R Z1868 u108 108),(R (R Z7403 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2942 u125 125),Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4341,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1057 29),(R Z5377 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),(R (R Z7412 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z227 65),Z4535,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,Z5531,Z1345,Z1345⟩,⟨Z2156,(R (R Z7637 u24 24) u88 88),Z2156,Z2156⟩,Z3422⟩,⟨⟨Z489,Z4959,Z489,Z489⟩,⟨(R u29 Z1477 29),Z5724,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2360 109),Z3733⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5106,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1736,Z6839,Z1736,Z1736⟩,Z2626,Z4099⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4404,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,Z5426,Z1139,Z1139⟩,⟨Z1962,(R (R Z7441 u16 16) u80 80),Z1962,Z1962⟩,(R u124 Z3031 124)⟩,⟨⟨(R u72 Z287 72),Z4599,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1370,Z5567,Z1370,Z1370⟩,⟨Z2205,(R (R Z7665 u24 24) u88 88),Z2205,Z2205⟩,Z3488⟩,⟨⟨Z508,Z4982,Z508,Z508⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5797,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2506 113),Z3806⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5133,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1772 39),(R (R Z7078 u16 16) u80 80),(R u39 Z1772 39),(R u39 Z1772 39)⟩,(R u62 (R u56 Z2736 56) 62),Z4139⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,Z5457,Z1187,Z1187⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z7479 u16 16) u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u72 Z383 72),Z4676,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1409,Z5619,Z1409,Z1409⟩,⟨(R u44 Z2251 44),Z7754,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3566⟩,⟨⟨Z548,Z5020,Z548,Z548⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z6780 u16 16) u80 80),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R u49 Z2527 49),Z3874⟩,⟨⟨Z942,Z5173,Z942,Z942⟩,⟨(R u44 Z1823 44),(R (R Z7198 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u56 (R u39 Z2790 39) 56),Z4167⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4510,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),Z5498,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7567 u24 24) u88 88),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R Z455 u77 77),Z4915,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1440,Z5674,Z1440,Z1440⟩,(R u109 Z2322 109),Z3639⟩,⟨⟨(R u44 Z581 44),(R Z5083 u84 84),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6807,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2578 49),Z4062⟩,⟨⟨Z991,(R Z5339 u84 84),Z991,Z991⟩,⟨Z1847,(R (R Z7332 u24 24) u88 88),Z1847,Z1847⟩,(R u56 Z2843 56),(R Z4266 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4351,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z5389 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z1936,Z1936⟩,(R u124 Z2987 124)⟩,⟨⟨Z264,Z4555,Z264,Z264⟩,⟨Z1352,Z5536,Z1352,Z1352⟩,⟨(R Z2183 u108 108),(R (R Z7641 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3451⟩,⟨⟨Z496,Z4966,Z496,Z496⟩,⟨(R u93 Z1486 93),Z5738,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2411 109),Z3756⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5114,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1753,Z6848,Z1753,Z1753⟩,(R u124 Z2668 124),Z4104⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4423,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),Z5434,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1971,(R (R Z7447 u16 16) u80 80),Z1971,Z1971⟩,(R u124 Z3035 124)⟩,⟨⟨Z291,Z4604,Z291,Z291⟩,⟨Z1381,Z5580,Z1381,Z1381⟩,⟨Z2233,(R (R Z7678 u24 24) u88 88),Z2233,Z2233⟩,Z3512⟩,⟨⟨Z512,Z4991,Z512,Z512⟩,⟨(R u93 Z1527 93),Z5838,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2510 113),Z3829⟩,⟨⟨Z894,Z5141,Z894,Z894⟩,⟨Z1800,(R (R Z7112 u24 24) u88 88),Z1800,Z1800⟩,(R u56 Z2750 56),Z4146⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4468,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),Z5464,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2032 39),(R (R Z7489 u24 24) u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4692,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1413,Z5637,Z1413,Z1413⟩,⟨(R u44 Z2260 44),Z7804,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3585⟩,⟨⟨(R Z560 u79 79),Z5028,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z6784 u16 16) u80 80),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u113 Z2549 113),Z3878⟩,⟨⟨Z958,Z5186,Z958,Z958⟩,⟨(R u44 Z1827 44),(R (R Z7233 u24 24) u88 88),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u56 (R u39 Z2795 39) 56),Z4171⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4514,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1316,Z5511,Z1316,Z1316⟩,⟨Z2107,(R (R Z7572 u24 24) u88 88),Z2107,Z2107⟩,Z3317⟩,⟨⟨Z465,(R Z4939 u84 84),Z465,Z465⟩,⟨(R u124 Z1446 124),Z5692,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 Z2331 45),Z3671⟩,⟨⟨Z594,Z5090,Z594,Z594⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6819 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2589 49),Z4076⟩,⟨⟨Z998,(R Z5347 u84 84),Z998,Z998⟩,⟨Z1854,(R (R Z7339 u24 24) u88 88),Z1854,Z1854⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z4293 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4370,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R Z5411 u84 84),Z1101,Z1101⟩,⟨Z1945,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z1945,Z1945⟩,Z2999⟩,⟨⟨(R u72 Z276 72),Z4569,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1356,Z5545,Z1356,Z1356⟩,⟨Z2187,(R (R Z7648 u24 24) u88 88),Z2187,Z2187⟩,Z3456⟩,⟨⟨Z500,Z4970,Z500,Z500⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5756,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u128 Z2469 128),Z3763⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z5120,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1758,Z6869,Z1758,Z1758⟩,(R Z2705 u61 61),Z4120⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,Z5442,Z1148,Z1148⟩,⟨Z1975,(R (R Z7455 u16 16) u80 80),Z1975,Z1975⟩,Z3043⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4651,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1388,Z5599,Z1388,Z1388⟩,⟨(R Z2239 u108 108),Z7689,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3531⟩,⟨⟨(R u15 Z529 15),Z5001,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u93 Z1532 93),Z6748,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2514 113),Z3850⟩,⟨⟨Z928,Z5148,Z928,Z928⟩,⟨(R Z1814 u103 103),Z7177,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2781 u120 120) u126 126),Z4152⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4479,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),Z5474,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7501 u24 24) u88 88),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z3211⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4905 u84 84),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1418,Z5653,Z1418,Z1418⟩,(R (R u44 Z2268 44) u60 60),Z3613⟩,⟨⟨(R Z564 u79 79),Z5046,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1590 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2553 113),Z3882⟩,⟨⟨Z980,(R Z5318 u84 84),Z980,Z980⟩,⟨Z1831,(R (R Z7296 u16 16) u80 80),Z1831,Z1831⟩,Z2828,Z4188⟩⟩,⟨⟨⟨Z182,Z4519,Z182,Z182⟩,⟨Z1327,Z5516,Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3327⟩,⟨⟨Z473,(R Z4943 u84 84),Z473,Z473⟩,⟨(R u124 Z1455 124),Z5708,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u62 (R u45 Z2335 45) 62),Z3680⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5095,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6824 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2604 113),Z4081⟩,⟨⟨Z1005,(R Z5358 u84 84),Z1005,Z1005⟩,⟨Z1863,(R (R Z7398 u16 16) u80 80),Z1863,Z1863⟩,(R u49 Z2895 49),Z4313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4393,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1118 u24 24),Z5421,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1950,(R (R Z7436 u16 16) u80 80),Z1950,Z1950⟩,(R Z3023 u60 60)⟩,⟨⟨Z283,Z4588,Z283,Z283⟩,⟨Z1360,Z5553,Z1360,Z1360⟩,⟨(R u44 Z2193 44),(R (R Z7661 u24 24) u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3463⟩,⟨⟨Z504,Z4978,Z504,Z504⟩,⟨(R u29 Z1503 29),Z5774,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2496 49),Z3771⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5127,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,(R (R Z6976 u24 24) u88 88),Z1762,Z1762⟩,(R u113 Z2719 113),Z4132⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4446,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1171 u24 24),Z5449,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1984 39),(R (R Z7462 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u72 Z329 72),Z4670,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1396,Z5607,Z1396,Z1396⟩,⟨(R u44 Z2244 44),Z7706,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3542⟩,⟨⟨Z541,Z5006,Z541,Z541⟩,⟨(R u29 Z1555 29),Z6768,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2518 113),Z3861⟩,⟨⟨(R Z933 u84 84),Z5156,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1819,(R (R Z7192 u16 16) u80 80),Z1819,Z1819⟩,(R Z2785 u126 126),Z4162⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4492,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1267 29),Z5488,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2067,Z7516,Z2067,Z2067⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4910,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,Z5658,Z1425,Z1425⟩,(R u109 Z2314 109),Z3618⟩,⟨⟨(R u44 Z569 44),(R Z5076 u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6800,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2557 113),Z3886⟩,⟨⟨(R Z984 u84 84),(R Z5330 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1835 44),(R (R Z7302 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R Z2836 u103 103) u120 120),(R Z4261 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4528,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1333,Z5523,Z1333,Z1333⟩,⟨Z2145,Z7618,Z2145,Z2145⟩,Z3341⟩,⟨⟨Z478,Z4954,Z478,Z478⟩,⟨(R u29 Z1469 29),Z5716,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u62 (R u45 Z2339 45) 62),Z3706⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5102,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6831,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2614 113),Z4088⟩,⟨⟨(R u29 Z1044 29),(R Z5367 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u108 108),(R (R Z7405 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2946,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4342,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1065,(R Z5381 u84 84),Z1065,Z1065⟩,⟨(R u109 Z1917 109),(R (R Z7417 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u65 Z233 65),Z4536,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,Z5532,Z1347,Z1347⟩,⟨Z2171,(R (R Z7638 u24 24) u88 88),Z2171,Z2171⟩,Z3430⟩,⟨⟨Z491,Z4960,Z491,Z491⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5732,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u109 Z2362 109),Z3735⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5108,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1749,Z6840,Z1749,Z1749⟩,Z2628,Z4100⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4418,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,Z5430,Z1140,Z1140⟩,⟨Z1963,(R (R Z7442 u16 16) u80 80),Z1963,Z1963⟩,(R u124 Z3032 124)⟩,⟨⟨(R u72 Z288 72),Z4600,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1374,Z5571,Z1374,Z1374⟩,⟨Z2209,(R (R Z7673 u24 24) u88 88),Z2209,Z2209⟩,Z3489⟩,⟨⟨Z509,Z4985,Z509,Z509⟩,⟨(R u29 Z1508 29),Z5801,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2507 113),Z3823⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5137,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1785,(R (R Z7083 u24 24) u88 88),Z1785,Z1785⟩,(R u62 (R u56 Z2745 56) 62),Z4140⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4452,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1192,Z5458,Z1192,Z1192⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z7480 u16 16) u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u72 Z386 72),Z4689,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1410,Z5620,Z1410,Z1410⟩,⟨(R u44 Z2253 44),Z7770,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3572⟩,⟨⟨Z554,Z5022,Z554,Z554⟩,⟨(R u29 Z1566 29),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2528 49),Z3875⟩,⟨⟨Z943,Z5177,Z943,Z943⟩,⟨Z1824,(R (R Z7199 u16 16) u80 80),Z1824,Z1824⟩,(R u56 Z2791 56),Z4168⟩⟩,⟨⟨⟨Z141,Z4511,Z141,Z141⟩,⟨(R u93 Z1293 93),Z5502,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R (R Z7568 u24 24) u88 88),Z2083,Z2083⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z459,Z4916,Z459,Z459⟩,⟨Z1442,Z5675,Z1442,Z1442⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3642⟩,⟨⟨(R u44 Z585 44),(R Z5087 u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6812,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2579 49),Z4065⟩,⟨⟨Z992,(R Z5340 u84 84),Z992,Z992⟩,⟨Z1848,(R (R Z7334 u24 24) u88 88),Z1848,Z1848⟩,(R u56 Z2846 56),(R Z4270 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4352,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z5398 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),Z1937,Z1937⟩,(R u124 Z2988 124)⟩,⟨⟨Z267,Z4556,Z267,Z267⟩,⟨Z1353,Z5537,Z1353,Z1353⟩,⟨(R Z2184 u108 108),(R (R Z7643 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3452⟩,⟨⟨Z497,Z4967,Z497,Z497⟩,⟨(R u93 Z1489 93),Z5742,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2420 109),Z3758⟩,⟨⟨(R Z722 u77 77),Z5116,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1754,Z6850,Z1754,Z1754⟩,(R (R Z2677 u84 84) u120 120),Z4117⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4426,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),Z5436,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1972,(R (R Z7448 u16 16) u80 80),Z1972,Z1972⟩,Z3038⟩,⟨⟨Z293,Z4618,Z293,Z293⟩,⟨Z1382,Z5587,Z1382,Z1382⟩,⟨(R Z2236 u108 108),(R (R Z7679 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3517⟩,⟨⟨(R u15 Z518 15),Z4993,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1528 93),Z5842,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2511 113),Z3830⟩,⟨⟨Z907,Z5142,Z907,Z907⟩,⟨Z1811,(R (R Z7116 u24 24) u88 88),Z1811,Z1811⟩,(R u62 Z2754 62),Z4147⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4471,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),Z5467,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z7490,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4706,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1414,Z5638,Z1414,Z1414⟩,⟨(R (R u44 Z2263 44) u60 60),Z7833,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3589⟩,⟨⟨(R Z561 u79 79),Z5037,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1580 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2550 113),Z3879⟩,⟨⟨Z960,(R Z5313 u84 84),Z960,Z960⟩,⟨Z1828,Z7252,Z1828,Z1828⟩,(R u56 Z2796 56),Z4172⟩⟩,⟨⟨⟨Z176,Z4515,Z176,Z176⟩,⟨Z1317,Z5512,Z1317,Z1317⟩,⟨(R u109 Z2110 109),(R (R Z7573 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3318⟩,⟨⟨Z470,(R Z4940 u84 84),Z470,Z470⟩,⟨(R u124 Z1449 124),Z5693,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u62 (R u45 Z2332 45) 62),Z3672⟩,⟨⟨Z599,Z5091,Z599,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6820 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2590 49),Z4078⟩,⟨⟨Z999,(R Z5351 u84 84),Z999,Z999⟩,⟨Z1856,(R (R Z7341 u24 24) u88 88),Z1856,Z1856⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z4294 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4373,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,Z5418,Z1105,Z1105⟩,⟨Z1947,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z1947,Z1947⟩,Z3018⟩,⟨⟨(R u72 Z277 72),Z4571,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1357,Z5546,Z1357,Z1357⟩,⟨(R Z2188 u108 108),(R (R Z7654 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3458⟩,⟨⟨Z501,Z4972,Z501,Z501⟩,⟨Z1500,Z5760,Z1500,Z1500⟩,(R u128 Z2475 128),Z3764⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z5121,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1759,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1759,Z1759⟩,(R u113 Z2708 113),(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4436,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,Z5443,Z1160,Z1160⟩,⟨Z1976,(R (R Z7456 u16 16) u80 80),Z1976,Z1976⟩,Z3044⟩,⟨⟨(R u15 Z317 15),Z4652,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1392,Z5601,Z1392,Z1392⟩,⟨(R Z2240 u108 108),Z7691,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3536⟩,⟨⟨(R u15 Z530 15),Z5002,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1534 93),(R (R Z6752 u24 24) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2515 113),Z3852⟩,⟨⟨(R Z930 u84 84),Z5150,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1815,(R (R Z7188 u16 16) u80 80),Z1815,Z1815⟩,(R (R Z2782 u120 120) u126 126),Z4154⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4486,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,Z5475,Z1200,Z1200⟩,⟨(R u56 Z2042 56),(R (R Z7506 u24 24) u88 88),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4906,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1419,Z5654,Z1419,Z1419⟩,(R u45 Z2299 45),Z3614⟩,⟨⟨Z565,Z5050,Z565,Z565⟩,⟨(R u93 Z1592 93),Z6793,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2554 113),Z3883⟩,⟨⟨Z981,(R Z5322 u84 84),Z981,Z981⟩,⟨(R u44 Z1832 44),(R (R Z7297 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2831,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4525,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1328,Z5520,Z1328,Z1328⟩,⟨Z2133,Z7582,Z2133,Z2133⟩,Z3335⟩,⟨⟨Z475,(R Z4947 u84 84),Z475,Z475⟩,⟨(R u124 Z1458 124),Z5710,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u45 Z2336 45),Z3682⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5096,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6826 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2605 113),Z4083⟩,⟨⟨Z1009,(R Z5362 u84 84),Z1009,Z1009⟩,⟨(R Z1865 u108 108),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u49 Z2901 49),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4401,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1119 u24 24),Z5422,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1951,(R (R Z7438 u16 16) u80 80),Z1951,Z1951⟩,(R Z3024 u60 60)⟩,⟨⟨(R u72 Z284 72),Z4594,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1362,Z5554,Z1362,Z1362⟩,⟨(R u44 Z2197 44),(R (R Z7662 u24 24) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3464⟩,⟨⟨Z505,Z4979,Z505,Z505⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5778,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2497 49),Z3773⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5128,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,(R (R Z7056 u24 24) u88 88),Z1763,Z1763⟩,(R u113 Z2720 113),Z4134⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4447,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1172 u24 24),Z5453,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1987 39),(R (R Z7463 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u72 Z332 72),Z4671,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1406,Z5611,Z1406,Z1406⟩,⟨(R u44 Z2246 44),Z7733,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3543⟩,⟨⟨Z542,Z5007,Z542,Z542⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6770,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u113 Z2519 113),Z3866⟩,⟨⟨Z934,Z5159,Z934,Z934⟩,⟨(R u44 Z1820 44),(R (R Z7194 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2786 u120 120) u126 126),Z4163⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4494,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),Z5489,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2069 72),Z7517,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u65 Z441 65),Z4911,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1427,Z5662,Z1427,Z1427⟩,(R u109 Z2315 109),Z3619⟩,⟨⟨(R u44 Z574 44),(R Z5077 u84 84),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6801,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2558 113),Z4050⟩,⟨⟨(R Z985 u84 84),(R Z5331 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1836 44),(R (R Z7303 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R Z2837 u103 103) u120 120),(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4531,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1335,Z5525,Z1335,Z1335⟩,⟨(R u44 Z2150 44),(R (R Z7633 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3351⟩,⟨⟨Z483,Z4955,Z483,Z483⟩,⟨(R u29 Z1470 29),Z5718,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2356 109),Z3725⟩,⟨⟨Z671,Z5103,Z671,Z671⟩,⟨Z1712,Z6833,Z1712,Z1712⟩,(R u113 Z2615 113),Z4094⟩,⟨⟨(R u29 Z1050 29),(R Z5368 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1870 u108 108),(R (R Z7406 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u62 Z2953 62),Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4349,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1070 93),(R Z5383 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z244 u77 77),Z4550,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1348,Z5533,Z1348,Z1348⟩,⟨Z2180,(R (R Z7639 u24 24) u88 88),Z2180,Z2180⟩,Z3433⟩,⟨⟨Z492,Z4961,Z492,Z492⟩,⟨(R u93 Z1484 93),Z5733,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2364 109),Z3739⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5109,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1750,Z6842,Z1750,Z1750⟩,(R u56 Z2647 56),Z4101⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4420,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),Z5432,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1966,(R (R Z7444 u16 16) u80 80),Z1966,Z1966⟩,(R u124 Z3033 124)⟩,⟨⟨(R u72 Z289 72),Z4602,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1376,Z5572,Z1376,Z1376⟩,⟨Z2229,(R (R Z7674 u24 24) u88 88),Z2229,Z2229⟩,Z3505⟩,⟨⟨Z510,Z4986,Z510,Z510⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5802,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2508 113),Z3826⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5138,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,(R (R Z7095 u24 24) u88 88),Z1789,Z1789⟩,(R u62 (R u56 Z2748 56) 62),Z4142⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4466,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,Z5459,Z1193,Z1193⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z7481 u16 16) u80 80),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u72 Z392 72),Z4690,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1411,Z5624,Z1411,Z1411⟩,⟨(R u44 Z2255 44),Z7771,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3575⟩,⟨⟨Z558,Z5023,Z558,Z558⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z6782 u16 16) u80 80),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u49 Z2530 49),Z3876⟩,⟨⟨Z944,Z5178,Z944,Z944⟩,⟨Z1825,(R (R Z7227 u24 24) u88 88),Z1825,Z1825⟩,(R u56 (R u39 Z2793 39) 56),Z4169⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4512,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1304,Z5509,Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R Z7569 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z460,Z4920,Z460,Z460⟩,⟨(R u124 Z1443 124),Z5679,(R u124 Z1443 124),(R u124 Z1443 124)⟩,Z2329,Z3649⟩,⟨⟨(R Z586 u16 16),Z5088,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u128 Z1639 128),Z6813,(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u49 Z2586 49),Z4070⟩,⟨⟨Z993,(R Z5341 u84 84),Z993,Z993⟩,⟨Z1850,(R (R Z7335 u24 24) u88 88),Z1850,Z1850⟩,(R u56 Z2852 56),(R Z4288 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4366,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R Z5403 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z1940,Z1940⟩,Z2992⟩,⟨⟨(R Z270 u8 8),Z4564,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1354,Z5541,Z1354,Z1354⟩,⟨(R Z2185 u108 108),(R (R Z7646 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3454⟩,⟨⟨Z498,Z4968,Z498,Z498⟩,⟨(R u93 Z1490 93),Z5746,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2435,Z3759⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5117,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1755,Z6851,Z1755,Z1755⟩,Z2681,Z4118⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4428,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,Z5437,Z1146,Z1146⟩,⟨Z1973,(R (R Z7450 u16 16) u80 80),Z1973,Z1973⟩,Z3041⟩,⟨⟨Z300,Z4619,Z300,Z300⟩,⟨Z1383,Z5593,Z1383,Z1383⟩,⟨(R Z2237 u108 108),(R (R Z7682 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3527⟩,⟨⟨(R u15 Z519 15),Z4996,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1529 93),Z5846,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2512 113),Z3842⟩,⟨⟨Z926,Z5143,Z926,Z926⟩,⟨(R Z1812 u103 103),(R (R Z7173 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2770,Z4148⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4472,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),Z5468,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2035 39),Z7495,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4707,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1415,Z5642,Z1415,Z1415⟩,(R (R u44 Z2266 44) u60 60),Z3591⟩,⟨⟨Z562,Z5041,Z562,Z562⟩,⟨(R u93 Z1581 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2551 113),Z3880⟩,⟨⟨Z962,(R Z5314 u84 84),Z962,Z962⟩,⟨(R u44 Z1829 44),Z7260,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u56 (R u39 Z2797 39) 56),Z4186⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4516,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1322,Z5514,Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R (R Z7574 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3323⟩,⟨⟨Z471,(R Z4941 u84 84),Z471,Z471⟩,⟨Z1451,Z5697,Z1451,Z1451⟩,(R u45 Z2333 45),Z3675⟩,⟨⟨Z605,Z5092,Z605,Z605⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6821 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2591 49),Z4079⟩,⟨⟨Z1003,(R Z5352 u84 84),Z1003,Z1003⟩,⟨Z1857,Z7344,Z1857,Z1857⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z4296 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4374,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z5419,Z1114,Z1114⟩,⟨Z1948,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z1948,Z1948⟩,(R Z3020 u60 60)⟩,⟨⟨Z281,Z4572,Z281,Z281⟩,⟨Z1358,Z5550,Z1358,Z1358⟩,⟨Z2189,(R (R Z7655 u24 24) u88 88),Z2189,Z2189⟩,Z3460⟩,⟨⟨Z502,Z4973,Z502,Z502⟩,⟨(R u29 Z1501 29),Z5769,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2483 u80 80) u108 108),Z3765⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5122,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1760,(R (R Z6936 u16 16) u80 80),Z1760,Z1760⟩,(R u113 Z2713 113),(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4442,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,Z5444,Z1167,Z1167⟩,⟨(R u39 Z1981 39),(R (R Z7457 u16 16) u80 80),(R u39 Z1981 39),(R u39 Z1981 39)⟩,Z3051⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4655,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1394,Z5602,Z1394,Z1394⟩,⟨Z2241,Z7692,Z2241,Z2241⟩,Z3538⟩,⟨⟨(R u15 Z531 15),Z5003,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1553,(R (R Z6764 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2516 113),Z3856⟩,⟨⟨(R Z931 u84 84),Z5151,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1817 u103 103),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2783 u120 120),Z4155⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4488,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,Z5476,Z1254,Z1254⟩,⟨(R u56 Z2044 56),(R (R Z7507 u24 24) u88 88),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4907,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1421,Z5656,Z1421,Z1421⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3615⟩,⟨⟨Z567,(R Z5073 u84 84),Z567,Z567⟩,⟨(R u93 Z1594 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2555 113),Z3884⟩,⟨⟨Z982,(R Z5326 u84 84),Z982,Z982⟩,⟨(R u44 Z1833 44),(R (R Z7298 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R Z2834 u103 103) u120 120),(R Z4256 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4526,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1329,Z5521,Z1329,Z1329⟩,⟨Z2136,Z7583,Z2136,Z2136⟩,Z3337⟩,⟨⟨Z476,(R Z4951 u84 84),Z476,Z476⟩,⟨(R Z1460 u84 84),Z5711,(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u62 (R u45 Z2337 45) 62),Z3684⟩,⟨⟨(R Z615 u108 108),Z5097,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6829,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2612 113),Z4085⟩,⟨⟨(R Z1014 u24 24),(R Z5364 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z7400 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u49 Z2907 49),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4402,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1121 u24 24),Z5424,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1954,(R (R Z7439 u16 16) u80 80),Z1954,Z1954⟩,(R u124 Z3028 124)⟩,⟨⟨(R u72 Z285 72),Z4595,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1368,Z5558,Z1368,Z1368⟩,⟨(R u44 Z2198 44),(R (R Z7663 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3465⟩,⟨⟨Z506,Z4980,Z506,Z506⟩,⟨(R u29 Z1505 29),Z5782,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2502 49),Z3774⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5129,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1765,Z1765⟩,(R Z2731 u125 125),Z4136⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4449,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1173 u24 24),Z5454,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1993 39),(R (R Z7464 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4672,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1407,Z5612,Z1407,Z1407⟩,⟨(R u44 Z2247 44),Z7736,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3563⟩,⟨⟨Z546,Z5011,Z546,Z546⟩,⟨(R u29 Z1557 29),Z6771,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2521 113),Z3868⟩,⟨⟨Z936,Z5160,Z936,Z936⟩,⟨Z1821,(R (R Z7196 u16 16) u80 80),Z1821,Z1821⟩,Z2787,Z4164⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4495,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),Z5493,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2071 72),Z7518,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u65 Z446 65),Z4912,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1430,Z5667,Z1430,Z1430⟩,(R u109 Z2318 109),Z3620⟩,⟨⟨(R u44 Z575 44),(R Z5079 u84 84),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6802,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2574,Z4052⟩,⟨⟨(R Z986 u84 84),(R Z5334 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1838 44),(R (R Z7305 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R Z2838 u103 103) u120 120),(R Z4263 u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4532,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1336,Z5526,Z1336,Z1336⟩,⟨(R u44 Z2151 44),(R (R Z7634 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3372⟩,⟨⟨Z486,Z4956,Z486,Z486⟩,⟨(R u29 Z1473 29),Z5719,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2357 109),Z3726⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5104,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1723,Z6834,Z1723,Z1723⟩,(R u113 Z2616 113),Z4096⟩,⟨⟨(R u29 Z1051 29),(R Z5372 u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7407 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u62 Z2964 62),Z4334⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25483 ok25483)
