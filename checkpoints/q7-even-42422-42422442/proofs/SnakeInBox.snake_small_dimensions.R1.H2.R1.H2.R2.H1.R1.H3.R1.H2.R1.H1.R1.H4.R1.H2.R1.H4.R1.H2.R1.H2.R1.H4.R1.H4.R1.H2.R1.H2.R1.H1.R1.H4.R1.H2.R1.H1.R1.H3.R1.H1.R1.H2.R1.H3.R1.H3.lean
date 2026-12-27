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
private def s30139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620398538776) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 7084324429206577840156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 698140415546802196) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 1153003977911222292) (lf 16040943819) (lf 16040943819))) (node (node (lf 1122313) (lf 98959536488483) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 1008911876090232872) (lf 7449468943) (lf 7449468943)) (node (lf 7449698319) (lf 828752501791981604) (lf 7449698319) (lf 7449698319)) (node (lf 16577650871) (lf 17181229094) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1008905279020367907) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 7896107279136445759534) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287234073) (lf 1130538759554515012) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 1062939679261392932) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 7379400274593406222360) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 828747552714588168) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163)) (node (lf 3342675) (lf 1153055658313941062) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1204363) (lf 954846689523949592) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 7822230220953321111580) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964745) (lf 1130531059751780372) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773452463) (lf 936830092259754004) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1138699) (lf 139648916504616) (lf 1138699) (lf 1138699)) (node (lf 4362461225) (lf 7895990184446622285868) (lf 4362461225) (lf 4362461225)) (node (lf 102158438002440724053245970) (lf 1130511269750145062) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753999134904) (lf 17181474884) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 46732801187861) (lf 1008906378532118582) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 9371810779537410097204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 114359611883600) (lf 1728715) (lf 1728715)) (node (lf 3473695) (lf 8560226090190170095654) (lf 3473695) (lf 3473695))) (node (node (lf 101715094462601) (lf 6715389545532692463640) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523358271) (lf 1107970729612066824) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 1153012773199069192) (lf 7047258149) (lf 7047258149)) (node (lf 3539291) (lf 140753863868504) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9463472261) (lf 783712101566103580) (lf 9463472261) (lf 9463472261)) (node (lf 7046897705) (lf 8265105201110486532124) (lf 7046897705) (lf 7046897705)) (node (lf 128107132035271) (lf 1044920335768289302) (lf 128107132035271) (lf 128107132035271)) (node (lf 1657385143260479568) (lf 738672808166719510) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10537246859) (lf 1008900880973791267) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412501) (lf 7822284272944942678060) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 1130538757541249062) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358953199) (lf 16509747288) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117110136348821) (lf 1144019869408149568) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107974297) (lf 9371900852629469298742) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810645) (lf 17181139032) (lf 1810645) (lf 1810645)) (node (lf 3391797) (lf 8560226100085774745656) (lf 3391797) (lf 3391797))) (node (node (lf 846763051944411276) (lf 7379508360984463310872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304824) (lf 85221547114508) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 8560226073697495678984) (lf 15369543845) (lf 15369543845)) (lf 3309929))) (node (node (node (lf 1543626759) (lf 963859940924637212) (lf 1543626759) (lf 1543626759)) (node (lf 3020201997) (lf 954858784151683112) (lf 3020201997) (lf 3020201997)) (node (lf 15906513093) (lf 16845946950) (lf 15906513093) (lf 15906513093)) (node (lf 16443547861) (lf 91270471270436) (lf 16443547861) (lf 16443547861))) (node (node (lf 385039) (lf 1144009973803499566) (lf 385039) (lf 385039)) (node (lf 134702591025317) (lf 7379508373079091216430) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617969311018801217558) (lf 140749837656120) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3260675) (lf 8560036937906308562980) (lf 3260675) (lf 3260675))) (node (node (lf 5838921751) (lf 1008922877850550356) (lf 5838921751) (lf 5838921751)) (node (lf 2056381) (lf 9371900862525073948744) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942032) (lf 81372987424776) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3547567) (lf 1153035866970128452) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 8265105198911463276568) (lf 1368227) (lf 1368227)) (node (lf 11953940559313576148996) (lf 828747553117241358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577847527) (lf 8560027918612425900046) (lf 16577847527) (lf 16577847527)) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 774702703288090648) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 8264916049926136627228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 747682760227078164) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 892973) (lf 108861583835156) (lf 892973) (lf 892973))) (node (node (lf 9740205152082650513412) (lf 100066497314856) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015105872015) (lf 1008916274136809512) (lf 105015105872015) (lf 105015105872015)) (node (lf 1504262754050588686) (lf 90170356072484) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 17249001717) (lf 127555697705016) (lf 17249001717) (lf 17249001717))) (node (node (lf 7748434236364146507923) (lf 1144013272338382900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 8265096203806836424750) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210304249880) (lf 108862053744710) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277077) (lf 8781695104366632828964) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346057) (lf 9371648634557661675544) (lf 48929945346057) (lf 48929945346057)) (node (lf 499757) (lf 891797947497889800) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 17180983304) (lf 1892547) (lf 1892547)) (node (lf 3424599) (lf 140751447720016) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 963877532842246168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 7896026204447548293148) (lf 2751782921) (lf 2751782921)) (node (lf 44535120437257) (lf 1130538756333289492) (lf 44535120437257) (lf 44535120437257)) (node (lf 139654017663150) (lf 1153055654958497812) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 2885804043) (lf 810742494416699427) (lf 2885804043) (lf 2885804043)) (node (lf 368681) (lf 7084360466799689891884) (lf 368681) (lf 368681)) (node (lf 16309215443) (lf 1130517866820010022) (lf 16309215443) (lf 16309215443)) (node (lf 2089211) (lf 130855172161606) (lf 2089211) (lf 2089211))) (node (node (lf 117108257235091) (lf 1144021519950659638) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813353) (lf 8265096207105371308084) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 1130533262801600592) (lf 1663131) (lf 1663131)) (node (lf 3195173) (lf 140748629147686) (lf 3195173) (lf 3195173))) (node (node (lf 101165338640532) (lf 7895981166252251250712) (lf 101165338640532) (lf 101165338640532)) (node (lf 516143) (lf 698136016963354636) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 8560117987306438590472) (lf 7852564549) (lf 7852564549)) (node (lf 3440993) (lf 1153055660998295662) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 878300893853155356) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 810742494416699432) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 1130537656955863062) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662547) (lf 7305739397988488773654) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155205) (lf 1144008874291871788) (lf 1155205) (lf 1155205)) (node (lf 64324987297813) (lf 7822320301741961707564) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 891813891691561016) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445881521099733975230) (lf 134155988795496) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7822230220957885309074) (lf 963880277192015939) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639129) (lf 7822320312737077985344) (lf 12416639129) (lf 12416639129)) (node (lf 17114603743) (lf 1130537662458789992) (lf 17114603743) (lf 17114603743)) (node (lf 3178809) (lf 1107986671322464312) (lf 3178809) (lf 3178809))) (node (node (lf 8117414155484147122316) (lf 8264961083723387158552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922744) (lf 1062934733606715404) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 1153051256106614792) (lf 7986815079) (lf 7986815079)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 1008895937198424092) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125925) (lf 864790088797028392) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906414733) (lf 15570526312) (lf 15906414733) (lf 15906414733)) (node (lf 2023543) (lf 11006574628) (lf 2023543) (lf 2023543))) (node (node (lf 9597722761) (lf 878301994975412276) (lf 9597722761) (lf 9597722761)) (node (lf 9002857885867424759972) (lf 9371756733043346669614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 936856485035114564) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 1153012775078117412) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834823) (lf 1008923970718318659) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056383) (lf 9371909876321398472788) (lf 2056383) (lf 2056383)) (node (lf 942181) (lf 6051207670890045292552) (lf 942181) (lf 942181)) (node (lf 3260741) (lf 1153051260133146692) (lf 3260741) (lf 3260741))) (node (node (lf 29140078370853) (lf 783712100156768284) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369576645) (lf 1130512367651176462) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 891790797451083790) (lf 16577781927) (lf 16577781927)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 819744752580083736) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 7084333436405832597532) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 882790749048438804) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 129752305074196) (lf 1957999) (lf 1957999))) (node (node (lf 10268778631) (lf 109962102112296) (lf 10268778631) (lf 10268778631)) (node (lf 855780147877691534) (lf 1008923970718318632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 663625) (lf 1071946881670430756) (lf 663625) (lf 663625)) (node (lf 17249001657) (lf 135252279214136) (lf 17249001657) (lf 17249001657))) (node (node (lf 46731190509587) (lf 878307492667850806) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 9371954891426951331886) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 1062958374113345606) (lf 1810643) (lf 1810643)) (node (lf 3375389) (lf 1153055656032239652) (lf 3375389) (lf 3375389))) (node (node (lf 48932092846101) (lf 819738698689347608) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559197) (lf 85221278679048) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 8560027915313891016712) (lf 1925283) (lf 1925283)) (node (lf 3277145) (lf 9003083079038570184784) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483101701) (lf 1143997876692082712) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 7896071240443822080028) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 747682760361295894) (lf 57730333810761) (lf 57730333810761)) (node (lf 909421) (lf 114359276273686) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 819749701120606252) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 8264952087519248678956) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 1130531060959739942) (lf 64327135158293) (lf 64327135158293)) (node (lf 208914994659388) (lf 127557308317776) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 86321931657349) (lf 954868679756480547) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772715033) (lf 7822284278442500816950) (lf 31339772715033) (lf 31339772715033)) (node (lf 794717) (lf 1130538760359821392) (lf 794717) (lf 794717)) (node (lf 3326245) (lf 1153055656166457382) (lf 3326245) (lf 3326245))) (node (node (lf 1286299) (lf 6715398552731947221016) (lf 1286299) (lf 1286299)) (node (lf 17114341567) (lf 738675560435449868) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 882780299661443080) (lf 16443580645) (lf 16443580645)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 864780749122306076) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 954857684640038952) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 11007123492) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007157) (lf 8781478923887937257494) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 864786790262095907) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593222676) (lf 7896161321232462676012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 138001058037816) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249067201) (lf 134156257230956) (lf 17249067201) (lf 17249067201))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 7896161332227578953792) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401323098192) (lf 1130534364192292972) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391803) (lf 1153051259327840312) (lf 3391803) (lf 3391803))) (node (node (lf 19193643022) (lf 8265006119719660945432) (lf 19193643022) (lf 19193643022)) (node (lf 614467) (lf 140747891376140) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 1153011673955860492) (lf 7449927719) (lf 7449927719)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 1144000075715338268) (lf 11208302727) (lf 11208302727)) (node (lf 846771849111306380) (lf 1144013269854748712) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472298791052) (lf 15973179502) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 17114783987) (lf 134151425392676) (lf 17114783987) (lf 17114783987))) (node (node (lf 9530605704) (lf 900818892459933748) (lf 9530605704) (lf 9530605704)) (node (lf 9002857885867424645268) (lf 7896026214343152943150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 1044942876092203076) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 1153022670682914852) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145159) (lf 1144037459110920227) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 698139315229851656) (lf 1400987) (lf 1400987)) (node (lf 843843) (lf 675614716802023432) (lf 843843) (lf 843843)) (node (lf 3211591) (lf 8560226107782356140102) (lf 3211591) (lf 3211591))) (node (node (lf 88255274414894044026257412) (lf 900805692213231644) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 137998239465486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047028777) (lf 1044913185855569934) (lf 7047028777) (lf 7047028777)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 864774695835664408) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 8264925057125391384604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 936833944576983060) (lf 48933703852103) (lf 48933703852103)) (node (lf 909359) (lf 17181081620) (lf 909359) (lf 909359))) (node (node (lf 13490004101) (lf 117660831105064) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664227982) (lf 6715398563727063498796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712329) (lf 140748495478820) (lf 1712329) (lf 1712329)) (node (lf 16443580601) (lf 13154058308) (lf 16443580601) (lf 16443580601))) (node (node (lf 29138736029701) (lf 954863182198366262) (lf 29138736029701) (lf 29138736029701)) (node (lf 7010591510958326464662) (lf 7379562419573154644020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 1098987171132375110) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 9002839861568947552294) (lf 3522845) (lf 3522845))) (node (node (lf 10330573028832560988168) (lf 1008889885857480728) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564735) (lf 1071941932593037320) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 6789149491433807593480) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 1071984262045827160) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 774708756574732316) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 8265042150715703230492) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 936833944711200790) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726417) (lf 135249997512726) (lf 7315726417) (lf 7315726417))) (node (node (lf 10537246859) (lf 900814488306475052) (lf 10537246859) (lf 10537246859)) (node (lf 12282388627) (lf 7896026213243641315372) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1130534359494672422) (lf 64327135043605) (lf 64327135043605)) (node (lf 210015244697710) (lf 15570108504) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 117108257235077) (lf 963875879145463872) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953443865) (lf 7896107283534492270646) (lf 35737953443865) (lf 35737953443865)) (node (lf 761885) (lf 138004547862616) (lf 761885) (lf 761885)) (node (lf 3309863) (lf 7674737348549831868472) (lf 3309863) (lf 3309863))) (node (node (lf 33537050976269) (lf 7895990173451506008088) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 1130511268005314572) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 891787498916200456) (lf 15906676933) (lf 15906676933)) (lf 3342691))) (node (node (node (lf 1006706695) (lf 900827138327379996) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 810743593928343592) (lf 15772016811) (lf 15772016811)) (node (lf 1925323) (lf 12349300792) (lf 1925323) (lf 1925323)) (node (lf 7852433461) (lf 936831191771381782) (lf 7852433461) (lf 7852433461))) (node (node (lf 1171471) (lf 900815587818102830) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 9371909854331165917228) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 1130534360702631992) (lf 65426915254295) (lf 65426915254295)) (node (lf 3162371) (lf 17181818990) (lf 3162371) (lf 3162371))) (node (node (lf 3691175955) (lf 963886874261880899) (lf 3691175955) (lf 3691175955)) (node (lf 1564861) (lf 9371909865326282195008) (lf 1564861) (lf 1564861)) (node (lf 141302345490641) (lf 1130538762373087342) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 891820484265033796) (lf 3408193) (lf 3408193))) (node (node (lf 319523) (lf 9371846792941266337816) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 16845488142) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 108861181181966) (lf 16040927463) (lf 16040927463)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 107213926793256) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763625100) (lf 1008906378532012072) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436432399) (lf 16846340214) (lf 5436432399) (lf 5436432399)) (node (lf 17114783959) (lf 127554489745446) (lf 17114783959) (lf 17114783959))) (node (node (lf 13959807112) (lf 954862082686738484) (lf 13959807112) (lf 13959807112)) (node (lf 31339772698647) (lf 7822284274044454305838) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 1130534361507938372) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 8560181053094384680996) (lf 3211529) (lf 3211529))) (node (node (lf 7896026202252887867526) (lf 6420169582758764707864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 738675560167014408) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 101164197019656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457353) (lf 140750776631366) (lf 3457353) (lf 3457353))) (node (node (lf 810742502000967812) (lf 1144000075715117084) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6912925767) (lf 1071941932995690510) (lf 6912925767) (lf 6912925767)) (node (lf 128108541542600) (lf 6051207677487115059220) (lf 128108541542600) (lf 128108541542600)) (lf 98966985793588))))) (node (node (node (node (node (lf 90119) (lf 107212584583192) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 7379472334386467536924) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 10403086356) (lf 127008023044231) (lf 127008023044231)) (node (lf 9224444023324234301610) (lf 90169885884436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 40134926082057) (lf 98966985670696) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841409253391) (lf 1144019866924613672) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449665551) (lf 882795697320525860) (lf 7449665551) (lf 7449665551)) (node (lf 140204310421719) (lf 108863999754296) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12013707411) (lf 1008905283517022260) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 8265042160611307880494) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210438565960) (lf 140750642962500) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195149) (lf 1107975676206186532) (lf 3195149) (lf 3195149))) (node (node (lf 31337759301653) (lf 7822122132363240767512) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074909) (lf 1130504670667014152) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131)) (node (lf 3424597) (lf 1044949469739286608) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 954870333587488792) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 8264952078723155656732) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 1071941933398343700) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654017663206) (lf 8781587009179482718228) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1006739467) (lf 139651063988264) (lf 1006739467) (lf 1006739467)) (node (lf 385065) (lf 8264925065921484406828) (lf 385065) (lf 385065)) (node (lf 14430150867) (lf 891803996086911014) (lf 14430150867) (lf 14430150867)) (node (lf 135256306679992) (lf 114362497499206) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 83418980840614172431630340) (lf 1008913531129298998) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 7896107282434980642868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 138002668650576) (lf 2056403) (lf 2056403)) (node (lf 3490079) (lf 8781587019075087368230) (lf 3490079) (lf 3490079))) (node (node (lf 101715094446217) (lf 7084324427007554584600) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 1130538755527983112) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 7305739390291907379208) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 8781713156148537688168) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 878297595318222876) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 9371909845535072895004) (lf 7046766601) (lf 7046766601)) (node (lf 114912455614601) (lf 1130531059885998102) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986913395) (lf 9076536757075279380502) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988683) (lf 1008900885470511148) (lf 11610988683) (lf 11610988683)) (node (lf 31339638464533) (lf 7896071249239915102252) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 140748629696550) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203773386943) (lf 2097240) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117110136283269) (lf 1144019866924638272) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 8265105215404137693238) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 1130533264412213352) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 8781587028970692018232) (lf 3424565) (lf 3424565))) (node (node (lf 990878240020267148) (lf 7822230218754297856024) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 137998105247756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 1044909887320686600) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 963856087936163868) (lf 2617368583) (lf 2617368583)) (node (lf 7315234853) (lf 963865983540641832) (lf 7315234853) (lf 7315234853)) (node (lf 14027366541) (lf 13959913552) (lf 14027366541) (lf 14027366541)) (node (lf 16443547829) (lf 101166076067876) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745222795) (lf 1144009971319988270) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 7822230230848925761582) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 140754334187576) (lf 135804116066455) (lf 135804116066455)) (node (lf 3285391) (lf 8707610890496253411364) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546404981246148614) (lf 1144030864524427348) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 8265105225299742343240) (lf 1564851) (lf 1564851)) (node (lf 140752589668560) (lf 6051198663690790535176) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178821) (lf 1044942872669519940) (lf 3178821) (lf 3178821))) (node (node (lf 1400995) (lf 9371909843336049639448) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 882790748645785614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 8781388847497343172622) (lf 16040911047) (lf 16040911047)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 783715955561054232) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 9371720694350722990108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1130494775867523092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726061) (lf 114359142055956) (lf 15906726061) (lf 15906726061))) (node (node (lf 79791760605869319544422404) (lf 100060054863912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131404458746023) (lf 1144024264971190312) (lf 131404458746023) (lf 131404458746023)) (node (lf 1504262754050555918) (lf 1044925283906158628) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16577896681) (lf 129754720993336) (lf 16577896681) (lf 16577896681))) (node (node (lf 1220629) (lf 1144013269854871604) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 9371900848231422787630) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 138001997561926) (lf 761931) (lf 761931)) (node (lf 3162391) (lf 1153049058962374692) (lf 3162391) (lf 3162391))) (node (node (lf 48932092846103) (lf 774702701744554008) (lf 48932092846103) (lf 48932092846103)) (node (lf 499741) (lf 1130512367248523272) (lf 499741) (lf 499741)) (node (lf 1892515) (lf 6125057697579801018376) (lf 1892515) (lf 1892515)) (node (lf 3473751) (lf 8707908152260916215888) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1089541) (lf 1008889885857701912) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 8264961085922410414108) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745221) (lf 140754333892628) (lf 57730333745221) (lf 57730333745221)) (node (lf 139654017630382) (lf 101165136543766) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 532525) (lf 7379508371979579588652) (lf 532525) (lf 532525)) (node (lf 14430134419) (lf 91269867700262) (lf 14430134419) (lf 14430134419)) (node (lf 2056435) (lf 135253218738246) (lf 2056435) (lf 2056435))) (node (node (lf 99516339626131) (lf 900825483422728227) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 8265105214304626065460) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 1071971070926241872) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227941) (lf 8707908129171172032550) (lf 3227941) (lf 3227941))) (node (node (lf 828746454143238280) (lf 8264916047727113371672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1040447) (lf 698139315498287116) (lf 1040447) (lf 1040447)) (node (lf 7852564517) (lf 1153022668803866632) (lf 7852564517) (lf 7852564517)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 819744752848519196) (lf 11074117765) (lf 11074117765)) (node (lf 3020251147) (lf 819749693805658152) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035209) (lf 1107970730551590934) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443662515) (lf 7674674279463350894614) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611119757) (lf 1144021519279570988) (lf 11611119757) (lf 11611119757)) (node (lf 93089501971846011145191444) (lf 7896107278036934131756) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 1130512370469748792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445881521099197104318) (lf 135255500439656) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7822230218758660702340) (lf 963880284506996808) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703129) (lf 7896107289032050409536) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114587351) (lf 1108013062084804712) (lf 17114587351) (lf 17114587351)) (node (lf 3211577) (lf 140749837107256) (lf 3211577) (lf 3211577))) (node (node (lf 157234323701774) (lf 7379562404179991855128) (lf 157234323701774) (lf 157234323701774)) (node (lf 140750441906360) (lf 1071941932861472780) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 1153052355618258952) (lf 7047274567) (lf 7047274567)) (lf 3178869))) (node (node (node (lf 4765048839) (lf 1008892084880957468) (lf 4765048839) (lf 4765048839)) (node (lf 103915460010125) (lf 900818886352863272) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472298791108) (lf 16846225512) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 69826975031351) (lf 127554355527716) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14026924173) (lf 864790088797028387) (lf 14026924173) (lf 14026924173)) (node (lf 9002857885867424759956) (lf 7084369475098456277038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 1130517868833275972) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3416479) (lf 828752497295687716) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879239) (lf 1144031964036055126) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466539) (lf 9371954913417183887446) (lf 1466539) (lf 1466539)) (node (lf 827459) (lf 6789077433839769534472) (lf 827459) (lf 827459)) (node (lf 3293509) (lf 1153052359644790852) (lf 3293509) (lf 3293509))) (node (node (lf 88253503491431971867082756) (lf 810733698323644444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490495621) (lf 936833944174329870) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 8560181040999756775438) (lf 15503777959) (lf 15503777959)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 819738699561877528) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 7379481341585722294300) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 1130511268542185492) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523735143) (lf 130851816718356) (lf 8523735143) (lf 8523735143))) (node (node (lf 13490004103) (lf 109964249595944) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664260774) (lf 1144031961552699432) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794705) (lf 1130534359360454692) (lf 794705) (lf 794705)) (node (lf 16577798329) (lf 17181376568) (lf 16577798329) (lf 16577798329))) (node (node (lf 15944596496389) (lf 900819985864613942) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669463) (lf 7084369478396991160372) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 1130533262130511942) (lf 1810635) (lf 1810635)) (node (lf 3391773) (lf 7674674288259443916838) (lf 3391773) (lf 3391773))) (node (node (lf 48932092846089) (lf 864774695634141208) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 137997836812296) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 8707601867903835865096) (lf 1990851) (lf 1990851)) (node (lf 3293529) (lf 1153052360450097232) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4630585349) (lf 1144021517937393688) (lf 4630585349) (lf 4630585349)) (node (lf 3825541157) (lf 8265006121918684200988) (lf 3825541157) (lf 3825541157)) (node (lf 48933703852041) (lf 1130504671606538262) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944145) (lf 10067050518) (lf 7449944145) (lf 7449944145))) (node (node (lf 24740957888517) (lf 878301994438541356) (lf 24740957888517) (lf 24740957888517)) (node (lf 12282405043) (lf 9371756731943835041836) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 1062940781927301158) (lf 64327403610181) (lf 64327403610181)) (node (lf 208914457788476) (lf 129756331606096) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 99516339658901) (lf 954868685058244672) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953542185) (lf 7896071254737473241142) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 140754334384208) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 7305793459875714990136) (lf 3162407) (lf 3162407))) (node (node (lf 1269907) (lf 7084333434206809341976) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 747682759690207244) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 8560172030501967134728) (lf 15638241477) (lf 15638241477)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 864776894858919964) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 963864884028997672) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747592) (lf 16845668388) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7852679253) (lf 1153022669743390742) (lf 7852679253) (lf 7852679253))) (node (node (lf 10537246853) (lf 864786796906020910) (lf 10537246853) (lf 10537246853)) (node (lf 101716973740197) (lf 8265096202707324796972) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587159) (lf 1044936279022436408) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304358772929) (lf 135255768875116) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3691192343) (lf 1144024264971190339) (lf 3691192343) (lf 3691192343)) (node (lf 864792845495992472) (lf 8265096213702441074752) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 193520556802136) (lf 1130537662727225452) (lf 193520556802136) (lf 193520556802136)) (node (lf 3522875) (lf 1153052358839484472) (lf 3522875) (lf 3522875))) (node (node (lf 157234323701774) (lf 9371810764144247308312) (lf 157234323701774) (lf 157234323701774)) (node (lf 680003) (lf 698139315632504846) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 140746884317196) (lf 7986798663) (lf 7986798663)) (lf 3277175))) (node (node (node (lf 13355786375) (lf 1144021518205829148) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674276) (lf 864791188308672552) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970471896088716) (lf 16846274670) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880279) (lf 135250937036836) (lf 16577880279) (lf 16577880279))) (node (node (lf 114358739894408) (lf 900818886352986164) (lf 114358739894408) (lf 114358739894408)) (node (lf 1499191) (lf 8264961095818015064110) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 1130531062973005892) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 8560172045895129923620) (lf 3547567) (lf 3547567))) (node (node (lf 819738705199775878) (lf 1144037459110920259) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056363) (lf 698140414741495816) (lf 2056363) (lf 2056363)) (node (lf 843811) (lf 1153003977105915912) (lf 843811) (lf 843811)) (node (lf 3260743) (lf 8781587036667273412678) (lf 3260743) (lf 3260743))) (node (node (lf 99517413499013) (lf 954848888546983964) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1044920335231418382) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1071934784022446094) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 900809545872900120) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 9371729701549977747484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874311) (lf 1130517865612050452) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735147) (lf 6125057704176870785044) (lf 8523735147) (lf 8523735147))) (node (node (lf 110511187370117) (lf 123151745089571) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959233624260750) (lf 7084333445201925619756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843409) (lf 828753601303609382) (lf 1843409) (lf 1843409)) (node (lf 17248886969) (lf 127556503011396) (lf 17248886969) (lf 17248886969))) (node (node (lf 46732801155093) (lf 954870335600754742) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 7822284277342989189172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 1107994370387132486) (lf 1827019) (lf 1827019)) (node (lf 3359007) (lf 1153022670817132582) (lf 3359007) (lf 3359007))) (node (node (lf 10330573028832560971784) (lf 1143997876691861528) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592311) (lf 1130534357481406472) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 7674593206973476683784) (lf 7315726437) (lf 7315726437)) (node (lf 3440987) (lf 1099008059235991640) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 774704902311346204) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 9371846795140289593372) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 1130517865746268182) (lf 114912455614661) (lf 114912455614661)) (node (lf 893033) (lf 17181098006) (lf 893033) (lf 893033))) (node (node (lf 11610988683) (lf 954857684640038947) (lf 11610988683) (lf 11610988683)) (node (lf 16308953267) (lf 8264961094718503436332) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 1098969578946330662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 210015244697662) (lf 15838576728) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 117110136316053) (lf 1008911880586788928) (lf 117110136316053) (lf 117110136316053)) (node (lf 11511025036863824265240) (lf 8265042165009354391606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305045) (lf 130852286480472) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 891813887195267128) (lf 3162411) (lf 3162411))) (node (node (lf 51129237020685) (lf 8264925054926368129048) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187619047702584) (lf 891797947766325260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 8560181037701221892104) (lf 15906676901) (lf 15906676901)) (lf 3178857))) (node (node (node (lf 1543577607) (lf 954852741669879836) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 819750793317302312) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 13154607172) (lf 1663115) (lf 1663115)) (node (lf 13724904574675183108148) (lf 140747555405846) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3154239499) (lf 1008901980485435427) (lf 3154239499) (lf 3154239499)) (node (lf 103916265447573) (lf 9371954890327439704108) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003799) (lf 1130537659237564472) (lf 65426781003799) (lf 65426781003799)) (node (lf 3187075) (lf 135256305746036) (lf 3187075) (lf 3187075))) (node (node (lf 5838659603) (lf 963886881576763476) (lf 5838659603) (lf 5838659603)) (node (lf 1548467) (lf 9371954901322555981888) (lf 1548467) (lf 1548467)) (node (lf 141302345474257) (lf 140753998405750) (lf 141302345474257) (lf 141302345474257)) (node (lf 3440961) (lf 1153030369411907652) (lf 3440961) (lf 3440961))) (node (node (lf 352291) (lf 7896161310237346398232) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 738675560569667598) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 114358739402766) (lf 16577798375) (lf 16577798375)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 95660598951971) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 900825483422728232) (lf 1433647) (lf 1433647)) (node (lf 7449747527) (lf 2097307) (lf 7449747527) (lf 7449747527)) (node (lf 17114783927) (lf 129753513033766) (lf 17114783927) (lf 17114783927))) (node (node (lf 13959790728) (lf 963869287243235380) (lf 13959790728) (lf 13959790728)) (node (lf 65424767508519) (lf 7896071250339426730030) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106505241) (lf 1098986071620747332) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 9076689887159191650340) (lf 3260681) (lf 3260681))) (node (node (lf 963870386017198214) (lf 6641530511643681980440) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575925) (lf 1130493675550572552) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 108860778528776) (lf 1892581) (lf 1892581)) (node (lf 3359055) (lf 8781695123058330501190) (lf 3359055) (lf 3359055))) (node (node (lf 1026919682631049378) (lf 6420241642551826022428) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5839052807) (lf 1130534357884059662) (lf 5839052807) (lf 5839052807)) (node (lf 16040960235) (lf 6124994653782087483412) (lf 16040960235) (lf 16040960235)) (lf 734172511369134104))))) (node (node (node (node (node (lf 155655) (lf 774702701744513048) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 7822194192156302082076) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575462789314) (lf 16845537300) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1941613) (lf 101165002326036) (lf 1941613) (lf 1941613))) (node (node (lf 9740061028098481635332) (lf 98960543219752) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 954873077803057192) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504262754050588742) (lf 891802896575283236) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 140204310192311) (lf 114361557975096) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161191059) (lf 1008905279020490804) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 9371846805035894243374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 936857584546742342) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244301) (lf 140748494929956) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 7895909108658213191704) (lf 48929945346069) (lf 48929945346069)) (node (lf 499765) (lf 882790748243132424) (lf 499765) (lf 499765)) (node (lf 1925351) (lf 130851011411976) (lf 1925351) (lf 1925351)) (node (lf 3359063) (lf 1062963868517204048) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 963859940656201752) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 9371756723147742019612) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852101) (lf 1130534358286712852) (lf 48933703852101) (lf 48933703852101)) (node (lf 1144045712696983726) (lf 140747421188116) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2885787659) (lf 783720896249823267) (lf 2885787659) (lf 2885787659)) (node (lf 532527) (lf 9371729710346070769708) (lf 532527) (lf 532527)) (node (lf 16309199059) (lf 1130512369261789222) (lf 16309199059) (lf 16309199059)) (node (lf 140753999036600) (lf 13288276038) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 86321931657363) (lf 1144014371850010678) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 8265042163909842763828) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 1044949473161969744) (lf 1728667) (lf 1728667)) (node (lf 3522847) (lf 1071947978161979430) (lf 3522847) (lf 3522847))) (node (node (lf 828746454143238280) (lf 7379472332187444281368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516151) (lf 140747891343368) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 7674674271766769500168) (lf 7315693637) (lf 7315693637)) (node (lf 3375457) (lf 1153052362329145452) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074084997) (lf 810737553593761820) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 9371954881531346681884) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 1071941933532561430) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986896979) (lf 1153011674626949142) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246853) (lf 1008900880973979692) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864357) (lf 8265006130714777223212) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 882806692436803640) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445881521099734106334) (lf 129757942218856) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6641530511650192507012) (lf 954873077803057219) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719513) (lf 9371909859828724056118) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810589) (lf 1071984265065775208) (lf 1810589) (lf 1810589)) (node (lf 3359031) (lf 1153035866164822072) (lf 3359031) (lf 3359031))) (node (node (lf 990895282651873428) (lf 8264952076524132401176) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 1044920335097200652) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 140746615881736) (lf 1892455) (lf 1892455)) (lf 3375473))) (node (node (node (lf 4764852231) (lf 963877533110681628) (lf 4764852231) (lf 4764852231)) (node (lf 7315234829) (lf 1008901980485435432) (lf 7315234829) (lf 7315234829)) (node (lf 15906513037) (lf 1269848) (lf 15906513037) (lf 15906513037)) (node (lf 16443416757) (lf 108862657576996) (lf 16443416757) (lf 16443416757))) (node (node (lf 11745222791) (lf 1144021519413788718) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 7896017207143898185774) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 891820488761327684) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293443) (lf 8781397866791225835556) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834835) (lf 1144030862041055299) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564843) (lf 9371909869724328706120) (lf 1564843) (lf 1564843)) (node (lf 140752589652176) (lf 666607517547266056) (lf 140752589652176) (lf 140752589652176)) (node (lf 3195205) (lf 1071964470836396100) (lf 3195205) (lf 3195205))) (node (node (lf 1466531) (lf 9371954879332323426328) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 1130511268139532302) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1153011674090078222) (lf 16040911015) (lf 16040911015)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810737553325326360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 6641611578635998052380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 828747553519894548) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 9932832788) (lf 15906676909) (lf 15906676909))) (node (node (lf 9740205152083657170950) (lf 107214597963816) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403384938639) (lf 963886874261880872) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1062939682415673380) (lf 1712209) (lf 1712209)) (node (lf 16577896633) (lf 130854232637496) (lf 16577896633) (lf 16577896633))) (node (node (lf 15944596496403) (lf 1144021519816441908) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015777091735) (lf 8265105211006091182126) (lf 105015777091735) (lf 105015777091735)) (node (lf 190221686292554) (lf 1044943975603830854) (lf 190221686292554) (lf 190221686292554)) (node (lf 3326231) (lf 1153051257985663012) (lf 3326231) (lf 3326231))) (node (node (lf 31337759285257) (lf 783709901133512728) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 936833943771676680) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 6789140484234552836104) (lf 1990891) (lf 1990891)) (node (lf 3178841) (lf 8781695128555888640080) (lf 3178841) (lf 3178841)))) (node (node (node (lf 872488965) (lf 1008913529116033048) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 7379562406379015110684) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 10403102742) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976937) (lf 107762206408726) (lf 7449976937) (lf 7449976937))) (node (node (lf 13624270987) (lf 810742495423397932) (lf 13624270987) (lf 13624270987)) (node (lf 532521) (lf 7822230229749414133804) (lf 532521) (lf 532521)) (node (lf 16309182611) (lf 137999850078246) (lf 16309182611) (lf 16309182611)) (node (lf 2056427) (lf 17181491270) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670547) (lf 900825489529700416) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558569) (lf 9371954894725486215220) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 1130534362313244752) (lf 1810525) (lf 1810525)) (node (lf 3260709) (lf 1153049059096592422) (lf 3260709) (lf 3260709))) (node (node (lf 101165338640520) (lf 9371720692151699734552) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575607) (lf 698140415009931276) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 7305793433487435923464) (lf 6778560549) (lf 6778560549)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 819740898585133084) (lf 13221601413) (lf 13221601413)) (node (lf 7181017131) (lf 864785690750451752) (lf 7181017131) (lf 7181017131)) (node (lf 1044949476249747652) (lf 1130538756467507222) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577880275) (lf 828744800714293270) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286285) (lf 810743601377476654) (lf 1286285) (lf 1286285)) (node (lf 93091568025198314593337380) (lf 8265042159511796252716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 1130517868027969592) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9408965512754617893054) (lf 17181769832) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7822230220957683957892) (lf 1008916274136809507) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 8265042170506912530496) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 1130538761970434152) (lf 1843297) (lf 1843297)) (node (lf 3277113) (lf 8707908139066776682552) (lf 3277113) (lf 3277113))) (node (node (lf 19193315342) (lf 7822284261949826400280) (lf 19193315342) (lf 19193315342)) (node (lf 565315) (lf 1130534357749841932) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1153055654153191432) (lf 7047274535) (lf 7047274535)) (lf 3195253))) (node (node (node (lf 9597689991) (lf 1008913529384468508) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 954862082686615592) (lf 130304812884133) (lf 130304812884133)) (node (lf 990906280788394124) (lf 15838961772) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13798732086116386390102) (lf 129753378816036) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14026924169) (lf 864790095440904244) (lf 14026924169) (lf 14026924169)) (node (lf 9002839869819446395028) (lf 7379517380278345973806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 107762542116932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3449251) (lf 8560118002699601379364) (lf 3449251) (lf 3449251))) (node (node (lf 118209782161559) (lf 1144031961552699459) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466523) (lf 698134917183275016) (lf 1466523) (lf 1466523)) (node (lf 827427) (lf 7305586267904576503816) (lf 827427) (lf 827427)) (node (lf 3342661) (lf 1153055658179723332) (lf 3342661) (lf 3342661))) (node (node (lf 88255274378863047984037892) (lf 819740897712603164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369674949) (lf 1130517865209397262) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 936826793724870670) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 878301993096364056) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 7822203199355556839452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 891797948303196180) (lf 57729259987013) (lf 57729259987013)) (node (lf 1040495) (lf 134150351650836) (lf 1040495) (lf 1040495))) (node (node (lf 110511187370119) (lf 116559171977256) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071952929991475342) (lf 1144037459110920232) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223433) (lf 1098968479434702884) (lf 6510223433) (lf 6510223433)) (node (lf 17248985321) (lf 108864805060676) (lf 17248985321) (lf 17248985321))) (node (node (lf 29139004497941) (lf 900827140072210486) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 7379517383576880857140) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 1071965573368102982) (lf 2056413) (lf 2056413)) (node (lf 3440925) (lf 8560118003799113007142) (lf 3440925) (lf 3440925))) (node (node (lf 10330428896601853558792) (lf 900803493189976088) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058205) (lf 1130531058946473992) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 9002749773083725561864) (lf 1990819) (lf 1990819)) (node (lf 3342681) (lf 1153055658985029712) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1409392645) (lf 89620666974236) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 9371810766343270563868) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874249) (lf 1130511268676403222) (lf 57729796874249) (lf 57729796874249)) (node (lf 909417) (lf 129752439291926) (lf 909417) (lf 909417))) (node (node (lf 1206988890263601156) (lf 864785690750451747) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12148170899) (lf 7084369473998944649260) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1130533259983028262) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711431637323710524) (lf 130855843250256) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 117108525703317) (lf 954868679756505152) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953542169) (lf 8265006136212335362102) (lf 35737953542169) (lf 35737953542169)) (node (lf 761941) (lf 127553751547992) (lf 761941) (lf 761941)) (node (lf 3211559) (lf 7674728341350577111096) (lf 3211559) (lf 3211559))) (node (node (lf 1269899) (lf 7379481339386699038744) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 828747552983023628) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 1153029265873731592) (lf 15638241445) (lf 15638241445)) (lf 3195235))) (node (node (node (lf 7231862348606289805445) (lf 878307490923020316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 1008900880973791272) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249731208) (lf 11141341222) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7852679221) (lf 1153029266813255702) (lf 7852679221) (lf 7852679221))) (node (node (lf 11610988677) (lf 900815587817930787) (lf 11610988677) (lf 11610988677)) (node (lf 101716973740181) (lf 9371900847131911159852) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 1130531062167699512) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248821441) (lf 17181802604) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838675991) (lf 1144024269602144328) (lf 5838675991) (lf 5838675991)) (node (lf 516147) (lf 9371900858127027437632) (lf 516147) (lf 516147)) (node (lf 193520556802128) (lf 1130537662861443182) (lf 193520556802128) (lf 193520556802128)) (node (lf 3350935) (lf 1153055657374416952) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 7822320290746845429784) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 698140415144149006) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 90169483231246) (lf 7986798631) (lf 7986798631)) (lf 3309943))) (node (node (node (lf 10134610055) (lf 94560953106467) (lf 10134610055) (lf 10134610055)) (node (lf 1062944631225090188) (lf 900819985864507432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472298741900) (lf 16375832692) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16577880247) (lf 17181212708) (lf 16577880247) (lf 16577880247))) (node (node (lf 114358739894408) (lf 900827139937992756) (lf 114358739894408) (lf 114358739894408)) (node (lf 31339772796967) (lf 9371765740242601426990) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603545) (lf 1062957274601717828) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 1153029267752779812) (lf 3383707) (lf 3383707))) (node (node (lf 963853893275631750) (lf 702645107438092312) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056347) (lf 10402988040) (lf 2056347) (lf 2056347)) (node (lf 876611) (lf 90169080578056) (lf 876611) (lf 876611)) (node (lf 3293511) (lf 1044943972181147718) (lf 3293511) (lf 3293511))) (node (node (lf 125906229502117) (lf 963856087935942684) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839069255) (lf 1130531059349127182) (lf 5839069255) (lf 5839069255)) (node (lf 15638257865) (lf 140747018534926) (lf 15638257865) (lf 15638257865)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 900803493190197272) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 7084360458003596869660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 85222083985428) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735087) (lf 6789149498030877360148) (lf 8523735087) (lf 8523735087))) (node (node (lf 13490135177) (lf 123151745310760) (lf 13490135177) (lf 13490135177)) (node (lf 4362461229) (lf 7379481350381815316524) (lf 4362461229) (lf 4362461229)) (node (lf 15101206729) (lf 1130504672680280102) (lf 15101206729) (lf 15101206729)) (node (lf 140753999134952) (lf 134153572876356) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 29139004465157) (lf 963870386754863158) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 7896071253637961613364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 1130538759688732742) (lf 2056415) (lf 2056415)) (node (lf 3408159) (lf 1153029267886997542) (lf 3408159) (lf 3408159))) (node (node (lf 84122774184073) (lf 6420241640352802766872) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 1098963530357309448) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349)) (node (lf 3473755) (lf 140753326932056) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 878296495806578716) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 8265096193911231774748) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 85222218203158) (lf 128106595147973) (lf 128106595147973)) (node (lf 893009) (lf 6789140491931134230550) (lf 893009) (lf 893009))) (node (node (lf 1155211) (lf 954857689941966892) (lf 1155211) (lf 1155211)) (node (lf 16308920467) (lf 9371765739143089799212) (lf 16308920467) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 1130537658029604902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 210015244632126) (lf 15972810840) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 99516339626117) (lf 1008911876090257472) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511056563710483300376) (lf 9371846809433940754486) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1843421) (lf 138004682096728) (lf 1843421) (lf 1843421)) (node (lf 3195179) (lf 1153030368606601272) (lf 3195179) (lf 3195179))) (node (node (lf 1279072875734867988) (lf 9371729699350954491928) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 141300197744825) (lf 1130512367516958732) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 1153030365385375752) (lf 16443547845) (lf 16443547845)) (lf 3211625))) (node (node (node (lf 2617319431) (lf 954848888547205148) (lf 2617319431) (lf 2617319431)) (node (lf 3020251149) (lf 864786790262095912) (lf 3020251149) (lf 3020251149)) (node (lf 15906463941) (lf 16845930564) (lf 15906463941) (lf 15906463941)) (node (lf 16443662549) (lf 8781695096670051434518) (lf 16443662549) (lf 16443662549))) (node (node (lf 122891) (lf 1008901984982138926) (lf 122891) (lf 122891)) (node (lf 134702859493557) (lf 6715425586424339398702) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 1107986673805738040) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 17181884534) (lf 3195139) (lf 3195139))) (node (node (lf 3691175943) (lf 1008922875703066708) (lf 3691175943) (lf 3691175943)) (node (lf 1548459) (lf 7896161336625625464904) (lf 1548459) (lf 1548459)) (node (lf 123709958095056) (lf 140754334695542) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506497) (lf 936856480538820676) (lf 3506497) (lf 3506497))) (node (node (lf 417827) (lf 8265096191712208519192) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 747682759824424974) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 130851414065166) (lf 15638257863) (lf 15638257863)) (lf 3375485))) (node (node (node (lf 13355901063) (lf 95668450738216) (lf 13355901063) (lf 13355901063)) (node (lf 3154436111) (lf 954868679756480552) (lf 3154436111) (lf 3154436111)) (node (lf 5436399631) (lf 2097403) (lf 5436399631) (lf 5436399631)) (node (lf 16577781975) (lf 130853024677926) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 963869282075697204) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 8265006131814288850990) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 1130537660042870852) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 1153030367264423972) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 6715317487938654404632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 747682759421771784) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 114358336749576) (lf 1925349) (lf 1925349)) (node (lf 3408207) (lf 1153051260267364422) (lf 3408207) (lf 3408207))) (node (node (lf 1026915284114751620) (lf 6641602571436743295004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 1107970730014720014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 6789077440436839301140) (lf 15906726091) (lf 15906726091)) (lf 702645109250031640))))) (node (node (node (node (node (lf 548871) (lf 774708756306296856) (lf 548871) (lf 548871)) (node (lf 30239321546759) (lf 7895981168451274506268) (lf 30239321546759) (lf 30239321546759)) (node (lf 963880284776317062) (lf 738675560972320788) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893035) (lf 107762072190996) (lf 893035) (lf 893035))) (node (node (lf 9740205143286557491204) (lf 107214463729704) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 963880277192015912) (lf 131403384971431) (lf 131403384971431)) (node (lf 1504246260973486094) (lf 1130512369127571492) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 9372058511608756486326) (lf 12348751928) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12013723795) (lf 1008913530995081268) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 7896161322331974303790) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438467608) (lf 1130517868967493702) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195157) (lf 8707908128071660404772) (lf 3195157) (lf 3195157))) (node (node (lf 31337759301641) (lf 8264843990133075312664) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 1130511267736879112) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 135249057988616) (lf 1990887) (lf 1990887)) (node (lf 3408215) (lf 1071971067906162768) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 963853888912908312) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 7084369465202851627036) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874309) (lf 1130537656821645332) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407344877742) (lf 8781695095570539806740) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5033271307) (lf 783720904101576748) (lf 5033271307) (lf 5033271307)) (node (lf 4362444841) (lf 6715425585324827770924) (lf 4362444841) (lf 4362444841)) (node (lf 14295916691) (lf 936839992360697894) (lf 14295916691) (lf 14295916691)) (node (lf 140753864818872) (lf 127556637229126) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 99516071190675) (lf 1144014369366499382) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 9371846808334429126708) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 1130531063778312272) (lf 2056395) (lf 2056395)) (node (lf 3178789) (lf 1107976775717814310) (lf 3178789) (lf 3178789))) (node (node (lf 84122707067016) (lf 7822194189957278826520) (lf 84122707067016) (lf 84122707067016)) (node (lf 8523341879) (lf 140754333794312) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 828737104132898824) (lf 7315693605) (lf 7315693605)) (node (lf 3408225) (lf 1153055660864077932) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221568645) (lf 810733699330375708) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 783720896249823272) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 1098963531296833558) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577896691) (lf 8781397859094644441110) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 1008913530458210348) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864341) (lf 9371810775139363586092) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 1130511270958104632) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445881521099734106302) (lf 130857453863016) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7822122132367603810436) (lf 954873085252239432) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526455) (lf 9371954895824997842998) (lf 12953526455) (lf 12953526455)) (node (lf 15101321431) (lf 1130534363923857512) (lf 15101321431) (lf 15101321431)) (node (lf 3424567) (lf 1062950674377670712) (lf 3424567) (lf 3424567))) (node (node (lf 990895282651873420) (lf 9371756720948718764056) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922748) (lf 1130531059214909452) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 8707908112678497615880) (lf 7449944167) (lf 7449944167)) (lf 3457393))) (node (node (node (lf 2617434119) (lf 1008892084880695324) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 1144009971319816232) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611397) (lf 2056280) (lf 15906611397) (lf 15906611397)) (node (lf 1103514964915290292) (lf 114360215797796) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 95667109314694) (lf 819754099167117364) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 8264952088618760306734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917328870719638) (lf 1130512371275055172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326211) (lf 9002758795676143108132) (lf 3326211) (lf 3326211))) (node (node (lf 118207768879251) (lf 1144030866671910996) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564827) (lf 9371954905720602493000) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 1153002877594271752) (lf 843877) (lf 843877)) (node (lf 3227973) (lf 140750642413636) (lf 3227973) (lf 3227973))) (node (node (lf 1351717) (lf 774704900767809564) (lf 1351717) (lf 1351717)) (node (lf 14295834821) (lf 891797947900542990) (lf 14295834821) (lf 14295834821)) (node (lf 16577781959) (lf 7674737325460087685134) (lf 16577781959) (lf 16577781959)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 878300893584719896) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 6715398554930970476572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 1130504671472320532) (lf 1646665) (lf 1646665)) (node (lf 130307833233580) (lf 127553281785876) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9740205152083657170948) (lf 105564055535656) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131404458745999) (lf 1008922871206674472) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223433) (lf 1130533259848810532) (lf 6510223433) (lf 6510223433)) (node (lf 17249001705) (lf 134152767569976) (lf 17249001705) (lf 17249001705))) (node (node (lf 29138736029715) (lf 864791188510081078) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107859607) (lf 9371909855430677545006) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 1130531063107223622) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 1153052357497307172) (lf 3424537) (lf 3424537))) (node (node (lf 48929945329673) (lf 810731499300388888) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 1130517864806744072) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 738665111585325064) (lf 1925315) (lf 1925315)) (node (lf 3211609) (lf 8781713142954398154832) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1409359877) (lf 1144003925751349272) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 7822284264148849655836) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 738675561106538518) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976913) (lf 108861718052886) (lf 7449976913) (lf 7449976913))) (node (node (lf 7453250302387237781643) (lf 878300894926897196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 7896017206044386557996) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1044926383417786406) (lf 1744981) (lf 1744981)) (node (lf 208914994790460) (lf 13959364688) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117110136283283) (lf 900825483422752832) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558553) (lf 7379562420672666271798) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321749) (lf 1130537660848177232) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 1153051258119880742) (lf 3309861) (lf 3309861))) (node (node (lf 101165338624136) (lf 6641611576436974796824) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953575599) (lf 10403020812) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 7674728314962298044424) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 878301993364799516) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 900814488306286632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 140747891458070) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224480056519836713138) (lf 8560117995003019984918) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1417357) (lf 819750800632234030) (lf 1417357) (lf 1417357)) (node (lf 93091568025198314593337364) (lf 9371846803936382615596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 101165472350264) (lf 1761367) (lf 1761367)) (node (lf 17249067233) (lf 130857722298476) (lf 17249067233) (lf 17249067233))) (node (node (lf 7822230220957885309060) (lf 1008916274136809539) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 9371846814931498893376) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401323098192) (lf 140754334580840) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359035) (lf 8781695115361749106744) (lf 3359035) (lf 3359035))) (node (node (lf 19193643030) (lf 7896071238244798824472) (lf 19193643030) (lf 19193643030)) (node (lf 581699) (lf 1107970729880502284) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 135249326424076) (lf 7449927751) (lf 7449927751)) (lf 3162487))) (node (node (node (lf 10134560903) (lf 1144003926019784732) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 1008905279020367912) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963874826322060) (lf 16846258284) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13798700558169410289718) (lf 130852890460196) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14026907785) (lf 878307492533633076) (lf 14026907785) (lf 14026907785)) (node (lf 9002857884217955877012) (lf 7822239238048180518958) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 138001863344196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 8707691955289546227748) (lf 3482023) (lf 3482023))) (node (node (lf 118209782145171) (lf 1144031966183538774) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 698136016694919176) (lf 2056371) (lf 2056371)) (node (lf 942183) (lf 7674521149379438624776) (lf 942183) (lf 942183)) (node (lf 3162439) (lf 936857580050448454) (lf 3162439) (lf 3162439))) (node (node (lf 88255274414891845003001860) (lf 864776894657396764) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14295801989) (lf 85221681332238) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 8560226076996030562318) (lf 1908841) (lf 1908841)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 864780748853870616) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 7895990175650529263644) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 1130512368053829652) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735087) (lf 135249863294996) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268778629) (lf 116561319460904) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176664260750) (lf 6641611587432091074604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206729) (lf 1130537657895387172) (lf 15101206729) (lf 15101206729)) (node (lf 17248985273) (lf 114362363281476) (lf 17248985273) (lf 17248985273))) (node (node (lf 46731190542357) (lf 954863187500105782) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 8264961099116549947444) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 1130534361642156102) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 8707691956389057855526) (lf 3490077) (lf 3490077))) (node (node (lf 10330573028832560988180) (lf 963853888912687128) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12684992669) (lf 1130533257969762312) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 1153011673687425032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359067) (lf 1062977062656868440) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 107212853018652) (lf 2483134469) (lf 2483134469)) (node (lf 7046766629) (lf 7896107269240841109532) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745161) (lf 891797948437413910) (lf 57730333745161) (lf 57730333745161)) (node (lf 909393) (lf 130851950936086) (lf 909393) (lf 909393))) (node (node (lf 1206988891270258692) (lf 864785697394393132) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16308936883) (lf 7822239236948668891180) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 1071947981182058534) (lf 64327403610133) (lf 64327403610133)) (node (lf 2089087) (lf 135253889826896) (lf 2089087) (lf 2089087))) (node (node (lf 99516071190661) (lf 954870336271843392) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638497305) (lf 9371810780636921724982) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820701) (lf 138004279394392) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 1153029269094957112) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 7822203197156533583896) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 882790748511567884) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 7674737322161552801800) (lf 16443613413) (lf 16443613413)) (lf 3309923))) (node (node (node (lf 1105927) (lf 900805692213452828) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 1144008871808172072) (lf 11745452171) (lf 11745452171)) (node (lf 876619) (lf 16845684774) (lf 876619) (lf 876619)) (node (lf 7852564533) (lf 891795195497594902) (lf 7852564533) (lf 7852564533))) (node (node (lf 11611119757) (lf 900815593925050414) (lf 11611119757) (lf 11611119757)) (node (lf 99517816152213) (lf 8265105209906579554348) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1071957876786708536) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304291655872) (lf 135255903092846) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 47832447000599) (lf 963886879429279828) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371881738282) (lf 8265105220901695832128) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 193520556769360) (lf 1108016360619688046) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375425) (lf 7674737355146901635140) (lf 3375425) (lf 3375425))) (node (node (lf 303139) (lf 8265042148516679974936) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 10403037198) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 91268994875406) (lf 6912794663) (lf 6912794663)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 94568939094056) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674252) (lf 963870381587218472) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436432455) (lf 16510050422) (lf 5436432455) (lf 5436432455)) (node (lf 17114783975) (lf 101166210285606) (lf 17114783975) (lf 17114783975))) (node (node (lf 13959807116) (lf 954862087988478004) (lf 13959807116) (lf 13959807116)) (node (lf 31339772796951) (lf 7379562416274619760686) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348809) (lf 1071964473856475204) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 891802892078989348) (lf 3178761) (lf 3178761))) (node (node (lf 963870386017198226) (lf 6346382606463792283672) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9224227824150015983770) (lf 16845438984) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942147) (lf 91268592222216) (lf 942147) (lf 942147)) (node (lf 3342663) (lf 1071965570348023878) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565637) (lf 1008892084880736284) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528711) (lf 1062934733740933134) (lf 4899528711) (lf 4899528711)) (node (lf 15638241481) (lf 82473304375316) (lf 15638241481) (lf 15638241481)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 954852741401444376) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 7379508363183486566428) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745223) (lf 1044920335634071572) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773485231) (lf 1153022669609173012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 900803497552822404) (lf 123158389325864) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 385069) (lf 7822203208151649861676) (lf 385069) (lf 385069)) (node (lf 5839167571) (lf 882796796832153638) (lf 5839167571) (lf 5839167571)) (node (lf 1153056760913526968) (lf 135253084520516) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 46731190509573) (lf 963877534855512118) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076626847213796245654) (lf 8265006135112823734324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 140754334302278) (lf 1826971) (lf 1826971)) (node (lf 3440927) (lf 1153030367398641702) (lf 3440927) (lf 3440927))) (node (node (lf 101715094462613) (lf 6641602569237720039448) (lf 101715094462613) (lf 101715094462613)) (node (lf 532543) (lf 1130537656016338952) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 8707610875103090622472) (lf 7047258181) (lf 7047258181)) (node (lf 3490139) (lf 140753461166168) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 783715955829489692) (lf 4630814725) (lf 4630814725)) (node (lf 3825541129) (lf 9371900838335818137628) (lf 3825541129) (lf 3825541129)) (node (lf 110514274869385) (lf 137998776336406) (lf 110514274869385) (lf 110514274869385)) (node (lf 860241) (lf 7305649325995941199894) (lf 860241) (lf 860241))) (node (node (lf 95118293049483) (lf 963864884029186092) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 7379562415175108132908) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 1107976778201088038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1720444884563640382) (lf 16375513176) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117108525670533) (lf 1008913531800387648) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 8265096208204882935862) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 135250333057112) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 936849883469054008) (lf 3375413) (lf 3375413))) (node (node (lf 1279072875734867980) (lf 7084360455804573614104) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 141300197728441) (lf 936833944040112140) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 936823495189987336) (lf 16443547813) (lf 16443547813)) (lf 3260777))) (node (node (node (lf 4764803079) (lf 954870333855924252) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 900815587817930792) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832771269) (lf 13288824902) (lf 14832771269) (lf 14832771269)) (node (lf 16443662517) (lf 1153051257046138902) (lf 16443662517) (lf 16443662517))) (node (node (lf 122887) (lf 1008901980485607470) (lf 122887) (lf 122887)) (node (lf 101716973625493) (lf 7084360467899201519662) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788998) (lf 1130538758749208632) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3219847) (lf 6789149506826970382372) (lf 3219847) (lf 3219847))) (node (node (lf 5838659591) (lf 1008922871206674499) (lf 5838659591) (lf 5838659591)) (node (lf 1548443) (lf 8265096218100487585864) (lf 1548443) (lf 1548443)) (node (lf 140752589668572) (lf 5534689829625983565832) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522881) (lf 8560226106682844512324) (lf 3522881) (lf 3522881))) (node (node (lf 1351843) (lf 9371900836136794882072) (lf 1351843) (lf 1351843)) (node (lf 11953940565910847266882) (lf 1130494775464869902) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257831) (lf 135249460641806) (lf 15638257831) (lf 15638257831)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 107214061027368) (lf 13356032135) (lf 13356032135)) (node (lf 7449468967) (lf 963875879145439272) (lf 7449468967) (lf 7449468967)) (node (lf 7449747471) (lf 747687708499165220) (lf 7449747471) (lf 7449747471)) (node (lf 16577781943) (lf 135251071254566) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 963877534721294388) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 9371810776238875213870) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332377) (lf 1107993270875504708) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 1044925280483475492) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 7084252369413516525592) (lf 1253401) (lf 1253401)) (node (lf 532541) (lf 1130494775062216712) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 9127526408) (lf 1990885) (lf 1990885)) (node (lf 3457359) (lf 1153052359779008582) (lf 3457359) (lf 3457359))) (node (node (lf 1026919682161262724) (lf 6715389547731715719196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023060679) (lf 1130538755930636302) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 675621313871790100) (lf 15906726059) (lf 15906726059)) (lf 878287699444989976))))))
set_option maxRecDepth 524288 in
private def p30139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441c881808d83b20232892c2e30291448e2c4858b005144861e7830121ee443c881d1030ee9447e0b681aca23b17ec311911b8ce2165a88cc05f220d430621e85f88f6b1f6c3da85788f9f078410d47cb8f96023e3ec87ce811b17548604001811a000404751178622086a88ac5fb0c4d444e389871ca15b42b43b2511180664292887c1d90bae0832886c5df20e1442e13e820aa21309ec0735107879e174c26a83fca20b1f042f951038f461ce2880c51b08d5166e2cd85f2a1ff42743dd50fd84fe082a852c3cd0b5212cc1f144ed87ae10fc85244eb89d61464276504980fe412287dc4a309d143e625a83e28b7b0f542de50ed860243b287bc5d309ba0ff287ad0d300be1f04879c08b0dfb1e8c37e432180de027a18fc31f06c60c82876c1d921d943c613d8628a1df004c0078172a1db1734033820c880b0f5c20242f180f21022176c2f106b60bb2875c3ab21d31aec873cfc1039d439629d90e38a8e1572811c07f2045438609a8543098d437e24b90d4a1bb145428783b50d9105ee0bd8e05031e3a1a0bdc18d032638320bbc17b003605da837c67b20dd436e0ef804b03f1436686c8e0d1d0e060c71950d9a1b238140c58df6a1b306440c28e2aa1af04040a250d58a761572869c5cb0be543462e08200a19f0ecc18c50cd820205d2312c57b0afa1892133c5b9201907b60eb803704ce07b2865c1010295428e1ab90a30fb9432636a85628acb0ebc81c45638aca143c2b147538fee0d5c3b08752a18f1fc43a3c7d70e8d071e0d881c6894b129432750c58ee21f363ed87cc8d831b0431150c383c6094c01450c185f6083285fc3af078142f613d8626a1770f3c03583fca1730acc1bb50b786be0dc413850b583c217942cb50b38c561bda858c5e500e20862857c0890e531ca4856c7db0df142ae31587baa15302243b7c76f0fb21bda853c25105211e0e3eb8782a14b011c1f8464d8b2e1aac326852aa1471fb43a747df83ae406c0f846eb8fbe1bac850c7a70aa50f861e683e0a13f1c9c84ec7d90edd426e84d8e79043e39aa84dc2370456398284cc5170a5211b284bc2fb14e942560eb81eca1270f342cf842707c14246382872aa11f167c21585f28e670cec39987d90e9142360808146a11715041f3846ca1131aa42a586850d91421e1d28153039d42161d480e103a1420e3d687af0eb941fe2a4907ea10314bc27e854ea0ff1aa436983b10d951b7e376871e829f154c25b81bc82930524009814e8797077c02285bf05c207fa1e4c3cb06b20f2236ec00d0dbe1b72206c07d081941f62aa907b8d7a41e67df87a48e1f1f5c387440d87ae138c2f3840ca0ef0edc36650758b6a17e2838c1e120e141ce0f085eb043141c6187821aa0df0ed4363506d83c2177c10c506b85760dda834c6650d45419e159831aa0cb41743a54791804205d2371c6e30f221412366c6a90d991d363e1874c842b078410a506387aa077c0298028a0c3128c2955013887a4162002c0050002404a383c7db0e0d417e5fd8bf90a551dae3d1876aa027048c8098504a0bb1f6c394505b888241662ee905493ab12d44ea410382060dda398c04f05ca052a374c6e90e6102be0da80aea0af1f0c3c8440787ae101a82ac3d7081140fe0f0903ea0930f5c824503f8436177c2f584508e3740fc38d50538c220a5a828c487209f1bbc390504d8f4a15527eac02102e51dfe7ea877ea09717ec31150498bd61022823c5e9043508760f0821ca08b04040b95043892e1572820c39703891dee3bd903f8fda1e9281ec13f025a00a281dc129027200a281cc251052d07162a181c4a06f1504262503587ae1032819c7890aa940c61eb85eb0819407e0d8901ea05f07842f5821ca05b0e441e3502b8a7a125c23647d18ece1c163e88704a03b06c480e50298fda1dea384c7c30e11409e29e846ca027404c38350258fb61d92811c5eb04351e163f68784a0431c4c3d346ef8dde1dfa3c4cfcf0f4d1bb63768788a03f151480ec391038d406e3b587a30e5d40661c78ff0a02f141480ac76520271f6c3c750118a8a1c5a363c6a90d8d403e3b287db0f7940362fd860ea0171d0c3eb87e2a013094414950078b0e163431150058af615f431150038de21f9a800c0b11fff18147f847eb8fd61fb43e24ffd82860fbc26647c78dde1f1a7f1c3871fc53fee7df87dc8d73185435c4ff9871e0f027fbc34b1f713fd60f181e506ed3fce1d086151fdf3fbc1dd4ff184a209da7f7cfb50d793fb639987d90ec53fae7ed83ba8e771d64389c7e10e251b6e36d873b049d1d063f087409fd30f641ed852a9fcf042c32884c69fcb0f5c2f1807d08113f8e29c86090d653f861598fdf84a20e4c1bb4fdd8a7206f27edcfcf0eb13f661ca81331f613f5e0e381c3072a052a3afc5390d6116f62de83f08c571f6439946298c52161431546f38de61d7a3d9c6db0f6615e27eac7c90fe53f4e08080289fa3128c2634fcf8fc21f7a7e6c7571f971fb438d4fc98c2a3f1e1d58fc58d7a3f0e0e88fc18fea1c8e3d787229f7f1fb43f54fbd816209da7ddc35b06351bd63f587f30dea1bbc3ee877f0d66142c2444fb9871a0f027dbc39304e53ed63f587ed0ead1c5e0d880d7072e071a378c6f10e2d3ece2498554838b06c409a81c49f6306c40e24faf8a660df40de4fad873e073a7d5c45908d5) (ReplayFast.packedGroup 6 0x17748f751f78b5607ba8fac5ad07c1180e22c8602a3e70acc18e5065a0ca0cea396c72d024547c604490b3041547be22082f0a3db177c1a18216a3d717742fc51e980f64702135c2d904d5479e038809ea3cb1b648f1c7010169478601b82612129477e01e82c303dd477603382f90419476e2df81fea35f46bc3de51d985660ecc18e51d78a1e13a28eac57b20a9474e1c98ff0a3a3033c23751cf82ce04228e6c06f0342027a8e5c04500e247028e4c5b503f9471e28c855c8dd300fc2d691c505861db437481eea38b12d41f151c38cca1322135c26b03f147062ef85b5237f1f3c10c81ff1fc207f28dec5c103fd46ee1c783c123730d9413b47538ea61afa8dbc5c103f946d60c291b3a2aa135c371c6e30ee546c602281f8a27300f41e680ff0fa644e28d7d05d03dd46b603987d48e5b1c243964a77864a0c7c17c8a76a35704cc8d4c395234f15147d85165807e0f8c0f784af22c911d62e68231041511be237851308e93c0e14685e504391f5e14687d69c87390c26b8f02a2ab01a48aa51a58c864294337879b0ed1468e1a283c0a3430eb41e1519f8aa61b843d344a5857612928c6c2590b2d3bee08480289c7f3bec71f517d844e440a732c665098537862ec91148fa31694051803904ca02d43e883e09bab37548c6917d1bc21114732512b876a0dda6f0cde11ba9378e3898fae9bc344ac0398e67233e3784319919b1bc5449e0339126a33f01cc733847f206a178c737519d85c6130a8cdc5e3206946662cf85f2a32f14f423551958f76434a8c9d0250f7a423a8c8c12f0211463e2ce85f2a12700e4849518d88fa399a8c5c5a907c52ce60aa8153167146264ca8155150d461e13e820aa30b1d34006518387223ec28bed17d1ba93c0e26e8f029c87390426a8e428fb31f64776822b1dbd4606262852108d945fe28d855c9df7135c26c8efaa2fb45e4895d12b1ccd45ee26085bca2f301cc20347c980e61f228bbc5df0bf145d622d80aea2d71b9439c51538b5e17e28a7c06304fa17341054f098c7e18dc7844fbb9f760f0a895c47d1cc944861d9831aa21717642fc86cf200943de05c8028a1eb3f3c7f14ffd8daa0f227ebc5d920951fb617986868fc311f423d8de28fb71524367853d0ac11f6612082271dc11f5e2f282188fa71c24006440b8bd6102a3e4c5dd08151f0e0c2912a829f14cc0a7470d830a1c323dcc42321e91ede0d88fd6811b1734046473380ba1cca3d7c41f229d1eb602c91528f470174885456d80ce15b23d0c06b22411e7e1e790f68f3b15047fe41f183ae07c20f5c1d703d507be0eb81ee87bf0f341ef43e5879a0f92107c1d9041d08260ec820887fb0f3c1fe420b83b2082a3b0c42b22d51c963b087248e331d8438c473d8f5e1cf23aac7af0f591b9e3aa86e68dff1d5437f46e58f461b923bac7a30ee91de63e487788e871f5c3a146e18fc21b821abc7e106ad1d463f687508e8b1fb43a2479b8f861f4a127c7db049d1c0e3ed87028db31f6436c45798f7215e23ccc7b70af114363d0850c8f2f1e6c28647818f3a14323a8c7970a191cf63cf850c8dc31e6428644a18f0212821abc75106ad093e39e824e801b1b8400646d98db20032372c6e500191b9e373800c8b1b16343075135836244d2887c06b221d4466210911885e30f5c17850d183be4342252c6ab094907b62d381eca2e70ebc7fc507180f641c28b8c5df20e904260d981088c9f1aac32746c58d521b12364c6a90d911b2e35486ca8433078410c421783c2085a0e0c1b10381070e0d881c2839306c40e4420183be08020ffc1df03fd07ee0ef81fa83fb077c0fe46038d5a180a205c3d7081507e60ef81f88ebf0e2c3af504780f6411a271c5e709c5443603d910ca1130ed4844502f80fe40ba807c0290b12086213cc42b201d09d613a835d04f145be08581a8a2db10fc82a5015a14a405428450f9885643e28b5c03d21f145a603990b18bc641527f0c3b31fc1086e03881e121621794143828b0435459e2f28622a2cb0afc0a5516380e2445a893c22f224d458628884e48437086c8afc30906ed41de2a59076a01f00f4847900f21f10236117808d215742ac2f9504783c20c5c823515d83c20c442f48216a22f078488b515b857e048a87cc3cd0b3e43e28aac3cf22a9456603f903087c70f341f1420d83b20832893c1d90b9a449a811c1e12045455e017818f0115455626b83fca1fb076487e5023861e408a8a9c5cd2215454603c9034a29f167486951178bd2445a360c5fb0d814536856808aa29716cc2fc513d834644f28a4d0b30109451e2ee840f20a9138e1eb807d09c6102a8a2c541098d450e2ee840987ae01cc20451418bb217e2399c22d05f61ccc046513f8042039a89ec043013d44ee2a485608e9f1fb43a78356a27303fc0c284b5007a048a885c1d90452442a2b4c3cd032215a23eac3d70bba1114204479383c2408a3b2c681063d13360ce809e8993132428884cc8ad312d401e85050f1e1e4c3ed87a30eca1f541f185690cdd440e03591028f2b0e3c138470d81fe12d40b185050e1a1d543ca51378d0213aa1f8c3d507e144d62a181c2a26715f431351318a42146c272512f86d60a42896c35d052144ae01e84b501fe0f8c0b187630e171f64385512985fa19ba2b6c56d0ace449e17c820c85ab0b6c16a8376a207)) (q (ReplayFast.packedGroup 6 0xc051923f010a103c34a86991a8210840c98cc924662f829afd35f1a0a10cc684535f883a10846904d038d2a340a64cc69b19314d761f090ad0111452e9ab935d0bb214a428b863d1cce11cc24c914aa6bb14a40d98517036a418c239535b836a48da64acc990d2a32529acc65f05d54d5e3188c70a01f07848075355a6aa0a0413e8cb6a6ab14a428f85170a4a2f7413f905ea6a706d4073534d993e09f45f14bf7836606d49a64bc997920d7c1b88277036606d45fb826304ca4d345d85351836a039c13d91f0a69f42cc044534d83fa077c2c0802897ef2fdc28b934b8a5211ca9a4c37d22130e7c1dd4bf786be0dc413b9349036606d41ea906300522fdc43b8cb3991a1124659821f046a2df2659cc7f04522de2646cc8d046e08ac63f4c8d9916087c6574bf786be0dc413b81b503660f540149349191a32cc5fb4d118cf21392659c58b0b0608dc10f85f9195d32360da81b320c631425fbc1b503660f5443b802897930d7c1b88277269206cc0da8bc919662fdc01481df191a098410f887699eb1a543644bf786be0dc413b934919662f240da83d507ae33d468880390bae01ac8848c8d04c216b410f909517ee1c9a884c58103f92fde3159187041644245fb53498a5206cc28b81b503c200a41ea8472a68f017c2e5859f220a02229a2c15503991b8e26a86e3220d48762f5807f24394d0e2dc85b709854d0635686010a554cfe0f181e10521470e29992808287050c8e1420185ca080299ec3d507b211aa99dc455089e4ce62ee9034a66f1bbc3c55335a042154a999c0d303914cc6290851b09d14cbe0e8932d8e36154a995c0d901ed4ca624f84f5097d4bde1d592f6a64f02440d7532582660bb26c9cd931e0e08c477142018b7e0802991c3b7053319e42a586c8852b0a641b28294a26b04d489a52ff872a4bfa990c73d0fce4b5298fd2e5169d4b0696086b2a60f1a14983531d826a1312365c5490d9e0edc365531b8a7e3f6298cc0cd03853ed67da92cca61b0ec4369930ca62f0ebc14953158bd2085a989c3b107814c462558108a5cf0d4497352f9875619ac97c530f8a7e1b4c981530d871a0d2c1e2530b80ee085296fd2df0fc54c2630b9304a60f05b418e530587561af2981c5490abd4c0624d85628deb185437a52ff8266070294cc10b25314bf61d78ff6a5f70c3c03d9044a5f3058435f92f79f82074a89dc6d32275414e06c9052a5970eac96552f5869a0f12979c07b04294bc62dd81faa5df14ec93752ed9fc64bae3ee8fbf25d30e9c95452e787220f1280fc0cd203d4b962a486cf0abd4b8e249854ea5c3151c2b052cb8d664b2c3ee52df8f0612fa96ec09701f54b6e328875ea5b30e8435d51a3875a468a96bc3511ff94b561c286590d614b4e1cb80cb03820494098809121864a9a968c7dd1f7e4b32964c49b0a7a1572063c0c725914b3e12883b7052d4b361d592a8a5973efc95452c9817600a2963c45b08e24b1623692c38b720fc2960c73d0fcd4afe3348151063d4af615892b6a5771be404352b98cd60c14863d0c70d754ade32c82cea56b04ec26347eb8fd61902167c385059e1ac2959c7470e3d4ac603b8296a4c30e5c93052af8a921572956c4a702114aae10880e505214aa630a86bca4c314fc93052a78196070413b827102624a8a952c271254716ec0ff52a187621b441c7835107894a7e1c585390c0a1aca94ec13305d54a6e1c79274a53319441755297a2fe11c294ac10b05d94a4e09d82eaa5230d441e446f58dea1af2947c06d01cd4a363f387550a9d4a2e07b80fb04e201b4933528981c2074a827c3b10da20f1a244d04f09114a1e1d6834707814a1633582b10ea54a0e1d6834707893f0e1d58fc30d751dfe3bf8484a50304540de500ba22606f2167d00b059d49fe35e877f091149f61b58272a4f705047d852798e7a1fd293bc783097549d61d783c6a4e70ebc14b52718cd61aea936c6d524d949be2a3855ea4db14ec2af526ba00a4502934c5df042d499e022809ea4cb179c20452638b7e07ea930c0cb038d3ee61d6833f1f71497e02781f8a4bb0d1c7fe525b82a219a418e52598b6a07ea92bc3ad068a0f1292ac05d0842175c045876f07f9494e2d691e0a4a306748665017832212d401e901707c5493e2da924d808a07f2925c7c9088a05b404f47c9888a1f22860c5b3218141968fb82c520c949260c691df248f1ca40005245807e47dc80d90a49fa701d47e95243820a00a2920c5d7041548fe85791e09e0701dc781523d82c2443a89fc27b00ea44fc0be523b8156039a91cc031215e485291bc28d01cd48d62a486c8a46701e485852318bb241d28a6c03303264534852518b8972462a917c4cf02f91f5e03b87d6a45b17342f9522b81460824914c1590db942f685e820aa44f00bc21691c4a44b012c0fe41eb858607aa905c5c12415488e11a85ab05920214910c72903dd47fe02791fea2cb16b48b2521f801e07fa90ec5c100a646fa90dc2191fc21f3a90cc04f0b7e0b940ff52178f0e137a90ac5a123c1484e1d68ff6a42300cc045520f805a483602c8088a417014c1f8472d8e5a07ba882c6fd220948260c98000a40f16b48e2520580a647028bdc05122f5480e2d591e0a1fb174487e520184c202d28ffc5b523fb0b7c0ff51fb80fe404a8fcc5d10f4547de16291f6a3df) (ReplayFast.packedGroup 6 0x308e1308c8297a711f45f14ba188fa2ea25cec1b50366418c84c4879836606d443b887900512e66311869b0d912e462d7900c9713324466b91ff18452e160f08b7096fb2df467684291a412df6216843319d12dc62d7836d0a4a17ec2cb86990d26193a001c00301f52dbe04490b321f92db602e914921f921fe000818f19551dde2ee90c083e710b469a4003800607cc6344569847e334a0f9ccdd03ce0dc41af85af189e09c40f98b6d0eee48e45c48b990b9e06d40d99063170a00e41b8836709062e445b7935305261f3c1798569188e2e822b4c5f9081e13548d28b9d0d3248645c0856916e11dde5cc81b50366418c1b883670bbe17742ed912316fa0a4c027827f16e22e845c48b850a3e145c2928b9109ca131425a84d5160d07ce3bb837119ba0d9c14b81b503660d7c627827120c631d4294851f0a2e14940f985c50bbe17742ed935526d61b34114905b14ce185482f41f3a42a1ddc1b88cdd06ce0a5c0da81b306be313c138906318ea077c0f385af0362145c292923904324d5443f802903e6013c262936b045201744f48a590112298437b81210c56308c8fc8bd290ff4d5443f936f84524dae65b8ca326cf120c5ee5365a1063eca91cc4410bf148560da81b306be0dc4627827120c6079c2d7840f23d607ba3bbc35f06e2313c1388cdd06ce1ddc2079171207f0a4c9a94c75805a00cc5db4777a3de06d40d9835f06e2313c138906319ba316c62f803300be40fc91c87710eee409437f8089047e316434c91ff242a31d291ccc7123de317c2e781b30622133c0ba8c2d09ae319281fd1ef18be017c0da81b320c6316c019837106ce05fc04386f9204a039c1499171207e31941a49111035e486463a5237896a1b8a90ad18b22223072892c235047e320282dc0590f461ce437e905b03de0222627c1e70b5e183c2c28c4ea123424405a4f03852e086266ec1e70bf633748118f02a15300c40168bb0a04716bc3074f03800631a2100c04f040133760018cdd18d1355e02f90a9223133862ec862299bb17640f3835f06e209c42dd8c4f893217e2623c68f174907be0f78417085a34220f7cce5084233b2001c1e7000607bc6238461081e42c46278cbb886e10bc6764c4f971210545c24c478006311c5c684311721311e0018b73886e10d469041ef8006311c21b8b72800707bc0018b738c6a34ea341c05917dd07be0f3800316e6313c65d8683036a06cc8318ced0b3e077c12185ef1a120f5c2f190b100521b040f7804f1a7e333c60e85c9031a441400046838bf616ec0ef851f06ce34241eb85e30b2e40d431186830d9132ee0018c4f036a06cc8318ced16e6000c5e08243005a4d1a627c00317822dcc0018c89048648e431a805d00b234ec655935b17dd311e31a8b9896e7000c5c845c78bc21b02171c2372429000e0d981b505c6000c5b68b8520c62de411b92150c6a41745cc87bd036a06cc8318b79046e1684869863f1712171c5c640038006316a0f7c1e70b76077c2fd836d0a4a4d9c22885e30b2e1b0434b864e8007090c0f381b3036206d48318003176216840188b730f7a1f0482e86fd03de000415f817f0312063c5d68bab1803014486b4b73836a06cc8318bb10b4218d4869863f17962eec5df85c7887642c2001c003036a06cc831863f08c2399a001c02d0486098490a92390e56000c38280b485c70b8c0f3440d881a17942f08cbe881b355c2f48cb68623017c1fe42e396e6090c17186f90dfa40943e0936b211d0b8e5b982430b8e167c17190250f7a18d4847936321a617142e68c01081a2eec68a8d1b1946483c1888f0317cd10360da840d197e355c5e79237241e2ff2206c40d188e1b049b28c44988f4d946274c0199ae33743608ce085c7090c019859f0ec20f8c85284af18b20004044817f05c601740d88cbb224a3022171c1b1000202240bf818900be300497d814905c6311a600cc15204630025b9c5c716da2e0401c936f046e08ac5bc8b7d16e61d848528b7124322e725b9d1171742172428f85250ec6427431a8b990bca41c45b984e922aa40d45c4536fa6de17242e68ba1222e2df29b7c0390b3e06cc0d885f304f21ef45b8902520ba0f8c8529253095e2e745bc82e3009e05322e3c59f036606c412085c70be609e43de87c1204a417437e920916da2dc401c925307c642945bc84af173a013c9b6c2e50299171e12085c50b8e17249b886f926de48249b65371a04a4daa9b7d20917314dae2e485c70b8a167c9b58b9926db2e843608ba4a6d700cc1f053698bf642d29b3c3d507ae11428cec1b30362145c2928147233a05129b2c18900014d8e2e485f2a6c307cc138524780be08e49235357845a491e0c9808aa24706cc0da912299eb19c467a864e8e531ca404241eda48e07b29a5c7df07c1079e0f38c6c9793016c0c0808483cf2f240f38517008e4d2a8a5c0a30169079e0f38b749a83317c20a8c6883cf2ebc0f38d198c7631a20f3c5290a2e11c48a582350b4e478439786fd26ae2f2401581b520b6079c91f920f00be01745f392371945079e9b082350b4e478439786fd0056079c02f8417084202146768051183a35040c6869b199d079e1af826506e209dc68c81e706be145c1b685251a1210b4672805105de305426382c9096e2ab29b0c2350b4e478439786fd0e561c14132802b016a))) (q (q (ReplayFast.packedGroup 6 0x31045f98caf19ba4d325b8c06900ae01fc03e80790c7e08265f58c39177e329c5a2802d014609f41044b45a41e2eba3f0d0330d6515a6653827d17d501a663687e100d232145a2870d000601fc3f08069168a16ec3868003001e07f412d856903fe0b7c642807700f6015c1218c1f178a31045f9802f0302028c686847d1a4a118405a81ef0e064aea5a2c243046a322a034c06916e915a612185688fc316bc3f081df0e1a000c00f8b710bb644740348b7516f22d1411f8cd6968b01a43f0870d16ea2de40018b4500fe2e9403b848317012e9611f8cc8970308fc5f04b798d262dc65bc80690fc21c345ba800300f601f403a8b4516e24dba5bccb7900d22dd42ef8b450d3642625bcc7e10e1a000c00785af03fe01a45ba8b790d362dc41a1909906e20d9c03b8297042d2de62d787e10e1a000c00781ff003e01a45ba81df06e20d9c1b68525063a2d1403b8217052e17ec2cb865f0c9d2d161148c508e1b012c38647e180d22d145bc806904661f845c04b45846a3264892487986e20d9c8ae92b1222d1f8634d8ba48e1b16ec13781fc8627408c82d84831a5501a61898c5500e201a40018bf710f10c4e034822718b101a628f8525062605fc0d181a10fc22d140f09117176213a4617870d081635046168c5f18ca300c62d8c7700d248da386c1e1176206840d181b3036a103c04d912300521f3c1eb82f3185a317c601806918b6319426b870c985f177c1a487ce97fb03a40014b458fc20c4c64d809d012e448c8a947e186260684036807100e6326c28f852509ce0dc41b3836d16e21a4c14d83230fc24dac5a28be71a3634546848285060213645784b4586ce147c3668c7109062fbc5fe84d706022bc430e8b448fc32f549458c3686271f84189806d00e201cc0378c3117aa30dc115936c86271f840d980030082027c8918bf7185e30b40ba8173062647aa617cc8d20e230bc11b8c4097ef09bc5fb536d98822dc4945c483188947ae28f8525088a13923f0c7e1233b003c020800299a7147c28b855c996716bc8f54b9988fa2f5a4edc1b3036a163c2c880288fc34a2c4ed8cb30fc201b4038807302a2147c2928cd28fc332cc94589db02a2147c292809f0fc203a45cc8c8d088a334e273919d26da087c6ea4b99a24605441b881b30a3e0d9c29281b503c2445c10c8029052e0f5c2c784ef1baa08dc5cc8cd299674a2c4ed9373013e2ec40f08cb2a6e7054428f852500da01c40398c8d16e21a4c2778dd5043e329c82d8bdca517276c2dd928b03f94dc62f08626a51709bc001809306e20d7c94549db81de000c049807126e216ec0ff82df13b54dc685b8c9b227316bc2fc8c158b0a183a4edc0ef000601cc03880ed08c2145c29285bb079607fc265800300ae054428f852509ce4db40ec8c65057e276c5f38ce5182a2eec051913893b7300c4ed8c5aa6db149428b84c50a3e05442738cab1946327c60489db89ae12d40c289daa6a709ec9a944c189824db2396c5ab05921cb29a9c62b04154d36016920f0146082610486f6a4a706cc0da81e100fe00a2857c5ad007e42bc84a52398446022290ac07b061e0852104c1d90c56082c104857102b21b628d2cd2b21fa329a8a4cd1521f3311465b81e71a75430629c838b0d6542661148cc2a1273f341dd5073a0b6408a831c07f20e5416e23f903f88fa3452811c5290a3e145c2928beb20be11ec5f34cd397e6334c6924c9b98d208ac62a4c858452090c6574c51847e326a5b8c01d003e17645b847d38fa6048a5dbc5e32229079e0c484d724a9000e0f387e108c2000a5d4c03f0b5a408c92948919922120c5ed4003a0b640fc3f0800306e20d7c62881df03c209c46468877176e224413080ed03c22ecc1b3933f175209f443e48918b16077c24c9055190a2242628c00320c6010c015905b18a22ebc62d8c0305c61cbc3b590f918c931460228c50a0c7416c0da81b30052418c2c087e10006126411582370482424c04f4c85882a3212849d12318a2315462c81ff06821f3a831c3d7207e1f8424c88931a83350462d505b98d240fe3f0800303ce0dc41af851f06ce16bc22585f90bb2177c2ed912305261b3402280ed04e24d5481f8a67148e18545e58261192140fe1b8836705260aa455286151922087c65b47e1800614a428b87e103c22ec42365023a0360f82669c47d1a19308e31a8bca97ef01145fb4bb798462eda623c68106392e866318c5f173b11ec638487998a208cc62c47e199a60d7c1b88b9d04e2318c00181e706ce0a445d087e126aa37846468c4704c23374171872f0ed621e4849934c90f3011c43c4cdd97e609f46574c4798fe09f45ed47e197420d9c1b882910fc20d7c5ce82710006311c2c588a704c232148b69098988f000c84c8bb1836606d41ea804700512e861b3837105221f845ce800317762ecc5d48bb1043e09f41eb81b3036a2e8443e8028974314a428b804708d91f866318cd317420dc46698529188e0d7c5ce827118c6000c28b846d06ce0dc414887e1036606d402391230052164466e862726a9337646b8cb310f91f860d981b508222f4c0239123005216443139355114e09843f04cd386be0dc45ce8271000614a428b8baf189e334c2368c8d008e3144130887899a7079c2fd835f06e22e741389022989f0dc41b3903e988f14a428b83d508d9) (ReplayFast.packedGroup 6 0x494c23486fb0c8e2dc462d83d724a606d40d9802903be1b0401980890df240949a8879f8ace0f82323c3d70056494c323805d00b22f72323c36707ae00ac9298371052206d40d986fb0052077c4ed820903e631b423485dd00d2189c32346fb841207cc636846907ae00ac929806906e20d9c02b807905221bec38686468df7177488a46478c8e18dc67491a500664d3a323cc910c8e33da360cc7f193e191e01887ac841301a401583130006191c02b801f1a0a494c03e80790411191e00180810c8e01e407a46478006015c18981f300d231b45dd840d005a022437b862b00ae345487e8ca300ee41ca189c1f300d231b402f8313005a00bc2b9864721522eac5df91ff17822ed40c980010dee42748838bcf0bb611ec3608bca8c8f31b45b783128ae711842328c74862731b42b984650df615cc1f9802b00d2191c1898c6d0e1a07840d981b500ee00a41ea8b9d00be01a404486f9204a33a48fa8e668c8f017c3d18647189e01d404486f70c5642748d283fd08f632dc91e8c448c8f0fcc81190730c8e329a37dc57318da07cc2d780690bf61764307846504b609bc37d8c6d08d211942ec85fb00be01a4313827b0f3e0a348578bd319d11e7e636846900d2017c04490af0dee327c31592408df7017c73380890dee18ac23e862717b609ec146924118fd15ce63681f3005615cc001801d0b5e176400f85fb0b2e0db429286fb0c9e197c0ff90b70c1d1bee00e85af0bb2007c88e46dd814648a22b9c05f00d2022437d874d0dee18ac37c8003079e00ac63681f30b5e14a41b8851f06ce145c2928879052e1e7c2ef807b10fe159c2b985cf1796417c622923f0146224436e81ff01fe085c15f8b8905e6061c19d487f80be022437b909d07fa21fc62284d71a7521fe2418bd509ae2fba43cc05f01121bdc84e862b000601dc03a87a307fa21e487e8c3109ae32aa43cc00300ee01d487c47a38b9e175c65b479f87e64dac9aa9240881b007400f85af0bf617642cb86230a3e0d9c1b6852519e903561f0901b212900ae00781f306e20d9c01585df01aa10347814683968a0634879872e881b003c001840d01aa03ac5d040d583e6003c001868318d900ae015840d001e000c63681f30b5e03540078ca3196e313c9b3402b881a003c001804d03e601a4636820300ba07bc3cf8c4f26aa00ac37b862b21fa082c2eb8d14805700ac044479f801e1a0c001464780ba080c04486f70c5643f481f91a4881b003c00181f318da10343cf85dd00960124026802b002a003c00b8c6d0b5e1e8c32347ad8f5a02223d1c04d16fa0174015806901121be437b90250c5643f41f0804b18da16b464886838b5e03562fd80d50c1d191e5be805d00d231b46088c8319da1a0c8ab8b6d24461bdc67b8cfb0c5617ec2cb864719fe17543d1935117c51e860c789d4881b07cc0078003009610343d0804d005601a443f887916f2063c00086f9204a41745c28cc5240e32025c2c00f00060134025802b170a320c8c58c94970b01a45a291f71a0633ea5bccced1912333c5b9c5ad24912d162d691de90f3149400785dd002e31b428f887890ff07cc0078003081a1e8463680490bba005c28f8525183a21fc6068879a21a2e1443c84e9206121fe007800300960124603804d182200ac034819300021eb637c902523e91e86206800f0006012c024804d005601a464f8c0918fe16b443f86f9204a4714655479f8bba11048a94683831e33b2206c00f228e07ce636840d0d0611a465d8683081a31b423481f28d0731a42068c6d0c7e1a0c019879e8d0718fc3d0840d00d231b43418b4500ae01e423287ad194d2d16341863f0f4210346368b4516f2329c02e8b7296f30dc41b38bb701d60a425b9c5cd16e51eb65f5934f0f592dce0348c6d06e20d9c5db935105212d16341863f081a01a45a2935516e6016404486f70c5611d45bc4b4581b22dca341c40d0f420f5c92980490c7e31b4341846518311a0e03487a1081a18fc6368b4500fe02240008059031e1a0c9ad8b738c6a14a428f85170a4a417c0758d2a96e3017462a47a1881a31b43d08b6f806611a462d47a18c7e01a463687a100be02245a2c6f9204a2e943cf47a198da1194682479f88ca11a4674440d80062dc403b840d16f201a40018b7100ee10346368b4516e61e7c3d0802d18451e86001805700d2022437b862b08ea1864001806900ee01d48a4479f8006015c5e28caf1a8a00b45b7440d968a31b45b98b7118da17ec001807500ee2d1402b80690f4210345dd8ca3186e00b404486f70c5611d4876827b26e2346a206c0690006015c5a28b7100ee01d463685fb0f4210345d685e10d831b045e8440d98da17ec034802d01121bdc315909d081a30c423a827b26e2312c6ab8c3c881b172c63685fb0f3e4554206847504f64dc469f440d8c2231b42068cbf0d82330a3d0cd0d178a32bc620802d0bae1e840448d4b0dee4d4c9b84bad978a2eb45d98bcf08461e825d2c59f07c12e062eb87a296e72dcc6868435085e34142308ce496e7108c2108d3496e302040784b4586ce000c03c837100fe0a446368b71176e01a45b98b4517f218d45f94b45968a1bdc3158b790f5a47e46a24b79995e18d465b4b7398da118465d81f383e633c25b8c00316e22dcc69284331a692dc603c807d00fe015c0348b71178a)) (q (ReplayFast.packedGroup 6 0x43a6255852aa1cf1c7c868c70f032d42f685b922505cd33161d58cc4a16f0b9c2df82eaa15f194435341958e3e1c3c0ca50a99f7e1ae284ccfdb0ebd36762a0846a9b331bc43fa46b58e321ad26c5cd991b1608ec6ce50778a46145426247538ea635e473b82311d1141ce39d83baa0b714dc82d505f8a6e0df482dc11703790b961c982e504de0722811c39305a6408a690c3ab05660c6c818866902a243a2632cd2116b5197e1c58fdc895312a4339865f18c9414e06c8fc8a07f0eac8739304a067185476c4d1b8756346a659c38b196540c615983189a7702c469d46b58fd21ad2811c26906ed3f163ee8fbf17893c0e13f8ed685eb2e0c1208b9485070bd41414d5786d609c26a5c3ab178a05848734d459a8a08e41168e609a8b35dc1108d748ea71d4c117822d1b011d4e73c82451aed0a0e1d182fb05061d4a6a0c10b035534fe78d8da104723ba269dc6f10df534d635d8b750fdd34ae7a58e5b030e3712692c2b30cf60c6a690cafd0c2e1b5c66e4d1b84a20a4480480d90c223f1268ac29705221794686c0710f9d34267e093089a0b12dc3584d0389663cda67fc153060933ee98a902f042a01ec2754cd7856607d47f086ab19ad33de1cd832f077531460858c5099eb33d419c832f14f133d64e4832d133133c615a810105cd33b61bf86b099d31a143664ce582a2073a66ec6291db1335e1598fe107661ab45fc4ccf8cca04ec1764cc982a20c62662cfcb1f7e1ae492d81ce99871444290847298b3079462c4cab874232aa65fd30520a6074263dcc7b18fa3f8265dd0030df532de33d8151063932ce7e787130a721bec35980b10c0a474a657c6ad04aa0dda0fac39303ea198c1744cab8fba1fa4653cb6d1839328e06b81c0993f18bc3594c9b8a721aca64ccfcf0d6532560d982b51fbd322629c838b191206f2648c5f7191b198c3514c8b827a4cca644d0030ebd321603d8218990704ac09e802885af0e4c1b582d704e132067e5908498ff15ec8994c7586d60d741b88c4498e305844f04c6d86d60d741744c69824e00a25a1c9c902aa2d0a632c2b70c9d318e17482eb009e07f2463c8c3118e165a62fc67920ed316615a802898ab248c196889e980f15041f38c070985314632882ee989f0a4c61e82969897013422a4c459fea46341bb4c418096472261cc39d187130f603b87ce98730e6c5794c37a126421a618c071042930be1698376985b0b7c13a4c238c42165a301c2550c05307e1cd8fea983b1bcc1dd4c19873e0742608c39701ae09da606c61f0c052ec61ca8bb0981305840e74c078a4211aa601c13b09912ff61f384c897f3165c33f8213063519fe33a867f0b2d2fde1ca8fb097e708d491f4bef93b64b4a5f5c03b2445191e20a864697cf112c8bb47a1885a1e825f1c05d26ad2f86210924697bb10846ab4b458a862d125edc59d26c52f5e1da9306979300bc5e44bd5872a4a725e9c383250107ae01d81ea97a300dc8fa4bcf807a47125e5c063230d12861e984a08db7076c36d424f83b6093a5e2c3a724e11bee1c586fa978700fc8fa4bc180d649025dfc53525a92eee2169110976b00f48c5419f833e4bea5d9c06f24a12ec62a1927a84d7012c1354baf8456453a0e2c39103892eb61eb92529757014c8db440b80fe102a5d0c05321a12e661d58fcb1f7e2e625ced2cd20f23eca5ccc6b9039e19a45c4c15109d12e1609f81c896fb1f747e58fbf16f30744140930496eb0e2c29c87131f9e06f494c875e96e314d408b838b03792dbe2a483b50d912db67e58fbf039e0bf435d4b458282199426349db81964bfa4eac0cd2269236633d831c91af14cc2a948d597862f0429547d3814600d43e9489182aa073a2b2c55520fa1e943088fcb0aca21fe06c81d090f3154c83c86ba8f73143c28c87ad8cca4ad23d1c39324fa0ba237dc539037d1b762a281c688cf19dc88d445d88ba119c29546c18b6e4da2323c0330b3e1ee42e5859f21a600cc3de87bb204a42741f184f5062115ce01885a10f7111d602e84748ad316ec13681fc8a53409482e91648a4b11248a1440d80de04040ce817886db17ec1b3c5e30c4507ce03a80e6805700ac5ba81f300da2ff20f9cc6d03e614a4039836d18da07cc294807306ce34245f78ced08c211f4690436798da07cc294807100de01cc1b384610a2d0d9e28f852509ce0d9c1b8829100d2103468285691872135c531440d98da10642188be71a1a103423f8d148a53103c8ce8003224603bc23490550a523424682842519c914a62948ced083233a2294c4130822348228bcc5b06db31942098c5e83e701a41b6800301de46740d981b50a2e00a41eb81f28a2f0d9c0f0933f10fa315413e8bd686db0dc428f83670a4a01cc049807100de024414884e714be4624618827d17a903562d680d4862705f40d4420982a630b206ac03f01a907ce6318b9918bd07be2eb806b0c5642f202bc03f0b5a4252015cc6d0056015c0f7846126bd015e015840f18da32cc0f9402b805631b40f9806906e206cc1b381b5041215cc18983d724a611048f78291176e4d5446b802900ae01f4232836706e20a449aa88d511b20db404486f90dee18ac28b90fd17662f746188cc30dba1a6c18c8aec8a2f14a428f85170a4a2f2c65b905f24563112104c20906270c4c62f4209841200ac0348c6d07ae) (ReplayFast.packedGroup 6 0xf927a2ce671f2a0b147a24f2f80e20862786cf511e1a08847975015896640529f5cf4b1e0a08e46e2518d80364632805c5390716402a9f4c0cf04e94f9e20b81871ef2138c72d501ba0360f929f2cf9d09663da29f1d0210aa13bf677e84131de94f860a983a51b514f7e29d8fd0a7bb0044007809b26dd444e32f9113039d4f5e5e9911311214a4e159834125254e661db86c6a63b177420252dfa0f2155a960cbbf0cb24b7a953c3830379487e03b906ca387085c10a857b243d07ee0fc81fb001e15ec3e74d2586863492606c543263915ce11e857297c300c45f044ad874a4e6212cc25918190dc61c191c2857b0af4256435f86e200ac302835f04ed15961d58564a50b0dfc9605243874e4a1283dc397254d29de0a88a768f870f343e147e18a621f825bec37d27ad0e761ce8b7c9ccb41ec2a941438cca46dc0a18e65248613224f1c9d909ee278a9edcdb1084e370a9ecc16d226d252e9ec894b09e2251a64cc37f1931333e1a78ccea7b313dc27e895aa7af41cc0df51cf824e473a9eac39f11214f4e03d90cc9f7b2dd437d836b1f794f463d385549dc33b842aa53cf8bd6165a9e6c9ad0a022b3a790c23d04463c829e5c36306b20ba29e4c133035d4f1e0828146a77b077c9de507d874241f29e2c38d217d04be00982b5025e44728c8c4a723214f0e253817ca78310bc7ae42f585ea08fc1218cd4a77f0df40df53bd83c609ca9ddc15109d54ee6302802aa39f12ac8e745b18b6216d417450c78b660fc2183c3a7218e0c1a9dbd3b7139a13e45a853b789fe13c44e753b58a8a11aa9d9c37f22114ec60a88da8819303240145191856a46429d7c5bb2499473e15a91cea75b3abc31f8eb8a7570d64366512b9ede3e0c2118dbe98d3010c634809e9ddb05846d44ee18e36073a6d4d32d039d30be16c8c2e9b231aa4159912a9b1736447708da9044a08f46c54ee19b2209141178d8a9b5336341188ede9b2336446d482210472362a6d4cf15044636a26c8ceed1dc208b46c853a9856a049c08453a780ea01dc8184e7d80e603e2140c28104fa39f2792c28104fa3c9236ec0cd0db94e961cf93a38aaa1c6c0e853a1873e4cba65fcfbf1f9609441d98cbea73f150c38b539da456444c604539b8036003c0a6539982c2074a8e4c65d23914e5e13b804f25454dbe81d81ae99370e2c3898fcf0df6326c058936ea72b3fec35951df8a72477c7f14c7182d2084418f4b4398e22d0a67fc3a519fd1a0e0198682a727150c0e3539180f60872638c15318e147ae8f58a7914de0c9c54052bb87624aea9c7c1e5004a00740ba8322860b0e94182538d842a30c403d81a481a7151409880d2a7171994949538982c24a529c3d2b303a5328e1cb8ca28397054c0e54b858a860e5c0688b84a70b054c71d5383839248641385381844a37029bfc38f25054d3608a934ca4a70ecc92952f1a4c64bc486d8ba124be45920cac195039d034e06981c28c9b0dfc35945e78bce193267fc71f0e8e33fa9bec3a507562d1a9bdc24907020d5a67fc2b1065633fa9bccfcd244548de91f871c9fbb48dc7ee53778cf243ea9bac67b0d994dce1c793718da24a0a9b7c60504e94db608584caa3eb0e0c08a91f517a54dae34290faa6cf036460c535fa0021d62928c3af071e49429adc3ab186d4d5e1d98d1a859b0ac41664fef87423fba256c4ad0c9d4d5698386bca6a718ec76653518b161644311534f9f963efc65f42cf8cb214d408d82cea5333f743af810b253142be857875ea69b046c51e5333a456400c5df530787164c1a98ac33520e62f4a983c7ef0fee307691f8c1ca5f71a0435252d58c2a186458852d385720c7295dc38f078d45ae1e7916aa57305540cb429b9f963efc8bb930501b2184414d4ce9876a33a295bc5dd0b2d4ad61ad831ca2d701ac8b58bc0a5630ed433d929d8da21b2294cc6511fa13eee1d686d10cf63eea0e5c3a50e8a3f2c18181cb21a3080c06c82908e2b434438a523f871648fa94ac3a725714a2e13892818b76496a93ec211052149ee1288ff104e6012c938c5b503fd496e02281fea4a73f2c7df8cc506d632fa928c25120021fbc38e8cbea4931a040b6876520c613aa923c5b504e949068928521211548fe3898fcf1fba0b1c3af523d8cc219746114c3d8bbe30f291bc2c90ebd48ae1c18537024206f2914c53902424ada912c75924470e6c1dd5001871614e43898fcf200132fe1d58cbe98130e9460450018df64004359520f8bb61a1a903c713037938761648e1ca3f3014c8de51f58e2a1d0c165430582c20c1495981cea3d747ac58b8333166947ae194832d163d0f0e1d783c2a3bf1f9c3788bd2a39319842cb46b58a720e2c35a86faa38b146c23651b787b60f5426151a58096012417350a9a1521d5a8cec3a12551308e30f8c22a31b003c0a3518b85d6013c17451898756073a8c3c3ab16d945de1d581d0a2cb150423985210995457688e804505cd311e0a88c46a2af04cc85e92fe99eb33d459a89d106622a02060c257018245d28a7c651252945262da85b105d9451e30880d9052944ce251912587ce40da891c5b70c1d447617390b703f9446e25191178a820f9c2615111a1e601ec14850f98a823f4217fc3a70d720bfc0e750f3852e0a44876c5e50f9d41862a090609aeb36046bb82251ae9322e2a283951915)))) (q (q (q (ReplayFast.packedGroup 6 0x3d547ad804500e6027c1eb83730a4e077c77e80ef01da02bc0148f05239e45e2782c37306c207e40ff85bb04ed3bf67828f611dfa3c147b08dd10bc618fc7124f619e3e3d827aacf051e3e3d547b0ccf31bcb3c7c6f28baa9eab3c1421b8f611eaa37427b0cf111b993d6e7828b871ba2178c5cd8f1f172a18cc5c78f5397560dcc1b0846108c609da782cf051ea610ac0ef86ab0d5a0f5c2cb8f558bc639127a9cf05085610bc20791d500e62e4a782cf1f081e3c145ca807323aa3c7c7828b95081e01cc02283d703be3d140ff8cb11ea2349c2128d369ea3076415f809f02fe0f341b9852701da03bc5fa8bc7015e018c0148c6901fa30843e984b51a6d3c7e0ef85b51e3d3d1e31d8d289e8b1ab435583d7279d353e6a686891a9d3cf635686a922cd166e2cd863f0c6a34b42308d509e6f18fc31d8b8f08c22e5a798c63b1a253ca63488d4e9bcb37442f18d471e522f1c1378de49e5337442f18d4706e60d84058827708c218dc6934f1f8d5a1aac1eb92b68983014c2604f1d805a0222788c6ad0d520d9a787c41f17253c3621792109e0b10b469b4ef5886e342a180c30109ba3bd277ecefd19de109c6914efd885610c46754ef584fe2bc272ac63518e5391631a8d3c9c4b18d46964df59bea105420f8cee9beb342c2158ce69bcb18c46a145058322141264ecccb00d632726e9cca900d6341a6e8c6ad0d56077c1ea85c10b2d37161eb86ad0d56077c6e285970b8a178c8cc8dcd8c6a33e26e4c6351aa137162dd85bf1b8a173431d8cb49b8b18ec8c78d529b7b18d468b4db59a7211846914d9798ae2ebc5ec4d3f995a2ebc5f84d038b3e167467e4caf84c64252636c3910381174e26a85d30cdd2c566ba823d0462398238ac1170e2a416a53dc3890c121f82395c53127450c16182872a8fbf1d643ae87cd8e263f3c3aa814f829e1d7a3d9c1170cbe40849fc474b87624a723a4c153210e0cac873456d87263f7c6578626899b01bc02184cc84430be419d8749044218ac2b642218e961d243e6862b04411cde5e5914b0e0a1cda3b5c40f00ce1cae2ed85f88d171a2c6e281911acd1a2e0c9818d1c49184e22c84708ba32224447832711051666179913e87cb00b41f2457d806248e22b7c18909ae1412271c05d07cb08a4044420f8bae42ea0f8c68f0d263a4a033c1f1041e019c18285b30b6a1664349868b0d1e3bf47508413007e3cf47c0876b23ed088632d856f23b907c62ed81f10bee1022107c1f10c26083c3478f78841f1a3c2da85af0b660c140f88f67041e1cac3828f9d1e0a104401f82631f1203bc0768dd3229637d2107c68f0d161a4c2da85af0b66019c7b3820f1e023d1c7cd803f23ed083e782805784c6015a0f8c5b30d1e07c47b3868f03e2371434786930bee0c140f88f4b00ce16d43458033082e3c149f38fa120ca0bcc79441f180ce0c142d985af0b6a17dc2cc86930d161a3c0f88dc9085a3da20f8c1f1084210b479b81931eb63db477a84e30062395483282f305f21e4c78e41f18c12365c6e68db50966015c01f901a80cf0c142d985b50bee1a4c2ed868f0f66019c7b093eb085a104c9f68d970d02088469f8dbd00fe1f3a033c68f00ce1ecc2da82331e09019e3d985b30b6a1a3c03382331de9019e53d86090f660c142d985b50bee1664349868b0bb61a3c21284131e8a1f7c3408d0d1e3e07c477484e300e603bc8f790b10afa37446f28e4500ce3c3c01c82f9050a17441f28fed041d1f7e20985990f924fcc3ef8f8094f70c142d985af0b6a1a4c2ed868f1ed23c3420980710f9e3df434087c88f670c142d986930d1e3d2c79b842d1b560c1434786931e9616cc79b84130bee176c9f847a39cc639dc1118d788c2717dc8a1457d9dea3c442598f04860b3cc42d985af0b6a17dc2cc86930d16176c34787a3060a15f43098a6b26960cb458a46138afa1a3c2ed868b0d2617dc2da85af0b663cc43d183050c2629d41938f371ea23bc430480d48c271a3c2ed868b0d2617dc2da85af0b663cc43d182ad060915f634785db0d161a4c2fb85b50b5e16cc79887a3060a15f41568a6a8afb17dc33d868f0bb61a2c34985b50b5e16cc79887a3060a19a42be82ad151515f62be82a505560ab452f8a4f072e49ea2bec3a125b20ab498389f0860b2c64182867b0afa16643098b4f200a185478782c51f51184e5a7892f12563cdc7aa8f511de219543038bc30ec61ecc30986231ea50c1653d8b190cd22cbc19482b11e96340c5a485410986128c1828b4a8f4716643d193ef165e29ec63682bf26960cc44e58ccf16923e9c3048fb7157d4fbe53d868105662d2c0fa82e9157e4fbc3048f9d1efa3c3426b90471cbd4d2e79b8f511de2182401f934aa7fb1c4c9fdc7a71f654fe627888d68f470aac15687a3149d4fde29e926ea7eb14f49724f299ef2138c3c98e5b05f23ca2681cd031ea94fce2d985b51e0a3bd477e842d0f92365a9f8c4091e794fbe1ac835b09c6102c18c50798aaa41e435c4f619ec236d29f6d3ed1b2e08846d553ed9a7e36d420584131b794f96290851309853e9e9f28fa69e631a3c34983c883e300fc11081f11e621dae39784b30ed60f920f8c1f104420b147984f1f9dfa3c7c1108f3c9f2b150426147df807e12cc16287de9ec33bd411c8f369e8b399c7b08f951e8a00fc25987df8fbe) (ReplayFast.packedGroup 6 0x191c5c58761194a12648b847618d5a1aa4114805d09c61bdc31590fd19c2345a323c06306e60da4354844b17ce45046528d1705262e9c1138d1f0d36332a1b3c0630d5a1aac0ef83d71e3e0d9c6798d430e1a16ec5e38f450b2e00e465885c50bc6351c13f856f172a011403984431ea207fa2b7c22900ba47c21b3c6ad0d520d9c2b745d3a32642922b7c1df0ade16fc7a285bb2092110c2e945bf8456315a2b7cdcd00c6077c2b78dc90b763d146e2456f8f7a409403186351aa21c345e680391a7a1d848528bd8811b023423545038c7a350a1efc6ad06e60da435486230c521794148430199d618fc67942f588f62f32046c0630d56319c17a856f0b960c042df921920ee199c1708c5d0b3e09e4607808d18521a24615408d87e61ab4355851d0d52148c33484d5011a139444c8a93181642d430a8c24860315bc2e582f518ce2ddc1f980630d561454354852303be130c68183df19fa17cc3dd87bf0c5642743a69155186a0c0425b8c130a0611445c38bfb22320c4415f82df1a02133c27a8cc711260cec2bd87ec860333f429185150986018c1b0836f150a11442818c130c8e0c04663464786e60da461f80ed1b2d0f7e2b782f518ce191c29185150986172c03183df096612d45cf8c270a06423c62487bb213a45521efc56f1a06319c29185150986172c17a8b7707e6018c54284510ed2140c1ef8279184d0f7e1ef87ae8ed3172c1f9851d0a46139c54684d71892463c1efc7bd204a0f7a2b7cb7718d50c0617582c714d90bd66338b7707e6018c355830108a20bd46798b9500be15bc2df921920ee308433387a1031e12d417081ab0dc633546a6822d208e32c22b7cb7705ea33cc1808b950066319c0318d4909662eec3b187690eda427482b86ff223215bc6a68c43208e32c45f18f2919a90bd618082f504862e1a17acb7706021aac17a879b0b7e486417090770ccd1e6e5bb8c6706020fcc22880630d56145429184c30f3616ec1218b9f096608ac4a38b7f26d218d45cd479b860218ec2e9c243172d0c066338b7700c6011418092190796476c15f85d311aa1e6c1208c0e91ab018c5bb8c67008a0c0490c83cb23b60afc63485d28f37018c5bb8c67008a0c0490c85bf0796476c15f85d320ee1d8425a8763213a1e6c46a868919c523561f986ad0d561474354852309ca337c26a910712b62da464e90b50c2a33623cdc06316ee319c022830124320f2c8ed82bf0482174e6798c2119aa12d46a780058322135400286e286032ddc1808c6a8a0701141b08515033a423407781c68603319c031837306d2172c681850319fa0c048aa8c490ba630fc1158cbc8ba7140c2e9430180c61dc48128bcf184e0c042e9c24119b50c065f882df0b760c0492f45038a060dcc1b486a901da0a44314822b11aa2f7a281cc670b96148c28a84c316ee018c2818c3322aa1dcc3cd8c4d096612dc6808c130c86174c17982fd1a1a331c2bd8bf0989b135c28e83f30a4613940318b5d19421a8a619c51d07e6319c29185150986140c2728b7700c60dcc1b48c33187e313461a84d509662d74650c69d008a1aa424e80ef0dae0d347824c3f80e20c3c07690f3186130ce29185150986140c5bb86a28a07172c633806322c6411c28191551865140e29183f30a3a319c82384e722c619a424680630d521dcc82b8c3f18d212cc2814c698482331a61fd04722c630ce1208c328a07135c5b485030a6241e260bc18b2365224e31586ad0d561aa44498a8b0b2e17a42f08ca119f218745e04bfb950a19645354bf5863608b484b408d80d602325f8c04f23f92dde24c8b7697db18544b74bd99aaa48646124ba79516185c52f4b778b6a45046398373174e16d48a0836920ea177c1498b7700c6315c13f921f14be08a462b4ba78b6a45045d34b778b6a2ddc225914101da2e9e639848317b12dde24c85b500c60dcc1b4914122e22e6c5bf829304fe297c1138b769707493c180c37306c20c025bbcb830d362e9a031c0631dfa31845bb842118cd11ae293851508da1c342354bb99e1e2e2a211c4231de90c06077827680c73bf4031830106d20dcc036807105221aa43148bb91a0e2fa423f8d1697730da41b982910d5218a45dc8bed17cb11ec5fd4bb98d5218a4241847d1a590c0677e837306c203bc6308301082a31745d5846104ed0c0677e806300da01c403780ef18c20dcc00f83610602310c927827708c230d42098c3e8603318435686ab03be0c046588bdf0b6a165c2ec88d5890632e2180cc6106d20dcc14886ad0d5614741b7852303be23545fa85b50b2e176c2ec832309de2ffc1808bfa91ab318435686ab03be31ac2da85970bb2120c63940639dfa103c03183d50b0216246fa85f91a6e343c2098cf280c70dcc29380631eaa076607780ed015d018e022840f013e05fc77e86ad06e6149c35583610a3a0da428a836f0a46077c01480fd1eaa03bc0768f05057e31a408481a102ca457485b90f304ee165c9c684611bea018c6858d3711aa33bc5f88cd1195a176479280390146089c0ec916a80c72ee46528bbd17d2339c60b81d900c60f3425a87d29773104c5dc8be51942304c66380350146076413e822722d53d562078045013e3bf428a85231eaa47e43d6920a9eab3d547ad8d0b0822348a7adc4250826341a7aacce719d610646774efd881e)) (q (ReplayFast.packedGroup 6 0x157422686230a8e3ad43478eb709aa2fb2416c3d507ae11342278027002e027407487b70d2a46da3b0c2f50b1e162442c853f14da255441687610c462dde30a8eb4905b29b44aa858f0b120f5c31186151d511d8617a8a6d12aa11f423d8fc68ab7127417a84b90a2e216429f8a6d12aa163c2c487610ab6188c8194761893a0bd425c851710b214fc53689550b1e1624311861518e5145e0d88859093a334a17ac3d707aa1d84416851705e920b61eb8c61082a2a3463542f5905a156c1eb8a8d05e9156e1ec83db0ab2156c295482d8ec20f5c75684131d851d863b083d707aa20b225cc4b907ae0f545468b771d2a3a6c20f8e9896ef12e45468b770826105475c4b7789720f5c5468ea708563a92546c40f0b1216042fc482d9d2a106474c47c7931e197a3d7c1db03ba0d5a35ac7c70c8112e625c86b516ee2e1c5468b9712c21ebc5cd8961036e0f5c013801707aa113c04e882d028e045c7104b9b893212e25cbc6b5097212747578b97151a06dc013801709720f5c1ea849d089e02740a38b770d6a007c3d788230aba382c2a3818502ea38c25cbca8d036e009c00b84b907ae0f5424e844f013a051c2268b770d6a2e5c3d788230ac6382c0c8869b1d092e5e757855b1d852a362a083d507b62a325cac3d707b634425c3c6b50a72155425c83d50f4e1c4c7e786fb218202c4302849908dd2dde25c849916ed2da62a091b68ec32da43b083d50ab2156c62e8c5b1fd12e0e3788b7f8216197a5bbc6b516d30f5474b46b58d6a12e2463c38d078d224e1d083ba8d6b124c2468a930d6a14f444946b5891a20b42c785890b02164c1ea86b512c22dc438c87e921823f8c30291d1118d2a4e24683d507ae027422748d591aa256c27f809d1051235627884f9013a208a3a6c5391f6512e654989510a7212e44a388d50e9a1e9c2aa848d0d692a3654684c2931f400c86048d591aa1e9c2a0898e91ab2a4c46b895089732a4c4a8853907aa235474c90a10e263f3c32f84b90ebd2356549895109262352549c53d0b1e162454992e50fde2554311874d0c2a3af2549d2e5259a2552546c4c5150b19440858c8894db1aa42a48fe8931f0f541ed87131f9e197c3af810b0ca2132a46ac5310e9a4f42449c3d907aa4cf423686050fdb02c43dfccbb21811ebe25984b519111d861ea8ea08d6b0f641ea83db0a82130c6ce846d0ca2181405886b48e9b3f3c38983d50ebe197c328810b096e13244a346e38082312a185c30b22bd191e2fd85ff052d179e08d811513e5176e53689eb022e263a2cdc0712279142602d8031030e08e404544ed8712182429886b285eb0bd475c8eaf08363a9226bc4d71c5e136475544d789ae135471c440d881a381c2598e14881b12dc25a8e9c86cf11f46ef433d8c7a3e5a17ac2f51d62107c75142f58862106475342e1846e08cc744408d84663d02031c053000a2eb490e400583be1aac3568063011a0f542e091f91ba20afc17a87611a460b846668005095e0cf46938367216a38921b3c3d50d5a149c1ba851d0a2a32a41b384ed0bce2e3c3238d3086cf32a41208d07220618d469885e11a590cf63b082f5011a0b846668d231ba2018c78f85db0bbe341c698917d195100163b082f505c23334691808d1ba217148fc82bf00c614741b4836f0a460cf46938f1f0bb6177c6838d3109ca0c6c6e98c170dc6001461d8193183610345c7433d8ec20bd41708ccd1a4602346e8806306ce486460d8191067a34b42f185e50bc2341c6e986e31a610cf617a87611a460b8466683672432306c0c8808d1ba217148fc82bf00c61aa430882410b361efc3a69057067a14241dc854d0dae34ca1b3c2f50ec2018c0468dd123f20afc69183671a5d0b8617a87611a4602348fc82bf1ba2170403182e117e234bc60d84b70f5e349c1b3c59d1c4a178c2f285e11a0e374c1b38d308f5f02348fc82e10b822fc428a8523098e482c2fa8dd08f4347e4332920a8ec33d4c046473387163fac860446b887e45e21efc34320d10bd631f82f486cf190c88390c50cb50bd617a808d06ce1124635436785ea1ccc0468dd123f2014c905846b06ce1e8409d809f00da0f7c3b047a186c20dbc33282ea88d7023490582f50b82148c1e5846a8e67379404642f585ea02346e8863f1bca0d9e68785d90c6e345a17ac6ad011a0f5435585c105ea42d46e885df0c7e0d9a17ac08d1ba20bd479b8637172a17645cd42f58c7a02346e8863f0c6e1e846a38d510e66176c38682f51ab200b45ee8d3c8f4302346e885c500c61aa42ec8d4319621c345e3802d21e215ba3cdc0e907bd1da60678baa8ec311f45f24733845232e2323c1930e6511ae5f8914486cf11ec6a3408d811a11ac1b386050c8e1da43cd8d0f172a18c43b0479b9e3e2e0c5c547698c8e11ac04687691a1e1e6c34d8d1e8f3702343cd85f5011a0d9c35686a90c62188c68b479b80c641d4665836906de176c2ef8d1d17ea32923b4cf1f0c8e31aa3b0c44322d231ca323c647011a3182323c6471e2231ca323c46b0c5a0d9a271c27f08e90d9e046836719ce344c3868bbd0072191c6878dbd09c62e2c9d7825b0e1a2ef401c86471a1e167c0318ba50ece409438287bd22962fa43eb8ca5045648b2271c70d177a00e43238d0f00c61ab435486351a2e459c6528ba5215a138a323c5bb00c6) (ReplayFast.packedGroup 6 0x1c5431147ff872242fc34d92748e97151449b471b87220f0238ac2f5062621b22adc18d1bfd13be9bc8c0887b74f547e6910886270f6c38a83130ab613bc38d837f070a23ba277c4b90a6213bc5c388650aa3124c2a8471b87b20f54066854508e611b4302848d0fc113be25c87fe87b70c4c38a8027003e0f6c013801f0686227c2ad817487b705cc38d83d707b6152c33c84ee8e9314c49f0471b892614c42aa87a51f961c6c4148c0910291c6e8438b69073e244238ac3b10da2231c36883c907621b441898027003e0a640ba8b45205a005c0a28589064a1f3c3a4874b0a1e200c446871510522054411880f273a1ffa38ac71b106e247c48d88e909f205541c187148e372194427884910be13e438d488d87aa0f6c262483782a614cc41b88ff210e13e49964837822a0ac48fa821f1bf51d2600b858103fe162400f87cf004e05141ea868d0d262f1c2648967213622644468749106d2f1e013801f02ea20a440a81611c752da68438891123d2d161d8867b068e0c741ad937095274f8c9154961876225824b7c4b91085259e299852f10bd258636892e692b70fd4242455189f215449ea477b89f205546d4454f8ef6153a443d0830775023611b808c900714c441b888d100622643a4c3a527ae221a38dc11b0e91154638d855092a30ea49eb494b800a46fa4a3c6651805066e041819a927f196470a4937819a11b2491cc2d237521b625c886d0b1e16041ec83d50a8a033423987170c1d24560a98df6920f43047fd930491b30cfc8d048af846a38f242ac38d10a9228e2a29318913f0acc1da88d8912f02740d7473b8e7606f242ac2b3067e0baa2c9c37f19ed0f166c482231d010c4e18982f5078a24fc298889707aa0f6c25c8855181a24dc5df87e70eaa3ecc49f43c5912e0afc17a8581002e164c1ea83db06a207fc1e2889f097221b460689610cce196474782331ce10f1644b835111460ec436892e7078a0e3c2c08017057e07fc25c8e75106e07a441e48a38a6222bc44b8385114612e454985550f4e3f3c5df86b110be19445b448d5897221ca451c581002e225c15f81ff06a20f5c2c983d507b6303433388f511aa228c4b3865909e23a3c4b7832927b224a246ac89706a2160400b82bf03fe164c1ed83d5181a199c46a88f59d7e3a1c1628e6891ab0eac29888f511aa1e943d38fcb1f7e3f3c0e786b9177e13644ad48f587560f5c4598fcb1f7e073c35c81510cd213aa459c5310f4a3eca457c351112e0afc17a87610b020f5c2c98951115e07144a386670cb23a3c75f894b0ab64f644aa891507562db43ee8bbe915f1d8442c48978ec2225c42c8761112e46ac47a4897862612e445784b9112e0d442c48581003e005c483809d217e4f2410c88b2920f212441b92fd0546210a459c1ff110e1e8e6a287a2915f2f1c4778fd910a9225e1c8838d10910c4e189837f05ea0f641ea83db112e241c29884b91166212460688d50f4e3f3c35986050c1222bc2a280d708e5225e44b837f0972248c5a2883697ab1e9c7e78bbe912f0dfc189892317aa14c445983d507b630341568897177e1e2446a4bd585ea241c44f8b4586664422491c31305ea0f541ed87591f9e248c5a28907181a2efc4b04b4592461d743aa87591f9e22cc1ed853119da194487088d597ba0f5c1ea85530aaa123446a844e92471d743aa84b905ea21b42988fb2862722cc25c82f507aa0c4c43688650a62248c3ac875d1f9e1d5467685530ca213c4601885e92470c4c25c883706fe248c196922286270d3c4598027003e0f6c5a2813317ca2f7c3288bd505660c4a46ac8d512952f9617a876117ea25425efc8b306fe14c467687e70fd21d54379892324460cb444c889709e2154a5eec94b0aa5248e1a784b912462f74156883697bb0acc00b83950266276c88e4bcd876a3492491c8b309720bd42c0801707aa0f6c491884f123e14c46068133123613c42a987a71f9e33b43289325194607f2459c37f09720f5c2ad93d917be213c4468bdd179a0ccc15388e913b622ca5eecbdd0ead2f7e1eb93d90ab60dfc25c8581002e0f541ed8bfb0a622f7c4398c0d1146259c19692230eb23f3c6768bbf0ca224341a78be497f70dfc25c82f50ec20f541ed895110da303462a896124461d647e78bbf120e0d3c5fac09d27912f7e5ef8bf5064e0cb44434bf58a620dfc9b2922297d31d547d94bdf8a62156c1bf83b905ea0d3c5ef8ced0ca22fa491187571f7e4b643348bed8dae1a825f4c53106fe12e45ef8ced0ca20cb41a78581002e20dc5f2d32513b607f25efc3d727b2156c3ee87e90de62f345ee832d11460e6c5b64bdd9f7e3f2c1eb93d90ab624a496c866909d62f660a88fac979b488c1dd83a112512f1e2a28b86975b13747264b97a022183a42cc4b910b12e562a384e4970f12e442a4a8d875e429a3b0c761172a107c5c383d5151a3a6a5cac3d5170e0f5c74a4b878ec2104c21583d7151a3a9a536c5a7195d1d861eb8ea5081e16242c085f90ec120b62418dec8ec30f5475c84151d31156e2a58b948a2f0e9477042f58a7a156c25c856305ea145c3b08a6d170e163c2c483d707aa157422686230a8e1a3c4168b97173711ec76b482d8b1e162431183d71d5211fc6ec882d0c2a21ca5cbc47d08f6377475e882d09aa21925c3c58f0b120f5c1ea8eaf1d46))) (q (q (ReplayFast.packedGroup 6 0x3461d98251052e06c41cb837705720aec43980bf01a200a2607c5dd22a1302e14b866f052120a636388768c870acc46c86ab000a20a432182e8980b424c0e74c038a6a1b8233bc6770c424e62600c6cf17792ffe27c855297f713e446b4ba7a6522e9c448487384a221ca5fcc251207221ce1488ff110e609c25fac5490da60ec4364473b86fa1cec1ea4bef8e263f3c94c4be9898e30042614be59f963eb25efc3a117bb0dec29c931497b7439c0e74bc78e263f3c32f8fe70d6121e61d08878977b14fc9814bb9893a158a5d3c7830e3d2e8e134826d06ed026e2a48628812b026c04a8028973f08a487e4b9380720f8a5c7c033085201749ae4b8b8156012400b4b87885a48225bdc58506860acc2c3857b0c352dde1768bab22c92dbe33d8b6e96d317648a9496f80f2101a4b3c52f0aa525563ee87e71f961bc40e887d38cbe1f4c37d45618a7a126c2b0493782ca05a40644017802e3f4a494c01727b9247e00b8c589237005c9b74911802e320a486c017239123a600b8c228f6b005c91e479b802e3112360c01718e919fe00b8cd688cf005c233466f802e4da2321c0170d81186e00b8bf88b93005c33f45c3802e40ea2dfc0172079031e00b80c68b73005c5f7459d802e430a2cbc0170b2d00a600b8028841b173402e85a1047200c42ce820d0b72022c19591af245916e62d091048b3b17342d08239215514a62938df308fa3dda293c47b08fe37a2291c07322d9145602791c08a0714c44744457893e14d4960442382020674021852886df3fec35c4369864e488a032cc7d00ca0da41b083c10a3a145435486d709361572180c32f26b5076651d8b2726662d820ebc5df1a1903565e890ad1e3901962ce80d500ca10dc2118f111c89019663e86970a061a4403280d50b7e0c043e086fd03ae3c4429341d7800a0dcc1b486a905262e9c62b857d1925035606a8f111ca9035606a81d71bea12342308f31083e18ec6da8df483af019406a8c7d0b7e1a5c348850306021eec31581d7174633045d780ed17fd075e291851d09ca16fc0ec85230a3a139400283010f7a1eec82e81d7190e0b8c0778bbc83af18ac0eb80ed1a7d07661b78b8b1726075e26a8a8680cb03542468c7d000a1a440ec836f209216e45bd8ba31716075c2d085c9079e2ee434b90d3173e2e4c3de87bb0c86135484e808f0f6a19bc33683fd074e019430d845724fd16e6824842318fa03540ec836f0d22149e0028c5318f2318463385a1223243fc9b1436f800a08dc1218b7a83b31a44002859b03b2314c63c8c67180a317411b85c904f1076600b859b00e207841b9852706d20dbc2918047187e076477d457d80ba15f22cec90d18d5140e00285a10b3a325a180d22d0be6172466040d5921a035418085b90a06349a2dcc3010c7e3d1a180c3010d5a16e43074301800a0dcc1b0827108d220a206ac90d18d60c0463e80050c7e399c11b8e2519d6001473386ad0b862e3c21780d504b6448c6978bc3204a1ef45ed86911a610356217800501aa399a2e1c79b0a4e14542364301921a0c044868c7d0b8618ec31e8d268b8700146948c8f1a8608dc2138697002e350c00286ad0d56170c6a989110b8a17342cb81e1196924460028c8f007e174c69c490d8d3631f247fc6190c2a2c3a472c33507b5236600b83b304a20acc7f08c95036a0d7c8d28029274e49f246ac36b06ba0b9a465c0531756474c8de40c9802e02f40644893802e031487b45e79c5635e40c08e048bb7179c2ed486da76e21b2439c0170b764da2436cb5316ae13d44e8486590ca36041148e7890cb090c1158d7690bf3f245224843a6123f04842483386824762401c75722111f665f487e68ec314c41bf85531cca1e9c7e786310d651c566f187a68d074d94884458986f60cd41dd40178ec2005c43243d98a921b12189c5311739005e1ec831312aa005c2a688030c2a1b5c76c43d98a622e7418983d911a91596249861520f90f6624c83d887ab0df4449433f88f63ada17ac2390d05005e1ea88030e2a0bd400b88ef203e232c19f42f5a03e1f6446c858905ea21b438a85550f4a3f2c2b290851085159646c858905ea21b438a85550f4e1c4c3d28fcb07aa1594419908706e224a47dc890c90873efc96688e48fb323642c482f510da1c542aa87a51f7e0f5443993090aca210a2c4c2f50a6221b219fc8d512de34248bb40278a662e72011c3ad0fb1007e19f9066802f0f544018589002e0ebc128885f189d005e013801f002e008c80748ef875e4022465c803050225ba41ec0cb04e112e60a9851687ab12e417a886d203e20f41ea848d14f521661c3905a8fb30cfc8f943c5878a39d2363c7d9046608dc10f8f148b1f4d3c826458187621b1a1ebcfcf09d90f5617a886d06260f5446582f510da200c2498b7687ab0bd443684930b1e216420788030b020f5c00b83d51d2e3a8c75a88ef03fa399a477cbc3007e1db437f84831bb603a46be805f0552022242cc761203e21622c7c3d50b1e11ba474c6eb0d65236617a849310d920a61b988289133033c236488d8a6a127c08d92c090cb0bd4436485f868a45ca427c38d11b12126785822b1dd11d2e9ca930487b30f641ea874a8b1f163c2c0860e906f34640154829800a09ca411c09d01f120561d7829106ba42fa407c38704ca06fa401c58f0b12) (ReplayFast.packedGroup 6 0x259a124c249114e0aac4694249853e0a9445b402b84920d341e4802b06b209240f281df069a0ba41d781e10d2a1b1c414829f10f90efe1c48609092a1f82132c61d01c24be2124c02b075e0eb41d883990b22099448488c9124a23841c2824905620d5c38e9291210e20ba132c5910056099494883ad075e233c00e802502e64e14405426584ca4c221d3c50127c109962c883bf00560eb43fa872304ca0e9c47342658fde1c4c01583ad04ca4a44408901f06e2212a132c7f50e461fbc015839905624dec132459180560ef41df8531075e0ec41cc81df0b22232445588a7070a4c243f78fcf0d66407c317862c8b2300ac1df83af0b220a7c466459180560ebc1d683b1073216441c4892511c20ac427682492145164601583af075a164414f88ce8b234bac27643bf8eca00ac1d788c3053e23721d3d291210e2032132d0872522201a015c02b06c20f1c1d3802b0b22160c34d860f04c90e9e0158361078109960f081df18de426c629826310ed08261a683c0805700ac30483a703c6007401281e504ca0d2c7dc838d100e22c41bb8173041109961d381e303ca0efc1bb8265078d0efe1df8391002a00949488145184638621d3c02b07820de41c68391102e22ac41483c9107207840f281df0daa1b4434788c311920c6c45883a70c5f14e463987ef0f4e1af43178554905307840ef8828902f182401542658d3620da015c02b1fea099440b85910b06078410f860f1cf5205e0ef85910b06183c736426590ee0e441bc8835131e14e42c8858303be09940df47fb83c607941c793bd27720dda3b2c2c30d931b5498046c5893a4322319c38f0ba3078c0ef82c9819e09c2161c5d1002a009416188ed102e0b2429d92e512824d4430a86c524c2051442881150c651b162c88583116e183c3048ece8593205c4768583002a00942ca866702961b2449942c3858614fc97282c906fe174493082ab100e312c46442c98586498415588aa858717442c18015004a16540a282c30cce1b14164884511ee045c3b242c98592046c08a885a859300740128e150cb22f7c3678b6f02e6245448b42c38a764b9401285d1002a05141bf93510c6630a447a82c3059231143fd886f18970cd47f94c45822a312a164c84518d214e43f7863b19310b0e0ef8ec705860b2247ac53b0ba223d434d8695101a3f4449f90d8985314ec97284af0ba2315462648f58b1600740ef869b0d2a1a3c7e888f5206a24fc26b90d910490b0e76682c31cd50b2630a890885870b0c1648e890d2e3b22319c53b25ca4d4470c8e13185218cc7074c2983be380c29d85d103c21a6c34a868f1c0a3f4470a8c29127e0b1418f88e6927f007401281748c6718cc24d8e0a8d93046c49f46c58ba2311440f46278b22162c36486270d8931d629e9296962b2c546ba8e79044639aa61dce751d260b0c61d4c738e263f3c91f8fdd1cc531ae1938c60925b07840f291208c5b182441c45d18c5a174496b888e8c5b17442c5801d0c5a0d44635892d093a158c34d84530a7a438c81a492d8ba218b41a8858b0b0624b2635c58b0b060274496c5f9125a17c49fa8c6a8ac315242b04c6b893631ac496462d8b16160c0f081df0c5a02742fc86c698d725049a8861509223e32316c58b0b06078400e802503ca077c0d681af1b1605442fc849d0ac64324367868f128218b4871817d259a0eac18d87f507661c8c94488d28c5b0054012853b0a7e05322e8c62d06fe44242e882ad110517461dc81e106664fd445085d105560a9443b935710f918b63ab87591f963efc3168c6b0a7a4b946344c6b9f9e0ee41938333247e2efc6398c6b0d9e2ef45b7884a98e70c940f091890d720544334831f0ba118b631681df1cc63a4c367837f0eb23f3c38987571f7e31a45df8fdd233a31ae43789d512c531a68ce89088c5b1d5c7e583490c5a239c60488fb18cf151c96449578a764b92316c7590e260d244ab8fcf073e0dfc0ef87331fba39d4367869b1cd64d443168e6e92af1d647e787571f7e2efc4ab853b25ca27548ce886e92af1d5c7e5885b122e14fc60489570936438a630cc9b244931766ea81aa98b73f3c3898385247e3f747784bdf90b62f7c4b148e586f6239262cc2b12451315e1cf8c568c4f0edc3134c57977e3f6c2c44c55804a007462a811511ee23b4977837d02ea23ec9ea81551f961d5c62b890907aa064472d4c5791da2dbc4738c2924453156422885b10a24bbc1bd88e510c1313640687fb102e312e4178c49873e4c1c9664c3b858a32223b2c1e1188a30ec3678c490a6e4ccc4768909073e1cec8898325185205440aa88e70eca23ea624c84510a221bc5df837b066a4d6c15582a50fba212c41c8cbf107d30ee62285830b2a12bc3338025002a051461d88450cb238a261dcc4911da417c38887131f961d649ea88fb1876421c4734c3b873e2dbc61d8909064a0f52624c6590b06165425786671c51311640693330ff5137626b8ea51d8213747194c439c8638fc77b4c3f82da1d9261dc1e119ca1d9261ac1e103ca30240e78cc911cd30ce3fa92a8985b0e0c98a4c2b8a964dda614cc2906560c9c40b4c29901a0cbc4764c27802a00940f281df05d20b9c3328146984b07840f286810635308e4558807022a20e2132c60f04ca09847364c2188f635ea60dc1e103be304e731821f1ced)) (q (ReplayFast.packedGroup 6 0x375a17dc1e103be0bec25fce81043e39d218cc21f046e3cb217dc2fb03c2077c34d909a85f707840ef8c1b04660bbe1138e6085bb0bec7e142db875e1fea14dc3492491097e30b903e84932c5434d87a282b7056c47641d58cae19542bc414787260d0c613402587160cb41dd4015873a14cc0ad825f02b6051c1ce837d03c2077c0ea829b073e005461f882f18e61d641244015873e128c1be8015004a0c941a483bb102e051441787570ca23f442878b98853730ac1da8151184a0c940f2c39f180907560f081e503aa19ec1da938f06920c6a0eac39d02b60df41cf81d5105e0d2414d83bb0666228214dc39f0a660df40ef87570eb21d747e587131f9e1d547d681d11f5e3f742aa815101b2042c2468c5c83ab056c1ce839f028e00741dc81df04921d643898faf021607541a486d718b5092698386bd0a660df41dd923f0f4e18dc2aa41d58a661d643ae87130eaa0dc437d88250162235c2aa84f7091a490440d415b828e12bc00e839d12060b6c12487a50f4e3f2c3898fcf1f5e20a4085865105de23ec0ad93d51019056e3fc81d502fe0e7c0e88fad00c2056c3e9424985b612bc14d82490ca2322416e88288537078400a8025021605147d783490e2230fc7e58fbf11f60e7c7d68c3511ae13641da86b91211092616d82490e223f2c14d82ef89463f44340850f17b213a2124c2db095e0df47d7824905bb1fe40f081d50fba3f2c16e817f069230fc47d839f03a23eb4030815b12a90b763ee8fcb0fd2203440381831f590b6e47382db065a220a124c24905370a6c47d42db873614cc1be881724461ccc5be86510eb21d7430280b10e261d547d7810b0a8245941f38bef11e223ec27b88d68537235c27b8bfd11e109262a09298828f160c2ca8667073a051c0128015029a092414d88f685871c4c3d3859085370df40f081df073e1f7c1dd83251106089c11982a7065a3b9c70d88ab11ce12dc25f4249804a00540a69333049214cc40f825f873e30b2124d33304922254199825f0666077c10f8e6284bf07840ef8edf1c3a3c62124d3330a660df40ef83250692245c1cd922305621ccc5be87570e9e097c63088bc828f00741ce89032666257200ec29b0492162c14d839d07720bbc33482c306860b74408839b07720b0c1a1832506fa0054012801d102e051c32882da85bb0bbc334858b05360e741dc82c306860c9400a8025003a051c16d865105ba1a5c644873b0c4e2112177c3190b160a6c177839c8c4f151c31342ef87720b0c1a1832506fa0054012801d028e0b6c32882dd0d2e205c6ad8d5d07323fd216dc3b9058607940ef82ef06b220e41dc82db058500761dc82c30a8e007429d84a30cca3f4482284e88c5b194431643198b160a6c1ce83b9058619e434682db864a0c6416d82ad11410b6e19283a10e760f54405839305b61d649ef8fcf1fc622f218cc82f0e760e4c18c458b85360ee4161834f04930e741dc82c30a8e20fc1dc82490b1520fe36786790c4d20e63678298900f0df4379910885374fd414d43198556201a14dc3b905860c64192829b184e09261c9835903c2078c124935105250a6e18c832507720b0c1ce829b055620e42c5429b873a0a6c18c449f893631d214dc3a1064a0ee4161801d004a127c0be81a9064a162c1ac81e103c6042c32f87111f7e2db414d9309119d162e0f281df05d22a14173449f874214e41be81e103ca348424f83590cd234d224fc1e103ca077c2c54319873a127c18c48398726232224fc37d073e127c41c81511809127e1dc82c3069e127a41cc1df07720b0c1a7837d03c240c49e58651102d162e18f831b02a20d640e782e70e3a042c903449f8b1616543438e911d0e0ee4161801d03be20e44b584d5206a3a0a18cc3b90586162c0f0801d004a16540f2849f0d0e0d0c613835902ea0c6241cc3a106fa14e441c449f87720b0c24f839d107e0e4c1dc884b05851cee1d0873a908b07940ef8844909707940ef839f0e7625ac492882f02ae444c422c10b022e0bbc3328962907f0ee4161849f073a0df441f839f108a232415388a0908b0eec3ab8fbf178a0f6c408473b86fa07940ef8539102e314439d483f87720b0c24f839d06fa24744b5935b104920e640b914f0e75127e0f08343127e0c7a150d237039d0a761978c3683a7074c425829d06fe077c6678845064e20d41cd81e1054220fc60283bb02a205843ab88611f963efc615862f10dd0a7642d81e503be0a743288659108a0d3c174839310f90a7642d853505390e761568834853b074c425839b053a0cb441a429d86fe3fac35841d386fe0ee41cf829d10d2074c43e429d83c20d2461f8861073e0dfc0ef849f10b6333c422829d02a220e214ec53103c2079418c90cf06b20ed441f829d10de0e74302864c90730e7c602833310690a760f081e5219e20fc14e93bd107112fe298839f03c207942a98da90f4e05447e783190c9a0d6430293bc893f14c40f081e503be13c42a98da90f4e05447e783190d622efc1ac865105d221120e9c1e1069230fc43081e503be0b0c1c98bcd199e0b9c174886f10b6042c3288535093e1ac43ee87e31f963efc3c186b9097e19a426c892d03a6038441f487d90720a9c41a483785620b3a414c53119d9205e84c83ba90170df4839905e8c5f45dc8a393048c5b042c9ef459189fe) (q (ReplayFast.packedGroup 6 0x79c171c5b3088e45042418ed683cf11f475b40859c2e021403a806d00f201dc71c8d871d5639fc0c0802f1d82216c21081e70ede083a042c0851d8107ae3188ed2810b404c0428eaa83cf01740434085810a39cc0f58d8718ee209473f82291c2e063c017805d03ce49542108e39099e022c37b862b1782166488741eb8a4a3aac22485b310d2450476b40859c2e0b8c75b846323de373c7558ec1010a03b46c3408584c200ec11a818f00be2fac0428edb0df241740f586991d210b8e70b803705c639fa23ac7d71dad0b8e76082e31b0e14943eb8b9b1d550b8e246803b010208d4219818f01f6000423486f91da64174536427d83263b0201bc0371d5609f46c382e31d3e149476582f504fa361c01b8eab05c63a7c292847485c70b8c2bc8eb685c70b8c6ef827d1b0e00dc75586371dae48cc22285fa8af30b8c6ef827d1b0e00dc75591ef08eb0a14765842f8c6a3b5a171c27d1b0e00dc755807305c63adc31f87d51d950b8e13e8d8705c603bc6e742e38b5a087c13080a30af109f613e8e9f01d60b8c765827d1d3e16b4018805d006e3aac10f868d1b9e11d46ef91ef0b410b8e13e8e9f006e3aac31d842f0c6a3b4c13d8bb71dad09f602e80371d56087c13e8ecb05c643f45d78ed71bbe48cc2bec43b05eb18fc75b42e380621cd482e82e314da373c2348ed284fb00c402e80371d56087c21e857d05ea377c13e920d0df21bdc82e862b14da082c769856708d247846e742f5806e3aac91982f51dad15f601b8eab0afa377c8f78eb708663b022bec08101b23b042198eb708c603c223ac21f0b5a15f453685a71da510be02e821f085e11d431587368b4f11942d0cb8f1d6d15f639786fd241a03ae2168ec0806f03ac01b8d8708423b022b7c4131d8107be31e86b281d703ac6c3803783de00dc75b40eb8b42175c03580310afa3adc0758dcf0d1a15bc2d382f504f63b4c6f08ed68afb00c42d085d700d6087c23d8ed70afa176437c86f720ba18ac536820b1da609ec88a40eb843e118c74f80eb0ec62f0a075c5d70c562f2c07545a180d63b2c2d0886f10ee361c31f868d0e4e3ada43bcecb10de087c0f78eb710ee18ec769846117523a7a437c86f1d9521de765872710df107c76047279b9e01ac10f87271b0e1cdc3158b8101d703ac6ef473780621bdc04447278b42087c8ca862b01d22ebc6ef45fb8c7e3b2a0f7c47d1bbe07bc0748dce83df11ec76b863f1d96176410f863d1da63b742fd869503de3b6c3939202806f175c10f80ef01da373c6ef8261006e1cda434c47b09063adc0768dde902313ac26b8a8685eb15f4859881081ab035417a8dcf1716385a42dc07500f2135a3b5c18f0312385c5c58e388ceb19d415d831c8d7f1a843b586a68c8710b48a6433b808a479a184c30f06120422150c37120422fea068c3b3267e0944148821110a2216c067835f06ee0e3c1bc80d12072190c30882a114d227bc29c833b10022a042498fb326661f843d38a7d0c0a1c4c64d87b510d10cee541903f15060cec4c983ab02a20c7433486bf0fde1c4c8b7865e86770eac29c811527ae444c6238a7e85430ecc99f825105220844428885b019e0d7c1bb837901a240e4321833b10de32dc43b8801073e29bc1508c0490ef14e44258fac90df0e7c400867b13ee0c7429884799096339219dc3b3267e0944148821110a2216c06780d12072184419d89f9207e4c140a887ef0fea0c7439186690d0245dc4fa847913ee126c07b44798a6241f423c887886770ecc99f8251052240e4321821110a21844437839f05e640fc9828cc50fea4c1c38887570e46220444286fb0cbe0f548bb80a301fe00d40c1833b00c24612437c539073e0ecc99f825105220844067835f2072190c1098a71185a266c0789007200a025c605894b04e921a632f8861a3f21504661936c90b70ecc12882911e7a40e2046c08d1ccd21461d9835b05720aec0638bf88c870e4c321482f813a06b2269c54b105d11e623c84d30dc1212e38e8fcb1f9e1e94422c64d0c7a155241fc37d0eae1d647e587131f5a06140de483d93b641ea41cc00517451456002851487cb01741f2482f82da4daa412c0052409207e00291e8903700148e0481180ba2e7a406c349187d0f0e1c783c2803f0eb400f480b8686227a2cac3650b29201e00291ca90031b3c5b747fb8b6a496a301c60b0c050a16221916885070a14141461b8766186a3fcc3831fb91d961cb93828e77080c53b46c1800a408a33fc3430cfd1a3601b8bf28ccf08e45b94657800a30ba319c34f2715189e1a492fa8ba30d1c7dd459586e61b022c1c5010aad0e76929875685b70ec4368829883a7129c262415b999e2eac4a34147910e154a00ecc810f4900562c18633028e160c0e981df03c6162c2e8839302b60a942e8839303be078c2c5801d073a23742ca8015119d074e0a388d30546223a0a3c58303c6077c0a381d30b1621440678271193614e41c987a71f661d9449d41d38b06078447782db0d524d420a3c58303a6078c0ef858b073a077c1be81472212326c3ac414783be078c2c582ad10020cbc19a8889028e220a0e9c5830c4e077c0f1858b03a519561db83768c4f077c0f181e11936174438e835926ce0a422cac37d18d5162e1cb883c8b0700ac45b82ad10ed15e601b9091212909fe1408ddd04fe) (ReplayFast.packedGroup 6 0x104769405780020f8474f404b8dfe0912020c27b005a39fc6f08f02805f00040758e9e805b01040178d8700023a7c0168e17007a012c6ef805900ae1db437f80eb010d015e025802f1b0e00b470b85df00023a7c02b8ed322a6067c2078e910cce39cc38680f080af00bc6c3802d1c2e000474f85a5244e3b02025c04b008200bc6c380011d3e00b470b803d23de3aac20b805f010e1be48128bb50111012e0178d8700023a7c0168e1718ee3adc21480571d22199c739805b00ee206c02580fa80b700bc07c4057805e361c8868e3900b6000474f8429008200b470b803d010e1be48128bb5014101060178d87005a385c0c681811d22443471c402f80023a7c0168e17007a177c63b88071ce600bc6e780411bbe015c6ef8dcf1d6e000474f826122961c143b38bd1084a3b0202bc44b22a63b4c02b8eab050a18c476b405780023a7c2b787d0808301c42ef87d71dae010475b844b22a607aa020c47b00ad00be07780e91bbe01c475b802f0082015e3ea8eaa808338e403080011d3e31dc4038e730b5a177c68682f3005a385c1f984111d82135c3e1402f8082000474f8c77100e39cc2ef8d0d00e200b470b910d1d22492c75584111d8208cc374402d805a133c0178d870f923b045d984d6805f015c75b80011d3e00cc214802f1c72016c0f08e7323fe48647488edb030e16a406a808683c300bc71c80571d6e0784045c08b1d2107860008e9f0b5a10a4019850901ab1be481283e0805f00b426785df00f600bc81a8eaa805f31dc03d85151ce64434748823f00023a7c02b8eb70852078402f80d5005e377a02bc02d00023a7c0f38d8700ae11047608eab09ae017c8868e91047e190c04440579d82079c6c380011d3e00b4267840b1d56105c2ef91531da6078463b84d7221a01ec748851500ae08fc0c98e731bbe07b411d41e7805a133c22587c91d82133426b419f80023a7c34c8ec117763b6a050c6991db500b6016808b8d363b72017c0d9010203e2016c08b1bbe00bc0168d8700af3a4411f82e30bbe454c76980011d3e105c019920d0df2417402b84831ce648c476b408b805e00b46c38e910bbe000474f8c7700ee1f5c28a8ed7047e39cc0458eb723de454c7558ed3082e017c2e78057213e0ff2045c7d71dae11ec171402f805a361c7488c77081e00bc755807f1d82145411f8e7300023a7c92280899db6014634a8edc805f00b46c3840f1d223b040008e9f006608fc5c386f90dee409484e879f062100b60f08071008641b401684cd0202112c222802901c63adc1b38eaa805b01c483685df1a1a0ecc63b88071ce6010c74881e100023a7c8ec831d057200a4016840f0896111475b8eab08fa377c0558dcf04662ea2016c04303c201c42ef8d0d057200a48368c77100e39cc76080011d3e038c42882e307e6104c2758a87164607a4565400198ee00bc02880011b0e00b4755842f1d9616cc2248ec122f63b6c0448e7f0bbe201c5f3859b00e208646868e731d6e3a4404f84cd10664f64162841909ae2c8a044c02d005e10bc7658ec10002361c22484cd09ae13ac71c80371ce647fc74882270e75014e8698eaa805b00046c3852500a500060448ecb014238e40008eab00fa404a000c02f01123b2c0458e7323fe3a4463b8051014238e440f8e7f045a0404760819303be10840cf8ddf00ea2e2c6e7802d0002495437b84cf0c56443c179817c833f02240f38eca814300bc0448ecb1d82022c73991ff1d22064c0408151035a028427584d7047e265a050c02f01123b2c0458e7323fe02040a881ad1d823a440c985b300a210f480991fb22f60fc400d8e7f1db612bc1168221057e2e84808814481170224765808b0eee3aaa045c23501123b2c760842100be00c401b8e7f014238e40c4808b0df21bdc82e909d22aa173c76b819f03ce377a0cfc28d1bc229b476940a1806e39fc0f0802f01123b2c760803100a20404886807b1d2200a45f0819f01421be476d870322f6111c75b836703c22e2c9008dce833f16ac0188be1058a08e4910408985ea067c207802f08c611847608dcf1da60224739823d03da05fc0c4820d1c71022610080891cfd08060cf83e9040200bc01b8bf11ce50836080805107ce118c22f87b721190806118819f081e3a441068e730402103c13e8000840317340cf840f005e1bdc37e862b0f82449c8c78e391db604041009011098109165f18ec0845f39cc38680848113090c1178eab00be172c0cf840f005e31dc63c85c10c6a3b5c1228dcf005a18ec0448ed30dfa19bc3e0918f1db60804325864908ba20e4361828b0c510916040819f0bde118c229423b9716373a117c57d033f067c19285ef005e45ec351419f805e3a440cf823b1ce5067e74880371cfe09146c38573045e00bc760833b033e38e22b9c17f0ae60d243c98eaa867710dc0c48994848b00bc2cd80371cfd08be017822f1d2208ec739823d044a361c2cd8e7e847717045f8422f805e0144122823b045e361c7398e7f06761704905813b03fd15e68248e7e8a4718e475b402f805e3b2c217c08508c20bd2171d0491d55021631d8ed280a73b2c29185e3085d00be70b80851d5610f42928d87005e47ec73f8037045239cc0299013241601f42578e39030203fc5e486f90e0e456c9384085810a377c2bc82e31d6d15e6042836683cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x218c82082ab117d0cee17a827306760e7c29c83d307a21434392871903a21bec06c80b1093a0274079433b86760cfe24e853d21c50cee362893880a714fc02943118a760f4c1e88311038a44ec872886312da14e41714311a1ca24e2185c3cd079e3a9474c843b21c90bd65dc86d510320a2c41883ab05ea0c061e983d10e7a4a143fa86310d790a2e3678bb884e709cc1e983cf07a20a2c27081611026200441882f505c50bee3fa92cc85eb20c41e683cf0a7214d43fe8821092e437c1f386150a363d647b2836d27690a2e1e983d10f0e1bb437087f10a5a4b94966883084e709cc14542e387560b1639e8c3285170f4c1e783d10f2e1bb4270815102c209e604e86c5035a0d2444582ad121d09ce1e983cf0a5a4b9424e809d0ac6157428c85390a6a0a2c27086ed0fe24b341398278851705440b081ad06921a5c42690e112310a2624b90df07ce432428c8c0d10a509f609a90df0a32449213cc9650a92410a139c9d510e109ae93b879684d30f4c1e7815509c10986246856284930e3485c424581aa47ca11ec3d107a61b8211dc38b0fc108e62a08c890ebe042c3f38d3b230108c65df87e70eaa1642117c37f183e33b2116d3cb206108960148145029602fc9c94221809e49c210dc84315ed085e1db9008841f1ad43f2420d8da21602105c6cf07b100e62db85fd0115005600a8038805f0054017403d802a00f2100c0151715025600a809483fb005449b41ef802a2dea0f6c01511b107ae00a8892819300540644017802a005a0f3c0151251050e00a814283c7005448d41e1802a24420efc015121906ee00a88e8837300543da419f802a19fa082c01508cd03ae00a861a81ab00542e440c7802a170a05bc0150b7d028600a80c6811700542cb4029802a00a2044c83903f9021e1db83b5042d021629e855d0a36275406692c5093d005617d80148057126407d401583c6077c00a802b111d00561558014805700ac042838f202209cc05888350c0a1efa042c1e303be1e54015405f9b26017c79582231b8d017e11e82251b3d016e1ca86dc80b3124c3f0405784920f12029c49d21c50146298928d177d012e158835680833f2c7df9189257e1ae201fc18b030e35fa01cc90d005d00de432869b1b1208a4740403386fe0c02017c5430b7e3f42016c0ff00c21b62000c02d1d96000474f802f08563b02017c02d1d9618d476b8085005a000401c802f08a200dc73f8e9f1b0e00cc0208ecb176e0a346ef920d0df240945d2403780023a7c020802d1d96167c91680391b0e000474f802d1d963b0401b8e7303be017402087bb0f8218ac37e8baf1e1a0f946ef876b1b9d00e6017802d1d9600e42e58eab08860bd201cc04100023a7c0168ecb0b3e00e431a863f1dae3adc142805300023a7c0168ecb0b3e1ef481283e3095e1eec84e8041005e110c7608eab0ba62f3c8aa8edb1c2e38e40ce842302021cc4739403980023a7c0168ecb0072373c01f822e808301446c3802d1d96012c0208ed300b239fc03880571dae00b47658c7718f216ec02293af03fe252c2b48269048217ac7488eab0d820c2c2418c310512377a02cc02d04563b2a02bc02d1d9631dc63c8243045608dc1208d871cfe39cc74880450ad2086a020c02d1d96000474f8243045608dc1208d871cfe39cc74880411b9e1f4431884751bbd0106017802d1d9631dc63c826b04363b5c0208eab0886148a020c47b01de3ada017c02f1b0e0104028c02d04863b2a020c0410f821bf43dd862b00a23aac0008e9f005e361c019802d1d9648346ef923305e23b5c2f584e31cfd01460008e9f005e361c019802d268e3b2a020c0011d3e00b4765859f21a617cc755802d1d9617342bc402f9d8200bc0168ecb00823aac2e580011d3e204426682791c2d00be0168ecb005e012e11b8e72805f01040178e7f005a3b2c000804504823a4476083cb239a166c26b84c9081a13ac5ae4041805e15e201ec043099a00a408284e8805f00b4765822b00023a7c0168ecb005e377c2cf8baf0c561eec916402f805e03b475b402f8bf600b60168e7f005e00dc739402f9d8200bc6c391ad1d56493c0ef8041005a39fc0008e9f007a385c8ff921900ae3b6c26784eb0b5212cc107806f02021dc4063902500bd00f6028803d0bb23b5c0178d87235a3aac02080011d3e12d40168e7f0bae46d471c804b1d2201bc085924f0ff60e4c76d82eb0b520ad4159922f202d012e0178d87235a3aac02291cd08960cfa01ec02f1b0e46b4755924f04b601040168e7f00023a7c83a844b1d6e012c8ff83cb1c2e3b6c01e8bb50ec61d9c84e8705041e11f426884771bbe03a46e780b7037606e439e87e703dd012e83a804b005e361c8d68eab249e077c020802d1cfe000474f8e9100b2133c275820f0ee21dcc812905700b6385c90c81011db6031c2d484b300bf2e4c6e7405b896a141202cce91005e361c2258eb70082000474f80571c2e00f40c880511db6124c80a40579d2200b473f802f1b0e46b475585d70082000474f92191db612cc60b8bb31c71012e0178d8708963adc8d68eab00da0d9a020c02f1b0e000474f840f1d82104c8a18eaa805f022c0168e7f00023a7c019802f00821ce437e8244808300b473f80011d3e00cc020804b0ed901060168e7f045a01740008e9f0066015c2b385a50416) (ReplayFast.packedGroup 6 0x1c134826b105509a61348007203e24f419c889c84d3001c80f893d1f6a4eca004c2610012001c13e826904f225a416d893c84d3001c13c8969000e09ac4158269054a0b5c1db88de84d3001c0a88153185624844af880b04d109ae00389d504d50b5e066839f06fe1aa40d88007055623141cb8ca3054a237c128837705ae301419a89048603077c22d802e84fb001c13c897284c309841d58261000e21ac1e783d10c2a1af43f986ef09261212130c00910c621c413082db10a50986438839f000e21ac1e783d109260c042ab827d10821e9406c83b7205212141558611207220ea004c009000e21ac1308009000e14c443542f582ca05a40f540098012001c2a289d51fb209e44af826984d2241213cc3d107a614c48cf426b92be09a48d5890484d30f341e983d10a6a19641354009800e00244158531000e20ac130c3d307a2467a11ec3cf07a21854249854f090900260aa80090a620bd2004c00710d60c4480f893c800f0d1411e82790012001c80f8870800f001c13083670011001e11e8279079609a4003834509e6254c5de8856847b08f41a2cc67001209e44b6907f0c22098413483d3079e0f44601877d090908f613c83e107c60f9411e8155106108f6004827907c20f8c1f28161124e0eb40a882690a6e0f2c1a2925706b608f418e43e584d214dc17a43e384d214dc004823d17e90f860048269000e13cc27a8953103a4c3440088f3273a244a1b3d07f06ce2fd21e5c6d50011098600486d504c10bee0a892b4847b19a411e400980124fd417d894286cf1844334836686770f4c1e8875084d309a400482791286255c49a426984f209a419d83cb10e20f8496b883087c3001c4a98c6712da13ec29c815505e90f2e2a4926c86cf0f4c1e783d1090a4cdc26f423d87a60f3c11e433b84f22594369856084d309e419d8269261e2592134c6d5038a0e4400383cf07a22ef42b1883112a6123427d82690f161bbc24380e124ea238a19dc27918ce4c3c4b6427984f2002417dc00705f624ba13cc6d50ac612341e783d104f10c061d4830085f70f3c1e8849104f10bd61e983cf05e90b167e787130cbe18b43af424f818e00a41f784c48013001c004824f010b126c0698084849f4fd4003824f058a0f2c42b42c5874214e4162424f87a60f4443889530a720bec9424009849e0024003853d0936438c957896d0676254a004c3670a7a0f8424d90e300110f8624d853d21c60c4400383cb12910026003800910c613ec42b400987a60f4429c875100121c4482f424f893614f4003881d255e093a1b3c00706ce207429f92e5049f1244127883086cf498429f800706ce4b9424d90e307c213ec1e5896c87c30aac45c43678a7e126c87183670a7e126c2ae851924c2001c1e780cd18ea4d0c3078585080a3a921b3d3f5000e0d9c4a289650797124412743678a7e126c87186dd072a0c4462b88fc849f0f3c1e8824e80130dfc1e883d30e7a1f9c35883a10dc21c743ae85770ad622442c480090f96196a19dc4fb062108f611e9216862309a436f93d486170f4c1e8927917890b161e983d105890c06070827c85f70f4c1e783d109221b843be863109090bde159834117ad08e61f382390ca2301c9f286050fda422a17ac23d0f0e1382144c6510d661814603427d879e0f4482881d0849f093c8ce4279a59a093e30a877e800f12740038562830b0f4c1e8850d0e4a073a0a1c15500a7185481f40078daa001c367818500a6093c43882790a6a050c42e4279873e0c020a1c3e7092e14ec1e683cf0016438c74a851b10c6422c0aa88e5017a38b4423807d0285093e02983d307a2093c601827900160f9c28d80cd205509e629f849d0dba438c1ca895911ca23e2127c39f0e3a1d640e793b30316061c1e683cf049d014e0c2885312860eac029893911221c8c17d418587a60f4429c838b0ea21b8438887570fba1c7432f905b17a61ac4843810b0ca2061413981550306442449a93df127109ce8c481cf073e250a0c2c10b030a46244858855124d06161e683cf030a0604127ce991d4a10fc6bf41638a7e1572047c6052031001e24b90c9000e002c2a483d307a220644a183ab25521fbc601823d126a14e41444007800e158c1e683cf1d5a10ec750400b8a7a410a003c39f04e6103c2a685770ae21b3c13c84cf0a0e1e3c3c6870b011e001c418866d00021a44005871d039e0544417400b87a60f44601823d0a7209f2003c37f000d00261cf85770ae21fbc38e87590d72073c8949108800f210c1cf800b0012001c2ba8615233a0aac7f7903f0fde093c0b182f706ad09e6367827306fe103c2a6800b000e0bd413c8507104e218c4b6878d0c2a4c6c3858fef207e23f4193816284f309e429a827d06161ff480882ab10110c2e7e480d9093a208a13ec83110e209f44b24279873e0f4c1e886e10fde1c740e78c0902a2136496c827910610bd61cf837f07a60f4429c82f50ea21b8438887570fde1c7432f9109039e042c192815109b206a496c883085eb0e7c180896c85c70f4c1e882e284e70bd4139833b06160c441b3931b0796014c4ac43cb8a7e0f341e983d10a6a1e5c3c184bd0976042c32c8fb1072e0aac456436787a60f4442e8c030fde4674145887086230c443628852862314fc24e90e30ac61b5449c430b86161274188430b8616)) (q (ReplayFast.packedGroup 6 0x19569518ff08c930d0c0f645fb86fa19242fd91090e22062c5f2464b86b24002324cfaf06fa17ec0c891088c870aac4fe419b8216066a31cc153074a15b2316c0a10ae118ae1b283910196162c9cb8c6c8b53154c28085a88c4b41249dd461ba1621392306c5e51909182e30a8619137917f65ce89bc8ae7060c38a456f872e15ca2b5c56f0ad501be33e806e817f0e9405f426b8a8209aa044c5bb011117ee299883e8aef18f42bb45f789e2259a124c3ad049117ce27a888c879f0e341e741ef876607ba2f6c38b18e5176e1c58bee8baf0df440b439b87161f7a012c39b004900ee01d872c8ba70e7c6d445cf82fe176a0f6c39303d91736298837f028d172e299837d028d15b608a9112899b0544405400d8e12003209ec1b1076a1a142a58ce90d520acc6c8813d025615b42ce85e502e213322e4c3930875170e192843a8b83045c58d45bf8952198c04544cb8b66132a2bac69109d510ee7e7843a845315d478d82291b5515d611f85748b5b0a6c67d443ba53e10ea2b9cca301ae15ca0c0c1811ca516ae2ce82708b53421c59e45a7830e39622d2c5af248d168628791008b3f1d4c83184528b370dac084859c8b33152c674437386e609c22cbccc31f29163631a8eb488071a2c6d584031e951616128838f254a40620bdc17b1ac235e40c88d7e8b0312349d1414f8e3a3f2c3898fcf0f4a053a2bec625228115e62bb8f8b0c6a3e3a2bbc6310c763e32081c1b30205100e0c78e1e80df100c03784ea8aeb089c6d0457384e22fc42b8c2770b7609c22b7d0630bbe321489b456ba05e1a3c2ef939109d515a629984fd1525159e21b842b1b5d15861c587ef0f9a1fd22abc59120422dc200ec01d1f65153e226804708a5129e159868107660d0c25391f305d6462c846453782e205bc061407d8946139403e90fa8a4b159450d452388ba3eca28ac7d9177d143688d8a852265142620687008a0f14cc2978a2e89d313a4272816b216114165a48a2d24562c6222ec7a70f621bcc22e44f3836643a2259c5ed0989030e25980c30051138e35482510ca9137e13b8275009e167226cd3d920922032268c3a10f4a329c3d844cf8a22475a266c2b306451316306860b011512ce259802889831a2434882ea897b167405744bb8bea17dc04544b59e96394c0c48daa896716748ba44a782da20ca1b4c37b06d111de0b58476845f0c9c32c822e890f12548404485840a0c0a241c4a30a821eb223bc16700511006200844e88eb0cac41b44678036003c0a541818302387a230c49707ce113a22fc67103750c2e253830a88bb0dfc91f910888a30e0c0df44478afe1632182c6a10d7e0c143534443a3f21322220c6051985102e1a89172880b1014205443b8e263ef2016c6ab20d5001e003802c83ab001c0ea442f800e1f4a006c0070019108e00386e6881b001c36c440b800e1e62202c0070dc90fce8428afa87cb0e940a9811722250f8e29c8bd285130a2435843e184722d2a1e9c6d125350f4680087a6879f0ec436892f4879b0acc5ba42bb9fe209c443982bb10710f2e3689290862b0364546417999fe421a083c315020e01ec0bc43c3847618c483e437790963eb40e880610a623ecc06e83110f4d0d9e03080db06231c4c18843458752124c070872a867718241c480588623001c1c585390cbe06fc07f803523c90bfe1d58fcb1f7e0bfc3a7430b825a4492180c34d27890b8e38e87ef0d724624334815100450b5e36a928284fb05446154273813a415211ec6652235001e11e8006812b199442a40098cfa19cc0454007801214e4003827d127a02544b9800907a20f4c39e87f525b219a428687250ea21d5c1ea82d704e60c9446f815105fa24848ec889d0666241216bc00704fa24f404a897307420f4c1e8873d0a1a1fd43928b7884fb001c04a897300120f4c1e8853906761cf43ee87f525d23f8c49088c5030b0e3c9434141813a0f9c24c8454817f0df40b08c04812b001c04a893d00120e2c29c83d307a21d4437087110eae1f7438e93bf0cbe421405888df19da442435982c70c0a203c48291d3118902560048539000e0f4c1e783d105b61b444b487510f021b8438886ef0e3a1bec60490850162248446f92b10cf60d1c83790dd0786146c3088485091a11b413384708013001c11e886b00120f4c1e8814112be14d40c2896909e613d44a7882b0ea21f7413e897306162efc490890506920acc1ca813325fe06a40d790bd02ca02fc04a427d800e08f4435814112be00240c2896909ea20ac4b0893d07a20f4c29a87510fba2efc32689050c1204cc65188c4830b001c11e814112be14d400483d307a209f441582d712e60b6c49e839f06fe300c0c2875903160eea16bc23d000e05044af853505c509f6003823d0282257c29a83d307a209f4990890484fb001c11e81a710d507261cb80cb039105060a0823d000e228c4354279893249020a0c141000e08f4066886a8283001c11e886b0a86050480e893c82830e7c11e800710d60504482813510561624472875712d23f2c7df908511be09e4966897284f3128c2a181b10d5219e4615854b18be139403e852b0c3e1884180426b87ce12649f2846c834f04cc8e792ff03d605ac04881a684c3123c2aa423d8a620f4c1e887511165002600482610a6208f2134c49325be4b32130c00904c2) (ReplayFast.packedGroup 6 0x1e9c7e7813d08090b8e29885c3034e0b8c2b082ab154a0f0c29bc63726090b0e1898afe823f056c161839f0a62170c08f85d30a6e13c49d8880a8ba70aac550411f8586069c17b811e8b870aac54f411f8a620aac45289fb023e2a62161c33b1535047e7d98533073e1e943d38fcb0e263eb40e88faf277e01840ac811f05850b8e17185248a6f13c46d481610fa914361c9839f0a62154c2e585c30f4d142603086e10379137e04880c288cf028c188437586960e340e781d102a203640d2873d0122025c1b59175123d0b8e299852f14290b0e8a580a30a1104ae04e8499019e03d206bc0d7025626bc1618ae509f214c45ff867127c21e9c5748add1f9e13b49b98a96858704ac06b823985b60c4c574414b8a5e2e7206bc12b135e2b7c1cf80d70d862b9206bc12b15be035c1ba8ae881af04ac4d78573141a0e7c33c853106fe0aac425829d152e074456e83971946035c06c8537076a119c57184ff092617343f083250c0a052c00984de825704ac11c8531079e17f211cc3cf203e0b0c27c84ff05c62c1c11c8a1685c713fc280834d203e0e3428685d30fca10ec38e82e3210e1e5a2e9c4ff0a020d341c685d30f2e0acc1718fcf16ea1f02286ca1b1616143458245d389fe1404843871d0f7619942a085db2236284a161c34d0a62154c16187a70f4a0d341c683ad05660f346628a1a858714c42a987a727c20e34161843b141d0b0e29893e10aa61d2454c90f50f4d04ae372812b05861f0c2e98573073e1d8450d45d38dd60e4c3db42c382560b0c1c985d30f8713e428084ff0f8615cc50b87e5942608f450a47c395f62bdc11e8af88ba71edc2b98749101614c40a885d28f6f284429887f1079a4282161c2c30f6e284437585010f8608e2375c5310dd61ff23e1c23d15ed0b0e16187b78ae61f92095c12b176214c43db84ff0f862be23dbc5310aa61e943d88fbf0de61edc9d98339259a299a3dbc5530f4a3efc9668afe827b13b4318863d20fa2a92095cc8b072a06c48d38bb1025614c440487b709fe2be43dd839f06fe04f414e8aee9013154c3d287a71f963f3c3f8880b1b222f340a8807b1f5a16743fec4ed15351fc69f08aeb0fdb0ab452d47d58faa2baa3f5c1610a2d1d263a48a0e881b10348f147df85562672161c9b315f20b0c3ef47e5855627ea3efc9b315362be442c8a108fab0aac54c4181830206340c38e008fa71b1c8d887528fa335cc6d581831acd1f3627c850104d62d2a220c6fb218202c42204137868619ec09b47cb9f9e1c4c1c586fb0cbe1acc058810b0c0a2dda3d9c7b315a91f0e2b28b0a8f8313b44fd47bd867626723ddc33b153d08e611c84990f761ef44dc47bb89f2140458047b78f6e13e427f8b0684731eec4dc82390f7b13dc4da47bb89f2140411c8b008f6f26dc27889b88f6b126411c443987ea10e23cfc34f0cca18cc94986a70d420adc90747998cca43e23cbcaef047a2bb23cac5410bb5010e86b8049008603c22a1c54b18be19e4310807d002913a62a58c5f0cf206e427440c187524a22017c5431fa204b4060802e85271654149424f8a82093a3c8c1fd025203223c7c3b50cf60d243c6c16525a51e261f3878921151e2e2518b888f131164237912304d514de5c2853718551e1e0e781d10f07037403083108ef7159c3bd43c58f461a6c1e245678f06159c3764783884a10c42198db28f033aec6c1818f1c211dfe03a879103e51df66e0912b083e36da3bdd3db1b7d1dce04c809300511dc67bb8df308fa3e1a3b7c2ad15291db60ee8afd05462a023b5c00f028905a60b4816501411d9e2bd9005189d1d8e03d81ac8e7b45740d24129857204a4956473ba1520f5239bd0db236203c239aca6f056229e2079c48d01e51cc61a4911e840b2c445a38205152913a688d84e8864744bc191472f86d60adc605439d873a0eea396c1e914f11cae128883c8e4f0ccc532472585620c9c9c442f5844206ba09ad135026a0bd40d44719876a4dd238ac09100511b3692f91b1035d04de1da906723e618343664127824e04dc014467582a23502316c67b076e094433a831d03760d6c15c862c83bb0ab41528a6483b7076c0ee874e8e170e2c3a547098c2e1faa383c6170e951c16152829f13451c0e29d84c68dff4d7c9d946fd87162f1a0e3c39517ee04ac0f581c68df30c9c05f46f78c6e3b1a376cf5f1f0610b46e042f1a0aa0bc473e46e992fe273409089be8dcf11542ee844e8dcb1b944c682ad13651b9615282a31325012e1c2804a8dc303fc21746df83620e5c27146d98d9e4c8a105c67904151b4e1568990827f04fc4e946c38a621dea35ac39f06fe0a72202c5310c990fee298839f26ca16221fcc3f907f61012346c7110e261c647df87a70fd24c1464f8554879b0d0c1e64485872249d21d1c2b107461212345c38f209d1a261cf85888297432c969814a833305540cc44858662121233fc4f9257119f61c892868ce7024c07a467187561dea324c3a90ef50dd62988564833f067c1ba86488cdb0e7c14e45fba7fa0dc22b9c37d0a660e7c2fd8553028e15cc6d442258f1213b20e0d2e9156904fe156899a820709442c5404f876606c41cb82510196067c2c582bb0382001402780e502060892096c13f025a199e07180e50051196e15582ad14910aee1d981b1072e094406582bb2071))) (q (q (ReplayFast.packedGroup 6 0xe1e1a784a90cf2317c310861f037616fc8a486a286ef08942a94305813a2fb409d92da85fb1ae48c4862f0cd2189217cc34f0cf2317c16f84eb0c4210240d642e582a20fe427042df895219e462f8c9103750ace3c987cf0bbe114a14ec7930ab61f3a095c6fd0f4d025604a82bf02b2067c04a82bf02b207bc2a6829d0dae025415f815904a2033c1598545025615bc3b283048567025415f81590726094406782770c0a0a740f082b303c219ca159c6d3055a25d44cd837d1956101214ec2bf060205620f0c095057e05640f081ef8d520edc64a8393019e07bc1af84e283df0e4c12880cf0bfa11dc13b85710afe00a20f0c095057e0564180854d0dae31ec2a682bf02b2025418086d7019e07842b981ef17621994761850104d608f615689f083df078404a82bf02b20e4c12880cf04ee1814138854d06021b5c0f785450ade04ac172830483df15cc0f784ff055a27ca0f7c37f0a05078604a82bf02b20e4c12880cf04e2153418086d703de2ec433281e10f9a09ac3cc82df060907be15f8159060211e20f0c53127c2154c1e88a26825717f48d480cd03c20394311409580b604ac298809503de25fc155897683df0cec4d18805073e0dda095c095025614c40f7833b1402154450341ef8a6215cc2ab823d15862b0427c8bfb0cca4f843d381ef156908f629884ed14f61f9c246875517fe08f42a941ef86861f2a095c0950a620c4c095833b1402282c1bf839f053a212c7d684cd13fd04ae2b9855706762b1c0958ac0812b0f3c04a853106762e744d64095871a07bc19d82f9012a2b6450584f917f614c49f087a7079a2af204ac6650a6219c450382b3021602545fe8ab9074e2b2a17cc53105f219c43d98a0a85f3281c2ab8ad083df07bc1898a0b0a62155c56a86650a82446c25186fd279a4282159c53107160be20f7c4a9057e056418982fd03de1a04159808b0d5a14da17ec4a70cca446c3cc82fd021614cc1c387110e263f2c3d385a8894f13b43ee87e71f961d54843859116810ace34082b3069a0e3433185b120d2129a339c97f004e274a23cc4791662052c59b447982a6421c7e587a50b222d5423c903e8c47126433945fd84ae038c22d80bd015d174e24c877301f203ec07280c88b871264845457f81ca1cba2adc5e909d514de15983af071a007c0118213042205bc3cd80038192000a292cfab0c45090e6b582431c9d0c6618c88488a1b0ab415489a289bf10747ba44d184a215ba0c0c1810fa1121e2d88c6288f318545aa4387870e14cc0de446581f21194078447784a20e4c9b0443b8afe15ec343442f8ab635c21f0c2ab134d0f7e1d888c6878714cc00e437581f203dc04880c885fb282c1df8a3a834b473c09992ff017203140f584770122069217cc68d03790bde04b871485e708040d6414f8716053a171c253058703dc94780fa847b15344e7886d0a020f8211cc097005106ae09382ec82b30d1406b413b8fba1f9c7e586f1039e19d432f412b8a9619e4615823d09461e6403e84e5208a41641ef411f8c120e2438340db8a660ea46d4932f0aa6018406d87a71f9e3f8c18840d7804a035c08f812b15be0e3c09d91a315ba4a446a586d115d104ee012812b15be08e4572412b804a0ab452c411f804a035c54b811f15be0d441df84ed15c21f9c80f88970de22dfc506411f804a0aac54b402b813a00aa012c0d7004a047c2988b9d0a6204ac1c6834f13b6286c0c280cf15ea10ec1d2871d0f4e07442aa80d9091a03da095c34f025606ac09d815b02b22a7a0d5c34f025604ec1d5838b0a6206ac34686fb0cbe02c40858375112e3f2c54e87a5090d06ae1a7812b027605661d5838b0a6218247f1868d0f7e1f7432f80b11f96042c1ba413b954a0efc7f18b050fce2e0c44b412ba3560cec4fd411f879e009606b811f02560b0c1cf813b13b600941bf83930a62153436b81ab02b21e7c585829b878618dc31e874a82b30a6c2418aee8277035c08f812b05860e7c012815905c604ea0acc0d7023e04ac161839f13b606ac2a686d7004a0dfc1a7817f195620a432886a10d4e19a40f890eb1f860cb48c3815902ba21ec388842e85c7120c5854025804a276c1c985310fda06ac2868561079a13c43d38555053614dc58741ab8a621492012c9db03560e4c1a7856107364ecc012843b0e3a3eb417e86bb14cd06ae1bf8531143613446558844826f0cb405f412b81ae047c09b82e30fda035c08f813702560bcc09dc39f0a620d3c4258fad03a230240a880d9160e464409d86650f3a137c0d542f381ae047c09b812b0a62212c7d6815118560ab4530412b85c604ac3f642e3873e14c423c880a8257276c1cf853102560b8c2788eec85c7285c1cd802514c504ae33c82f309fa12a44ed839f0a62212c7d681d102a20364171839b004a04ac52f42e39426126406782e285e70bcc1cf85311b5217340a882fd05f213ac8178f26826f276c50888d104b60bdc57c813b0f7219942418bfd026e2bec57b8aeb09ee04f217bc9db142223441c9825b05ee2bec27885f7027a1e9c1e68aea85ef276c50880cf11a2096c29884a905ee19e4575813d09fa2bdc24c82e302a2124c28b42e3a662133c275847107fe131209ec3a50a62154c6d4932f0f4e0574389831101461bea08fc0d702b6035c08f82c30a62170c17185d30bee) (ReplayFast.packedGroup 6 0x15042a686b7043618a436b860300820e1c6a5826101ab1e943d38fcb0bb60fca020c3490d7e194433081df0ebe03543ee86a50bbe01020a3c493001a0b7c29985550f4a1e9c7e58713028d0b961a28aea828f42140a342df89260034299833b02fe1554062c7a70e263ebc3d28fcb1f5a3f3c1cf837d0a660b943af82df096e031216fc53305bd00e604e849907ce09ac2e1846f0dce197401c42e587061e9c60e87b0859b23ac09e8b12849f14cc2c742398902037c06e87510846136c32284a083c70d040f640a39a2a03c2006c00d000e028c0b5c9db06a218ac38d41338472078a051c007001a04cc1a883cb014614c41c2816b0c2e1d2c30280cf237505ae15189f88147001c0068351079604cc0518a1b0a620e1406791bb0273181496541338146035c09982a313d5028e003840b001b001c808816b059a093c298838505ca17f47d987a50f4e3f2c7e78bbf0d6228bc32880a3027228c4604800d144d0b961a28a10859b05ac1278a1d000e07bc0ac424f82d60c4c51a416b82d614c4127829b854a0ab44f4424f8926001c1bd93a50aaa036415687b10de644241b4832501a227b20b5c16b044b0ab44f5416b82d6001c1c9849306fe1f840678ffe82d70a9406b40a38d52152c2518c2b02ce05ac051824e83c314e417241c58a6a4af2027c72b009d052e1c890be82570e3c8d140db81ae2b9a030c17f03c1009615f8024809305441664007800e0d4402480db0676052c299854101720184095414b8092036c00383510676071436880270295071602480db0f6a001c1a8833b01723b0c36684f718762aaa0a5c53301722acc030d3fb0a821c4c7e786fd00c217b206dc049000e071419d8531173a0f2c505406197421102028c0ed1a290126003901f0676014450280b9155a0e14298800700c20c4c56a82db15a2012427b822480c3001c1a8833b00a214c445d80db0aa604f454f87a5156e4a4492986d115a90146028901f000d014619d814b2666001c17982db0676052c1a88061140e014414d84950216225c50142f38676052c9998a0b02fb4b445df414d86ba49ca0a5c0b9000e052c1e58ab281e70bcc0d7406189e22efc3ee8fbf07960182024c09d06a205f444b81ad021605440b2814d009206f438887131f961e9c0e6855501b203ca166c351035909e61a890be82fb0d4444b809d273606b4080817c84e720349ec873100e216b4109827281a70e040f480d2844b04945644135869204d2092cbd50bed034e19482cc800f001c05c89d501a614c419d8aa90a2a2b02069c0070dba0d74451812501a603344ea8545073e14c411280d90cce4e8c246802b01f6024496380e6844b45d4014809101e106fe5aa93331641051e06b922b15f104a60b2812880ab2bfc1ba8b4e800f0154003833b14020f0c54d405580aa051c2998007044a02e419d8aa907060e9c7d987a70e2606fc0de80b1021609e455f84f7006a2b0a1d3c533074d0dde24987ea80ab0fe40a385330aa61e9c3898007044a02e41bb88b51552114495380b1021604f402a8ab486ef051c299837680ab17f433d839b012e0fbc02a813887f3001c0a385330aa61e9c2998fcf09da0e9a1c3cb9d166d051e0038476814706d41c3400d8cf60e6a003c007044a00341558541014603fc095c53301722abc091cfb3094604aa051c2ab017213dc05180ff8a66148a051c7b5155501869668a42806b128c2744007844a001c299800d855a0fe2003c4af0aa61e9c389839f1b524e840bf82ab001a051c1568faf277e0474051914b0e0221d4003400d80c202e432188a91f5e4efc01a80ff0246028c00643758752038424793a2844b0dd4112846786762b02112c3750a0e0894233847688f3141c9fe850488ef0cec500422586ea089428385530f4e0f5c560422586ea141c05c85530f4e3f3c38982252456115e2768aa8844b0dd45008a2f044a259a202c32709dd0dd6202845705560dd41568a5088af115c29980b905562ab4233cfb305ca1e9a22bc37d0a660e7c2e58da90aa60c940a887a70e2645bc0de4405880a0aac502852f0a29101605c8642828f0e7c1bd814706660fe615589e687a32e7459043cda55228921cdc34918e20ecc3c6802880ab498c02a43878a8214ac22d824e827304e41f784c886eb48ac38987a70a5e3eca14dc4f108ad07060e08ac682b717f42e9413b8bfa0dd407280c925ba00a2099c2bf02b104465fe8abe81730afc05c8158818b3f2c0e881db0a1102e604a815b012a04441a78133072a4bfc05c80c522ae4c9c48f4111867602541c38111067614c404a838b079a0b7c09d829b15a904ee1cf85310ac20e6c27e82e527661e9c19285550c7a18dc86086bd0276027456743cd82220cec298809525fa0e9e5ce8ac682230cec04a8111070f4bf417cca01029f0ab44f34111867614c415f809502fe0e2c088839f05be053c45d884b1f5a07449fe8508829f02541a7839f029e13c427e8fad02a20b943d3855505f22b2c31e809d02764302172c38b0e263f3c68281bc85bf0e7c1c58553274236a43d380610e261ebc23381be82230cec04a811125fa2b041a784f109fa2b0c16f8abe82230e2c19d8531012a154c3d287a70f0a1c4c7e781bd037e1ac4359810b006a168c97e88b515820e1c303813d0222194c2588ac3156a300c40580a705c9)) (q (ReplayFast.packedGroup 6 0x14c4003801d0aa6140c3d287a70c0a3efc7e786b10ca202dc066849300e200bc0418a7b038100be2a680070dae151407580b9094600bc340869d098605c43bb84ea817313b456140718a6201c43388054816f181402a8231003a18240668ac101070e5c7f84071a03e001c0388b37092614c425c805480e3001c02a823116aa151400e80cd01d62b1c1df81df169d0156189800d203e001c4e98055055626b202ac007001a007404a89c7203e274c1bd8251182200e63028058803b0c4c0068345000e26f406b801d0436286a00ec345000e00344de80d7203e2bfc4728689161e1d743aa85911616005424985831609005606684990209001e00380b900720252003c015000e0154038800d05560072038c25b001a001c02a8531002a01c42b9822480e325ec0628fb280ab001c808865b002900764cf857313f9005600380b90a6200344df849306763ecc55487a7019e1c4c7e79011143a155c11d875f0cbe326c58d86050ca22182003c0150436001c1bd8015066a14c43414007800e02e400a834514220e142988493046215543f08a7b145e1e9c3028a010a823f3c06786b104ea194446593e508e5005600a801d01fe0edc298800d06f6001c7d9849310960aac3d893a51f5a25dc37980d902a2033c128836922124b3c14880f112fa0c94038862c803b0054298800d000e02dc00e884b00aa3eb413e8082803b0a944bc4015800e02e400a8531001a25fc4e79333139a15040914015800e02e42988385024a00344bf89cd03c2033c1a28fb3092626cc3d387e10e263f3c3028275254e1ac4085865111964592003c00707f60072003c00d003a0afc00380f5002a07dc081808281eb001c2988545019a003400e86a9016e17f438b81f7073e152c33c8c5f07c218845df87dd0fce3f2c3aa81cf183215540a880d9091a4cc427580f509e61dcc20440b78a62145405b4007819a007415f80070222040c0ef839f0556003400e89a509ee262c19985cc820703341cb8b850caa040a088d011037d001e0928545003a1c5c00340b7854a26da041c2a51371001e00388e507c10076041801d002b19e42a581b10d52128c83084e508b2116c03e8015016e178c9d591a6803b003405c801d08ce08c40f0401d817214c40668397070a04f4118801d0926072457c4083825a02e40ac808306762b0a041c0b9001a07841c2853117fe1e9c3d48fcf0e1e1ac4328833b0172293419b867f0332042c041811083c30cec4d14159870a033405c839702b20d142498afb03933ffc3f04159817203341c28397027a14c45ff87a71f9e1acc3028397019a3fc45ff87a90e1e15140e4810b0172192433f833714b904f6006834509261f847ff89b2825b02e4006854d10da14c42a987a50f4e3f2c7e78bbf139a2d44324934518122be406c8b310576119a082c5c308b644cc1f3830b0ee6100405b40eb839204b415d40b982b20f4c05c901f001a0b6c075853103c204f45ff81050f4e0f5c4fe413d81720cec557410582b2003407580b903c2155c1c585310da219dc27c8bff0f4e1c4c7e786fb037a13b435986b10162042c4548aad0c0a19448b2813d04b20fb45538105094a022a075c24f0a620e14118821b1f6614c416d86d1203e056400687a50f4e3f2c7e784ed0d661ac450286050ca2421c2a0825913fe4dc42e88b45256219ec1a3835b0422433428c84a50d3e132c075424f8926003416d81f7203e14c436880b90aaa1e943d38fcb0e263f3c6048385024a1acc30489771342269c91f87f9068e4bc477841f7867626a20f0c0b90676267a0acc159203e07dc0f082db068a285a0f0c1e1043714cc2fd41f783c214c427c92e303c2407c15085310da213e43d38fcf09da19244fd93e126fe283a0f0c1e10a620d140df82db26e626e41bb89b083c34a840df41df89321e220dfc345000e1ef20ccc4f9033106de1c081e9066e0b420d4c6e90b82057608a811b145d051e5008a1d03d227ba06ad179080e01e407840a9956a29cc0f48b1280ab0e14298800d09260a9419d8fb30fc226743d387ab0c0a033c3898fcf0ef2197c676810b0ca218ec5fe9165136a0f7427b8438804b0a8433888e514690036003800d00720e3c1a883c106c60d941cc80cf04e209dc02a9281004a123407b80d903a22dd438e4025800e00e41c783cb04f20d441e08365019e09c413b8055250200940958c31001a0e6429993a30c520a0202ac00d000e00e41c7835107820d940678277073214cc23280fb01b21602020c1a9035a024406340398926003416f8041000e00e4054849900aa07bc29985550f4e326c800826d23f2474202ac49300a902a600380390bfa010416f800d0a6606dc19d84930aaa1e9c3898fcf00aa07bc23c8c9b20021d7c905835b04da1944220825901aa02a42b481e1059902a629985550f4e3f3c3af87130cbe0e2c3d2893116362cc416083a50a2e05743a793a301520c4206ac3490cf60e6c32781f701d5015629985550f4e015465981be80ab09442998555049e192c3d34041800e00e40068533092615543d387131f9e400464d865f0ebe0e4c0858651088500e60a38007019e00e42a082df001a14cc020805504361e9406a81df1f963024172421b8e9a00320efc67b069215043d387131f9e1bf43af85190882194438c83ed22821a8a020c533000e) (ReplayFast.packedGroup 6 0x53c50086d527ed132e50381550996014c50544cba7ea09a225ccd0d0ec61f3a258c6d1044912be22f874a8953117c35e44a78af63052217c4a7085e064c0c88d5e894f35ac726818f1bf91296825852489430fcc23a80da892b45cc314845f1e85124e0628352891f09b4155827c890315dc2bc86370c7e3e8a05cc0ef0956025c04893110b360d6c05c827688f30d6c6ab4473819e11cc2374477849e1c2c0cc4473a4164fa215bc2b7069e4d62233c60905991196048821888c7112402383f0807712dc01d4007800e4d3222fc00725a91176003873488af001c3b74205800e08120eec00703b911460038b428887001c8f54441800e4df221cc00719e9102e0038c388813001c4604405800e26aa200c00715450fee00389ba87f3001c4b843f3800e2bca1f7c00714550f860038b1687bb001c59d43d7800e2cd21e8c007168d0f360038b5e8787001c4ee43bf800e2cfa1dac00716a50e9e0038b08873b001c56b439b800e2d8a1ccc00716ad0e1e00389d08703001c5a64377800e24021bac00715610dc600389c4868b001c5944341800e2caa19dc007163d0c4e0038b2c8617001c4f042fb800e2722179c00713c90b96003898685bf001c4eb42d1800e2aea166c00715890b1e0038ad28583001c44d42a1800e266214dc00715210a260038a6e8503001c532427d800e295213cc00714f109b60038a8084d3001c5044261800e28ca12cc0071489093e0038a388477001c4334239800e288a118c007147908960038a948437001c54741f7800e27da0f2c007151107860038a1883a3001c58641c9800e2bf20e0c00716b506fe0038b108337001c56d4199800e2d9a0afc007129905660038b24827b001c581413b800e2b32012c53b093e031c012412d858e06444e140a3820a028a092c595052d048e35586ad011504463678111023b0edc91a411188be1b2a082c359237103fe003876c818b001c05b80c501fe288c5958b1723d602fa07fc0c5016e03fc003837f14821014515401d82c23f2c3a2801c81ff001c05b80c523d603fc12d839f014903fe003839f016a0c9c1558aba816b0aac052c53906fe4d245be85d70e661d5c3ac86070e26197c08e82c10e9e029405a8701054a1b6a062c007016e031407f40f58eae1d647e5878681d71e0c0e740c5800e02dc06282ad13ed031605b8349018a19ec0758103076a03d4199923f01a21c749b340f586920dfc07a41038556001c1568a5481d7001c05b80eb02060a9450c410384b60a94003839f161a236c393837f03ca4d240af87570eb20c447e580dd03a103ae00382ab054a2a8a062c007016e031408180eb1659040e1cf8103260e4aa40038b6b0df22d1a081c007148229143928a2a818b001c06280ff855a29ba062c007069203fc062885f055a036415580d114110316003839f055603143b740ff800e0e7c96a82a514324d5458840f583ca0bec37f40c586fa03141ce40eb800e2cac6a58b16818b001c91f83330e3a29549b380d0816f4fd415580b6817303bc94540b7817202dc1568a56816f02dc1cf849b019e03dc24f80fb01b24a040e88c9b0e3902e605b80b906fa033c24f86050189035e82980f6818b14e496540b99892196a05bc0b7055a27d205bc0b7053602e415689f881731c940a7849b0a7a157428d80cf011e127c09d802b00264b0c09482ad13d902de1cf89fd144a0f34067837f0c2a1fbc3f9849f1f9e1bbc302864d0d5e142c29a8651144209ac50f849112b5025603c919a811f14f444c4071876640e2030c00715622efc56940598ef6159c02c86ed08523d8a02cc435278100be95291ba804f001c6324025a28a132428c84630ab9007625690d1060500567e286b0801b001c3968aba800f001c0068094800f001c0138014800f00bc00a853327f60054012801d000e1c4c7e786fb09da4304058808f156500be01780150a660094003857307a100be012800d002a00bc2998565137d00be0038b210ae6271a00ac015004a14c40038b9d14490096012821b005d00960178533004a01642a087b502460034013800713c501660179333001a001c4ef8533003a124c19d85650476269c05b89cc805f009402c850109fe0e142988015003a00bc030807109260cec2b287e1140602dc51640618a6200540038061147500be1c28531002a00740178493067615943f08a05145e02de302803880b3001c00a800d13120e14298801d00b201c44c08495077e1f844bb8605007215944bf4071870a14c4030c4990fb20a2202cc531001a005428a898280ab3efc7e583ab22ee462498286b903b608e201cc0cf2031009613480250a6600e4299800d003a001c46b87a70e263f3c22e845121823f8c4e980b10c0a40644d64039a66a0dc2012c00d002a001c4c4802f0a8214c41c280251486154c3d387a91f9e1c3c35889f90ca20cdc88d8fd1033628ea012c3850a62001c0068015131200745ff87a71f9e1acc27686051416033c80c8024805f00540038a3f046200344c4401580aa018401790110cb6407c017805500c2016400a901f005e015403085310072154a02cd01f005e01540308b1b0b2200e63d38fcf2022115a00ac4f90a022c7400a8b18805f01541fd901f070a01540178501019a016401c81df06762afa01cc0cd003a00e40414059870a02dc02c402f870a)))) (q (q (q (ReplayFast.packedGroup 6 0xce41bf83db073605fc1bf866d01aa02ea095c13702d6055c0958bb1164d04ae09589d916ca06544728b4e832b04ac4ec8b6502aa066409b816b070a14fc8c182d7021602ec1d2832b056230240ca871d0e3e1d043a38a8b0596088c1814157825627645b28b6102ae17cc593415796ca04ac4ec813702d62d840e88b4f033203541ca837f09ea066429f80bb02ae0cbc7d8810b032e1c3c3ad922283a32d9409589d9026e05ac27a81990a7e460c16b810b01762ce41d28bdb06622a2a09bc13703a22d3a09bc12b16ca27641c583db06722a2a095c19916ca07445a7808502d604ac09b8a8a83a30664864849b033106f60b581afa4c204d20d4c1a906720cdc19d41a984da0cd41444007800e0b941b881210785001e0038345047105ae127823d0d9228b2095c12b026903d61cf80f4826b0aac1568a4e825702ec06a806524c202dc0f180ef854a0ab452f40d580ca0e7c06a80ef02560a949d982ab0b1213341928135155620042658ace826b49840f68a1e82571d5c7e593d5146e498456582a7150d03be4c092610556269206ac39f0556019406a89a5019e0d7c15289b51fc2270405283331329035606a871d27aa0ab454340d5873e2f74155806506fe1c4c37d80b101aa0f6c5658b2306be3f841528b0081ab14e41bf8713037a060c19c83251f9e43041cf8bdd055618c481f80d50b9229aa06ad3f5159d02ee06a80bb165d035636483dc81871b6406240bb855a29d2024c04907f60e7c15f80bb074e0d241dc8135018a0c140f040bb873e0ee41c282bf177e1fa437981a9077502b626c80c480930e7c1c2833511ca074462b9109074e1d5c7e58fbf039e054461584a9037d00be024802f25fa04ac0488215013a025c7fb83b106ca0d8c1a59291071e18a405680ef01da09dc8ba80c3024e473c17582b70982035434a84b2815b012404b802f1fee0d8c1a59291076207d404e838f0c660fc497e845f0c5204ac048821506ca05ac05d827701ee181406c80e7015a06bc24a8f23040a089c16e8278835f11b4296849108ed02ee05d812705ce0bac1378695090101260178ff706960ec409592fd00920b243a981af0bde117c067892301f61814246864105461f147df852e85934c2c06780f0805f0b2401783511ff20ec41c790bf0256470c02482f50ea50126140822501c201242b242c986a23fe41b2838f059100be1a88ff906ca0e3c04b80cf005d15e63fd928103fe31fc240456f8da2231a24ec539023e0d9a18bc49d062d15a615682608a2f0dfc1c482cc86f70dec19d837d04710dee1bd838304c1003600683e0852f0d6414b41cb874a1d3c12381ca89bf18ac81644d3876e06ec1494305a7b2203434084d3060a412221bd085022a402a21ac43709be10d428b8db88a574974021436f82461e6a18bc52b013a09a407c40438cfa06142bc80430cd20c5c0fb827d06de089218bcfb90ade0d1c02181f10afe15e433483170ad115fe36682e11cc50c5e7dc80430ade0d1c0f887d3062e0b84731925f21b115e633d80428ae718241ba456f875e0c948b9871b008619a47dc867b0ade15cc2bbc2250552066a2b9c6b90fde48fc0a782a903ed15be11c837506de0c4a2b4c2e5080a0bcc1b7c36f1fc50d6e31e87c680870d1c02141f983f2436c02280fa8087010c85f835d24e603641d9835b063a05442b283c90daa010c8b98569041a066a2b4cfb922e60ecc38d82a90aae0f2c1124565a5ee4b32021c0430791157e81f819a80870ecc38d8fb9217e0d6c1c7831b063a0a3439b85fd0daa157c02185570ac215942b3c2a906e9159619b8e631c0a07a408a814e8ac30aa4202455f83fa1e3417b80f0846f08dc11982411e0d08de7a682371ddd156e1d992aa8aaf09f415081f723be0a22191c3b3064506a614080db066607220aec1a902ba28722aac1911d05154e8b0855e8aa315442a98e3d031236322a9c18b032635a22a8ce411dd6061c6c7454d8a9a395c79d81871b7115362a68e490312368a2a6c18b032635b229dc32f066a0f8223ac33b076a11d41eb44a187f612841d34345822e0d1229bc33b04c24ccc1da4533822a1f1a298c37106660a82107c20f218114be1f992e9037d14ae04e849d01f50d9e30b9309207e3f1c1b387ee8a4b392c6d281891e7d12de070861514cd04b66ca865102160bb46c78d8d096e04b2291c60108e1145e26f841b1b8514567338f212702366a26fc437086a10c420c8dba886b10d421984de8a27072435a83f2886f1df4895843708423dc2047c49b011d142e71b8ebd03163a32284c511238d141e961849e89af135c7a48bad1e7514160c98e328913185430c8afe8183038424480c08a07144c8bf4501899e438a25ec53d238a4b221c8c091012e03bc07684bd05ed0b5e1c882d688170a9420581e117ba036a27fc48f055a13f615482cc89f302842d244f787f60a7c20244f186760e1c8ef82cc84130e3410444ef89de100415282cc89df0a7c15581c889db4ba41eb44e98c2a0962271c2a3053e09f2270c6952795136e31f8f90899b284c9308a9c8997132c02d814e8997132c1528343055a291c13e92530e221f7432f86fb0ebe430408580b10ca2181417688cb093611ba265c4cb055a294a265c2ad1a96292a17cd08705a109a607480f2829f0be40a7897725ae09a20a7c2690996) (ReplayFast.packedGroup 6 0x684988836b06c602e4048829d006a025c0cc857509d61a4c18c81ff0ece15e20e9c0ff069e086c2dc81a103460c9402780cf0bfa150417b81d3255a47e423c421b833213f4156819986a209b41a7845d05120684192828503ee031401a82252452086c25193490e761d6433484cf03310a160d188a284df103c1fe4043885a010a130c5f100850976215804284af1244021424f8852010a11ec427008508c62198042845f13ec02142238842010a105c41f0085081620e804283f7106c02141eb8832010a0edc4170085073e20a80428387104c02141bd8822010a0dcc3f7008505ae218804282af055c0b541b7893612f2062c3b90189020e0658082835f16cc23141998a721bf2057c3e31b324b32052c01b0ed500d60cc8034807b10940214035837a152c16d8679035e317c01e80a5006a14dc0dc90fb094615045f4403584e600d2052c39f037a06bc01e803500fa19e405782db06f6317c2a580a507760ab42c483250542123c0b6862c814b0e7c3ab875903b63f3c5df87571f960e7c05281cf0f1608c201ac2db037a00f41bd81af076e00d405a839f01760eec3ab8fcb02e20f84843837082e30e7c1dd875703b605c417d8bdd07dd05c615887570396029417240b586760f5c1c3863904c100d601e81af037a0b6c01a80b50886013a05ac171007a06bc01a81ed016a08c411783ee816b05c40d78035016a4ccc19383be82e30b6c0de803d06f60f841bb8239014a110c91140b5873e02d203ec2ad0511013e19d83d7076a3164130403d835e06f416d803d009e01f439584fe82df13f4136407d80fa404408d86b505560b4208dc2ab080902ee29d80ba80fb11d41c3404f98be187c2a5867913aa43ec03e8fd50a8500f60d781bd05b609cc0278387067609b40d4811b076a317c30f854304ae038c33c80af0a9643ec0b7803c823719645df811b059e1f8c15787430dbe06dc166404f835e0b6c02780e5855a123a057c17101ca0844191403d83d603c407b82852262139405785110ee600f40e141ed8a6a14e411840498092036a0f2c1ef01fd076617c840483a315a40fb41bd83320b6c0de81352645073628983fa826f04dc29241bd833206be16d80fe8333082c367867924de06641458fe5099d040608081730d0243320ccc5470aa5065e30a8224832b1c143ef407f8bd601fc2a39034824329f44f7812114d105162f38145085d004e009801b013d060e050866701ed05ae7a786371e81050e0a1813a82bf02842d5415d9c4618fc7134137826e064c2d341598042006c07340f381e603ea02cc05908aa010a075c0eb055a173a0abc63f0c6a3d0a0a2c1830316061c6b241438c7e163209ec13d1d6618fc762413d8c7618f4758413b8dee3ac209bcdbf031635ba09ac6d701fe04ae0f784fe82233a4c7618191032638645d98d8881eb0fd402140ef87be0f2c00692bb0ac1003600692bb0acd00361e582db076240b4077852b0cee11440bb80f50f9e006c0078145257607ec088800d03d218e40a741119bf2045408840f587960b6c077852b08a20ec481692bb066e03d4088c2a9029d03d629c83e30c7215b438883551f9647d40e68315001903be1d8902d01de0a8c1f9863903c103be83785d10c1a2d12075c17f02b9037e23180cd01f503764658274818706a4298838681770bec1938370815b10ec646406588a610d4021c06500860e0429e931f015a05ac29c838b0086019449592cd1f9218543f780df01ba40fc3a586090621010e02186d52602010e07580430176030c16f80ad02d61b440cc90871a960f9438e839b0f2a0f32075c04301760e9406182df02a6057c056816b01de066424e813d0ada0ebc07540ef808602ec1d280c305be02b40b5853907620a641cd93d701d7231c0ac4043815a05ac29c80c305be057c021813d075212740cc80eb21120e6c9eb884f02b103ae056816b02be010c09e849d01d5030e061929081d71b440cc40c38da21b54056816b01d63f8c3ee86090f7e0e2c06180bb0332097417f40eb805e04ea061c6d5005e04ec056816b0da206647f187dd1f7e4c24021813c815b407c03280c3015a2d22061c0650702126c2a292af21c604ac1d58b4b1146042c02d8b190a6a19645d38085139502b603283810936151495790e302562d2c4ea81431395019603280ee814b0aac07a4065855602940568acf00ca49840b5839f014a04ac06181d9164e0b145ee875913b20da409b40c380ca49840b580a50726067c37f80bb065a2a2a056c065035e02b43ac813500ca07bc06188010176164c1b489c0818707bc03283b9018502b60b58fcf2182181409a806509364744056847281ab0e7c0758c18815b0fb408840a5855602941be83a10c2a46743f787af1f921e0c81f40a5837a01961dc806501aa0a94052813d0176055c155813b03c602b20abc2a5027a055c06a40a581aa0a9409e80a502d6055e39582ab02750296052832d03c902961cf82ab0276029437f839302b104de26c80ba81ab0b7c1bf80d50736055c1ed40d5832a0f3425180d5033204dc342854b0b3230ac0b8861a832b04dc06a81990b320b7c0328c5702b2202c5e6816f02e21794155813b01420d7c90d413785be1ad405d40d585be04dc06a81e4826f0b7c09b81578672079209bc843027a0dfc1d083bb0eae3f2c7df82fc81ab)) (q (ReplayFast.packedGroup 6 0x3fc00a8457002a0aac0e4805b017611041bf92cd0fde1fd43fb87af0e461bcc9d980d506d20c9400681a50e560dd20e4c1c90029016e00a805b03930ab413c405b802a028c02d801481470ab414d405b9a96115a00ac3d703820054006838b0a72016c1cc816104ca072430a92ed0aca1d2c0f680d90c0a094406780a280b700540e080bb00b60ed400a800d0a720e2c0e083d703be185497687ef0e960b347e78605019e2efc19d81a7a3a603fa02dc00d0a720e2c1eb84a30a82120c0ef861525da1fbc3a582cd1f9e18149f486b10ca247e42614015817600544ea83b4802b005405d81c1034e0cec5df82230fb9005605d81c107ae0e6413281c90e56145c0e683b50a6a005432c805b067507364ea80bb8176070430a80bb070e081c81f81c082bb404427f40bb86fe0a941558231039a077c3f787f50fee3f3c39186f303b202ec041860502b902ee006900107aa0e4c05d423183820f4435a82f284473efc0ef420782a60f5a0fbc28f01ed07b6168819b1a960e720f4d2cd0381013686380470099078606c838305624a543358bc5060e1fbc10182831f9e0a447f1840083bf46742764187810207e40c3850483bb08c40f5803d1b59076e0f58e82809b013407d41cb83961c42060c153018107560a89111060603649c3415d8d6614b438b403f8a9a057409b8205007e369a0e8c3b50be60cea0e3c22704663b8a08dc5d90bf249ac8858067023505f676a8e8b026a06a208ecf6b1efe076c6e5403180621ca48fb404380863d746d782231ead010e08e804303b63dba08ecdb7038636fa08dc3d9023a31fa06fc0df203e033424d80f701b214fc38b8ac30c12016c58e86dd06f230045ac83ab02fa1bd45a8811b04ad037e24d853f0e2e037c08d853f0e2e30041bf8085038e0aac56c82570c2a014c757818b1fdd071e15589a881bf033429f8717036e127c06f82670285060e0a98b3281bf16cc06f41798a7e071a0b7c2570515057672b8e59040a35c2099ce090aaa3a9208dc0cd03bd04666c48ea103b63ab208ad1b1249e02b492641119d423b0c0218d88821f060c0ae40e581ca043c07f819f02dd043e072867b021e03fc3c78537069231c42fe813281cb07740878035018a067c072410f822a1adc1628035021e0dec00681a90221045607f86b7058a00d4087800d06760e6429b811509e20f8c64487c704a21c4432886051f964d1406c855b27d2033c078826b24cd04469a487590e260f6c1f18340821f03fc01a81ef0686046c405813502210126152804881a70e1c0e4833b12a20e62006c1d104be078417f83ef001a08e497e82e502a60ebc46386d104b213a481f400d84be078400681a1029e034c17283510796096430a860900a61d2c0a881ed0bfa0102069c2ff07de0ac412f81e1074a0ebc00681a1029e08ec195815302f2421c0e5871d0e3e1cfc1ab8747049a092c18185d503ee0cac15881e901a6081c16581d50232043c211425f85fa003601782e5071e0bfc173800d06020d340f0825f26260962006c2ff005e0b9411c800d03c207dc1f782e7210e4acc1d1400d805e0b9418282590da200340fb430585fe0fbc1d2802f05ca0b9c1d7823906560ac4843871f0e8e0c0c1018d1a85ff0bfc29581e085ff061417ec29f029d02ee05d82af070d0bd6173817f08a2054c17a810b022a045c1f08799077d0bd60a982e702fe114417a83e1015e00d41e842f58f8e18241688605019e197c3888fcb23a642141f942e782a60fba16ec6c905b90b7e07a82571ee50b7616f82fb05ba101480f82e525da0b2216fc2c905ba101416f87ef1f9e407c7f182e485bf4c2429583fa85bb0e3c18582cf05ba4a1c17d42dda03e0b941c580cf05e60e3c5e287ef1f9e4304302803904ee04141fd82470c3a490c16dc20906e10b5e29c811e832b1c140ca89b2859f1adc164c13f27ea0b1609f82c502370b2408d838685931b4407782a0858b04fc16283d3070e0ab415042c585420a8c1fd413f827e0bcc24d85630daa0bca15fc2ab12fd0ade1ac912c855f02ec1eb832b0675037606e846e853b0a741578def03d637aa157c16b0416379a14ecded1bd207ec6f84299a7be4f0c381428b81ea122a13ad00916d209d2142c615150509768728eaf1d72086c0fd8ea482bb3a6c0ae8eb8843745e44b780f881af033c24d80d683f335e474381891c55074e5d591970e1a409a0e2cc310ec608520d1d309044902fe16682d1073a02fc0a741a187160e240a7419986ca4a2c082403b86a200ea090c1211d4e3ae40e18e9a8307060c11e825d1d5d060e74c816b1d2d057601e8eb082430484105825d1d29048675281cf1d3103f677f8ef903863bca050c12114d229cc0e28a7c8077028424d85632592151c2a485190122025c04e853d050a06840d1817f06920d3c34d86970926131c01d80b98a0e06da01dd179019e032407481f901fa04246ea836306d6345431484890ee23b1c26d826100760572050c34906a202e404881a1043616e40e9834f018a0a7401a80970332167405081830aea13ac349828b0ae20d643b380fe851707fc18c4183843602440d085b903a60d3c0628097013a49949988391030603fa05cc0910342086c2dc81d3069e031414e8097013a06640d180b9051646b4178857b03fe426a145c1a3043616e40e9834f018a) (ReplayFast.packedGroup 6 0x3e29c838b059204e40678035002a0e3c01c8105205e0f1c7fc92150ae9001e00b801f0bbe001c00783ad0a560d1c7978219190a1c6c01180a500ce4dfc0c084f680cf177c6428f2f0ad6019c16e4023909e1a3c011400f800e007c93483af0ffe082400f85df0f9e003c03d81d7002e02942ab856100ce0bd471d40678d360512007c01f0bbe1f3c0079269000e0c040678584800f005c02e80c3000e3a4c00b805d018607c407f8007003e1b5c01a915909fe019c26b810702ee1b7c065406781460e6202ec0ff008b13fc009c19f03de0052003c00700260d0c09580148027001c8f6801e800f13fc07f801706a6007c10886990d36004c26880cf04d605240038e188027005c00f85df0bf216cc27c80130221005e0228349003e035403380d900ee01bc29580e300ba027444b81ad024e005c0988151018a03942b281c080bb0174037c01f243e019e00f80450692019c2ef84650bbe32140d64067808a0d24037882f00bb007c022834904220ecc29585df0bf2019c3c6805c80df0114037852b013a03c40b484fe80df007c0228165042214ac2ef85f900bb13e427f4045803e177c02283510971015e16881610739011627f8015003e075c2ef8045064a1a6c83892690f261f3c043901103de003c938803503e2073406283d70732058462182351ae5011600a801f03ae177c02282510e560edc0f78c3d0f9e44440079271006a110c0e680c507ae0e640b088af1ad5011600f81d70bbe1d8c10e401f803e01743fd807d079e01f400f805d0ff608241d78057005e01141a680b5013e41d4190857d00de03bc16e40b5803e01743fd807d069a08241b1805707260f2434a82eb0d1e0ebc7dc802f235a112c049904509d60b7422886290a1618dc718407d80ae007c02e87fb00fa067c07f407d80ae079400a405d80ae404403e80b501ca1b5c25f805c816b015c0c2807d80ae01f41c780b502321a6c93a845f19b9046608c805700fa0e3c00f8ff9019e066208cc07d04120d3427083c8816b015c345807d80ae404400f801500fa027407f8251076e0a44074827480fb00540068439071603fc1db81ef016a05c403e40ef88be142a076c29b05520e72065c0e50dad015e02484ff003e493c27180572522032c3028631026a0aa4200840501de14ac17a855e819713fc02b9291019607c402480ed0ba200d4106845102ee2e4472f40ed89c600340a582a903361004202852b05ea014a02bc4e30196012400684ff003e493c34d86d100ae03b4777814b0b5e2e4430782a90bfe4c5c20040ed89c6181431e81351cce0aa407688150801015e271801f249e015c30282630c7a04d4200821f1e2603b440a405789c6052c154821f08023c5c1d785af00ad032e024800d09fe032c3688119046609f4112838b0a72098c0cb874a8233003400f924f0232027408e9139038e052e1128197120d047600f924f0c0a18c409a822724d63b9208cc01f249e046430282ef02690466271800d003e493c08c85af094e2e4430785f90bfe112c98b8e67037e18dc4834119801a071c78082a103221f1a065c3250791012680f84fe804f0124013405d81ca0034247822526ae00c202bc4a71722111c149403787160cac15881cb07c500c61608281093a089200fc01f006200dc02b828100ba1a6c1a684df09c5017602b80370062007c006805d005e0d1c1a681a505410176271828080af03fc01bc01f0062015c01b821704fa18240654037803e00c402e85d9006e032e34d805d1da9015e00f803100ba08940cb93050fde3f3c34d80570bb200dc860800d090a057201bc1350b6a00dc2fc405780621a6c00f819700ba0a547d2863d026a3e4c01b91ef00ae047202ec6050b5e01741128197260a1fbc7e790c1001a13445cb815d172217fc98b405d8b5e1a4c02e821716d206ec34c82bd02b50176253844709a500c60188605003e17bc065870d01f603c4246811900ba45cc7fc82810762068c384822482330364302826d091e404400690c10fba3f2c60c40cb806216bc00f80cb091e09b41cf86050232003464d87bf0e3a02c443f80f082332e5c12a858a8197007c1e4805d071e00bc7fc8185203e0a841b18695001a0ba40d2405d8792007c02e4031803e046409a80310792032c02ec27d09620a7c140814b0a56003497682788063007c08c81351daa1a547688e6d1b063a2c73d817d00ba00c209ac60927d209f208cc135019e46ec0d3801f026a033c07880fb093207448f791f90231074606791bb020a404436b80e5006a07940e6c37b04da110c07f8289018a05c209ad259003e123c1e4838d07820d8c34a8486819746ec05880cb0f7e003202bc76923f2232c1a680fe806f126407d80cf1881007e02b803704520ab415182a9003e073436b80ff09fe04d401a872b02d9073602b803704520ab415182a9203e007e34a868f001a07340e8801f278a0fcc20085c9005e1c7484383fa83a347e492c822122e600bc0c284c9094107362da86d701fe13fc09a86b7006a039410b92710a6e07340f39140839b0b240bb843903f105b69cf816c83930bb45d9822c834b09e431c828882db0e1c0e8839881ab13640b6882e81771774178405b85e60a940df83f906fe0e7c00a822506720eec3ab87591f96306406c805b04b60aec06a800c80b70894153819a802b))) (q (q (ReplayFast.packedGroup 6 0x3d8a06fc0df1ede073c7c140df837a08f47ba40db8466090407e400781be001a06bc179000d0356980800681a7074c00340cb84ba001a061c299000d01fe03f800681830cfc00340bfa04e001a05cd197000d02de05c8006816b1b2400340b3862e001a058c501000d02be9708006814f058c00340a5836e001a051c509000d026e2818006804b0094003408f811e001a04ac7db000d021e95780068017002c0034085810a001a041c49f000d01f6362800680ef026c003406fa5ae001a033cffd000d0186885800680bb4354003405ba192001a02bd02b000d01562a3800680a7152400340518936001a027c497000d012e36780068093158c00340458aba001a01ec53d000d00e601e8f32806f4b240034035806a3a8c0e18e96806b07ac01e8e948063001c2ac840703b63a12016c007013a025c04292c901721ee405b401f803e3a8c0b58ea6803f07ac1058eb0802f0b3c00386c9000e005c09f849b005a00c47e4801f057d00c60038017093604fc0a78fc9003f03349954017800e04fc00f80170936095c018863b1d6100c630a8906805b035c003401f800e0cfc16e801f139e0ab44cb401f800e005c24d8143003e4fd45dc836d0b8e00b400084d5275900be04a80f8803f001c24d833f05ba31d4067801e805b3a9c31f8ea2804f001c2f2853d0cde148c0454017800e4fd401380d9002e18447e3813e804f005c013800709364fd407c801b8892007200bc007004e005c19f815b00364ce400393f5027e126c30a8eb51d5211f47e34027800e126c16492c90a8e4c7430a80231d6a3af40f58ea88047046c00340219f3e3e4c0f58f7e803f14344c582ab1325005e16780168027004c14a401d800e14f42ec84a480271a3c0eb869b0766191c0094019800e126c07d8449036d005e003860b0c52126c09f8ed90032005c07b80d91f8d006636a8006802f033c0ca4015972a001a009c60f0b5e16dc35140119a5612d40c9818b1ae5003e039919a801b1184003c015203e003400a80170a560ebc00380110026003c9288313006e0f4200bc0070022003c00b81bf01b60064057800c8033005c00a80110026003c0bf867d273e128200bc015203e003400380110026096c00b8015203e003421b800e802f0ddc1b38312802b001c00a80130032070400b81b1072e03fc12883b31a36020c01682130989006600380150022009c003837f001e05fc02d80150022004c65f81a91005001e009800726e64044072400780261a2c007817f006a05dc22880110026001c157801904a20edc1a98e4f0c7e392c02890110486073200cc00f006a00641528512803300640088013001e05fc0b640198022003c0bf800d081614e40694011803a03fc008801d003207cc00980cf001e05fc00f90ef058603c424c8320803f06140094019a03e004c00f836b06ca09541a688c703ea1b441228018803f407c00980cf06be0e4c13880050492007c00cc01d0c52117c00e834d001a003c00382f5006239741208e50802300740098393001e05fc0038011003200840da825302be001402e8249203e08540b9800d004618a422f82f50062391c1158e5c8047017400c802100260e4c008815f036a094c00fc3b10cae3fe200ec3010089004e024800d003a004c00784ff0a5643043ee8fcb003e0aa48438278803f0be4007401d8206007480f8466803b00340098103001e1824166852b075e0bd41688053006e066c2b78374802713bc009801d0c12007c0df8023203e0032011c3890c12003c7f185390f7e1f1c3ee80b3021a045c02a401f801e0ec4368902d118e003429980da803b0a7c009c4010812040c166800f210a038430c871d0e42407c3898fcf0dde00340d083e30df643043af865f20b60dd405886050ca2042c0868113058e21548b282d107ce095c060848b014e06e4206400f801e404427f901f001f001c007801d0692007c06580e50c4e13fc0068007002603140f487ef1f9e42ba009c01301fd007e006852b04e60f2c017801f037e0a7c0cd401f8a72468c1bc9213005e0f2c295801f08021824257401f800e047c30b9309073a1fbc3f98fcf0dde01840a080e102dd0076007800d059214e400b83ad0a560d1c1fd811f1ff2101200bc00d0a720e2c00380cb1d9a4d4c31a874a801f003c00b82c905ba1adc00a4017801a005c00f801d079600bc1d792fd217e0d74076802304f20aa416840238aee2f143f787f51f9e1c8c7f1805706ea0784256401d802e011400b8015076e003406284430039007e00b800d064a0d441a78015018a0edc00ec33b07ae09b41cc804f0562007415480be803b0e94128801d0fba43043af86050ca2033c9f488cb0b2d005e00b835101fd005e00b802f01fd005e07f8017000e0f2c0e286c7022a1d4a00bc00d091e0f2c011400f801a001c01a8015001e0d440178017003e33ec01186c70ea602749d782611e56089c7a6402384fa0a0416b8224803f003400b8035002a00bc1a8800725fa1b340a587d3046e129c25c4017806a00541a8802f000e18241688441002e0ebc97e90bf0ae60d74158827d0d9a0ca436382030f2612e42f481d509d5005e01a8015005e100401784e2801f00d400a800d05920bec1c5853908824bb4202838f019e003c00b874b260a18143f78277020a091c02582da802f184430b88ef07f5) (ReplayFast.packedGroup 6 0x840288093000600241f3801d213617943eb8027024637540668047061e0b82026c0430bfa1dcc028809321da007484d8bab000a033c0fb400980aa12ac9a080090029001600291f9192a2eaa023c05121da0a1c15c831d014600d4184404380560074028844d003d0076028801d0077112400f401d80760074021829503ae177c1d98124808703a4019403b8b5e013200ec1bb003900e602980ae8067026c05f402b803e00cc015800b00fe426a019c01f005600cc03f800a806746b402780390f4500b601e808b098a184a015c02d003e011c015806310c900b600f8047005a013c019857b07fe2fc402186050e1a01a402b852108b6016401d924d0ee64a0415a81090d820c340bb4043809e0132019c01f009e010c01e808b0b7600ca021c03d0085011e027803d0bba10f42da808b008711647d5870d017d00b600f804f0086033c016859f087e0292021c09b01a500b600f804f019e037426285eb0ea6026c02780d3087e023a015c0730055000e0d98002805710fc0238021013d00962278042804301bc0288025003e00ac02e80f9009200b401080650dc601e401480cd069e0d24348805f0926059c058405f80a20094010805900ba0d3c8fc801f01f2019403c8349056600ac23480610a2a18f402f406180de01741a4834f003e00ac03080cd064a0282030c01f00a20084012802d01f2019403c80a300920174063869722890176059801e80b707e402880a300b6015427391ad00b9016e02881f900c2016c26b87c902aa392c31f8e4e80b7001c028801f21b23a14085807d00b501860f8805d80a23a1431f8e8880b70d6c4fa82ad1461013604d80b8807f013400a40218042014401c80b2806f0144051403585aa0522019c5a10089008e0aa8183073e1ccc01140319c160634742401f807e01048bc802100a2007c01f804122f2008401a8051006211a401980611edd00ce0108051007e01048bc803101d20a7401a8469006611f47c1403380a207ec31d8f84806300840288035007e011c06580b6804726140a98a288043008c01a803f008200dc5d9803d0f92009402391e700a2021c00b808d00620a5402e88ff00b600cc010405d807e00940208037176600c400b87c900a2020a019c68f0d360c7c0418af1161e00cc57d4031807e009400b803500821f240d7805100da012402e869b0a160274018818b1c6207ac717409d9d5e11ec752408d807e009400b8051007a021c020803717661f2413d80490d1e1a6c0464037806a00fc0d780370a32451402886950091024657d82ad14c5013625193c6807f014407c803500a203ec01e809100ca013405180490d361a540799145002e08042a6813703d600fa01ac051006a014405d8051021d025e02880388123014402280550435023628584dd11fd021675c84d51d4d020e1178529045e03d47b740438086077402180851b6206f46dc4035806a020a042c043040a093c7ac40618c7e0cf2029c68f09d5010602a803680731a6c024402d805602ac07c4025813a021401b805300820184012806f091100960308051013a00ec0168269012200dc02a8407004a0a74020861100a600e404b828508fe023204bc14d217d00e60208611007600b413482950072025c0ff91b10af640e41d984b88073014404e803b005a024401b8055080e0094020861100ce037c01c80a901b61c3424040a9813a024401b8055080e01440128053005a0104030803b04d20a7414292fd096d019e234848080c300940208611007600b41348091013a00dc02a84070a32025c06281210ed2018406780bd0192247c09393a922ba23540fe829725e5018604e802d0076024401b8055080e00940908769018a014c04b87b907e216f40e480ac804b00b40288049013a025c048806108d2431c05e86950049018604e803b00ce0104016826900a2024401b8055080e014c03080a9050a02d46ea82330073030c0f5803881873cd40e18f38816b00dc01d802d04d2010403080670c22014c28f8807052a1222054c527105a3dba041ce991d4a06f47574061806e015401680510092024428d803b018a1a5406780bd01a606aa020c02d00a2012401b80550a3600ec0208067013a01842f786950076024404e8407019e02f4069808303560312041c08305520b7c5614083949a27bc30480b4808300ec016826900a2024404e803700aa101c029851b012e030c02d8077200a010487682b7010640349268dd50d8e02e406483f1025e03140548147149a4bb45414083819e00b2020c03700a6401403b8051007600b4134851d013a025c04180d103c607fc0204083806e014c8028051005a024404e851b012e40343c883f10171010612b808c805b010402880f7005a038c048809d006e015420380530a1e146403b80830186016c3d680c50911030e06180d91f0e082c7b940d982d607ec7bb40c39f323dec0f58f8c8107010402880f7005a038c06c8049013a00dc02a80530a1e146401d85ef00ce1a3c34a921f0f5a4514062819d0912020c18f860501860a8c0728a7f02c229ca061ca11016b095c1074041813a025c05b402d806e024402880f701ce0bdc06c8049013a0154029803b012e029405b80b5025201040638151018600b434a87a101ca1b1c14680e081cb159454140e182ae02341198f0881bf037c7ae8f5903f6)) (q (ReplayFast.packedGroup 5 0xa5407480a48013001c00f801101aa002434780010042005c02880a3012641b4222844900160054020801b17661dfc0bb8175026640dc07b827f05721c3418d8359075a33c48d3809101d61354706401b8042007c0088009002e1114002800b002a18dc285400980a20022005c01f00ee002a008c00d000e014407c8d7d002201e46bd847b1b0a3784032401580a2012404a869b0c52050a008c05101f248ec07d40038b0e000a006c00d00a2020407d800708d20162006c00d0042014400b80490d36061a006c081000e007c060805101f203ec03a801f08d24cea003c007001a18f475d4007802a00440038189001a18f471a4007800e003431e8d82802b001c028801101f603e410087810c7a0036028800701f603e47578d7d002206240c78e310402382a003c01f00a2001c00284450279001e0288095003e04f400d86370c7a3b3a002c051001a38c4008800500a20054003400d800a0044028800d004600747424023803e0264049802100a2433402a80a7020200fa006c00d004900760288eaf00a20644705401583163aba003c0511d09001604b8051003e113400280511d6218ec0a182671d65001606780d50d2e001c002803700a2005412882e2802b11e43278015003e4044008800d003a09c41ac8393222e008402880350006173c705401586c20dca002c027000e007c028809700ca0354049854f089a0c94006801d23f22eac16980d7019e001404483bd0686028c30280510022008400a8177004638c2002d1f917560b6446582770c5216740ac8004804f012c06a402580a235f200ec01f00a206d40d9877317190036028800d0102025c032400d8042005c00680511c62020402880f901f60804018400d801a00460108016801b01440c48eae800f1a4406a4005803e014407c844900ce03da001c01f000600ac027802507d6019425d86ad08b2007400380970009001e027803d00aa02bc01c84f30ad601ec2fe8028800b0074001802b003e013c01280650b6617d40028bab0042005c006802702f601940f893d30022135c34a8007029246349e591f30565009e01693d3004d00b6201823f04661a540968d62804f08cc2a8401d800600ac00f804f004a01942d985f5000a2eac1e24005819e00b2001c051000a000c004c03d008a01dc0a14005803e00ec0288033000600ec0288041007a03a402280490b421c346ea809320da1a6c1198c128007007c00e8051028600840288093000617f43b9804307d2005c015803d0376002402683b30572001401385e10116412c1b7845908e203a415b8dd5208e458c119805a804f010c2fe87730766001401e802b07d2) (q (ReplayFast.packedGroup 2 0xa54009807103ad000e00080050082003402880f91afa36146c08c0f184100060288095003e01040078005001209ec0038fd7200a401c8258ea70cde17142f080031cf200045e0806b0e721dd4042826e800b002c31f8004801701040068051001e18fc6be846b0015003e028800f005d002e004804122b2) (ReplayFast.packedGroup 0 0x51000a000409d801f000600040048007001603a400c400b81aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30139 : (runProg 6 (evenMask 217) (s30139,get4 s30139 0) p30139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h24 h39 h56 h62 h64 h72 h79 h80 h84 h88 h102 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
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
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s30139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4058 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z5091,Z934,Z934⟩,⟨Z1800,Z6170,Z1800,Z1800⟩,⟨(R u113 Z2719 113),(R Z7187 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z141,(R Z4261 u84 84),Z141,Z141⟩,⟨(R u24 Z1158 24),(R Z5368 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u39 Z1993 39),Z6358,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z3035 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4449,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z5545,Z1380,Z1380⟩,⟨Z2260,Z6564,Z2260,Z2260⟩,⟨Z3372,(R Z7547 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z567,Z4911,Z567,Z567⟩,⟨(R u29 Z1505 29),Z5986,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3706,(R Z7795 u64 64),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4095,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,Z5120,Z991,Z991⟩,⟨Z1827,Z6212,Z1827,Z1827⟩,⟨Z2831,(R Z7265 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z194,(R Z4310 u84 84),Z194,Z194⟩,⟨(R u24 Z1206 24),Z5425,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2107,Z6412,Z2107,Z2107⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z478,Z4495,Z478,Z478⟩,⟨Z1411,Z5607,Z1411,Z1411⟩,⟨(R u109 Z2322 109),(R Z6602 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3464,Z7606,Z3464,Z3464⟩⟩,⟨⟨Z599,Z4954,Z599,Z599⟩,⟨(R u29 Z1557 29),Z6022,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),(R Z6817 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3741,(R (R Z7831 u64 64) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4135,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),Z5178,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1850,Z6270,Z1850,Z1850⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7313 u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u102 Z282 102),Z4349,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1317,Z5457,Z1317,Z1317⟩,⟨Z2182,Z6444,Z2182,Z2182⟩,⟨Z3242,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z504,Z4550,Z504,Z504⟩,⟨Z1442,Z5692,Z1442,Z1442⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6650 u64 64) u108 108),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3564,Z7706,Z3564,Z3564⟩⟩,⟨⟨(R Z718 u80 80),Z4981,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6074 u108 108),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6857,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4166,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1107 24),(R Z5333 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1962 102),(R (R Z6316 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z2986 124),(R (R Z7398 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4418,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1348,Z5511,Z1348,Z1348⟩,⟨(R Z2211 u47 47),(R Z6530 u64 64),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3323,Z7495,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z531 15),Z4656,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1488 93),Z5773,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2485 u80 80),(R (R Z6749 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3620,(R Z7747 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5042,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1735 u38 38),Z6126,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2612 113),Z7089,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4063,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z957,Z5097,Z957,Z957⟩,⟨(R Z1814 u103 103),Z6182,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7193 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z164 u8 8),(R Z4266 u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1191,(R Z5377 u84 84),Z1191,Z1191⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6374 u108 108),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u124 Z3079 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z455,Z4466,Z455,Z455⟩,⟨Z1388,Z5567,Z1388,Z1388⟩,⟨(R Z2268 u60 60),(R Z6574 u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3417,Z7553,Z3417,Z3417⟩⟩,⟨⟨Z574,Z4920,Z574,Z574⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5994,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2513 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3719,(R (R Z7802 u64 64) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4100,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z995 24),Z5132,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1831,Z6228,Z1831,Z1831⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7291 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4317,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5432,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u109 Z2121 109),Z6420,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7457 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z489,Z4512,Z489,Z489⟩,⟨Z1415,Z5633,Z1415,Z1415⟩,⟨(R u109 Z2326 109),Z6612,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3489,(R (R Z7617 u64 64) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4960,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6030,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2530 49),Z6833,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3760,(R Z7850 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z5314 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z6284,Z1860,Z1860⟩,⟨(R u113 Z2927 113),Z7344,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4366,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1327,Z5466,Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z6498,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3260,(R (R Z7476 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z508,Z4567,Z508,Z508⟩,⟨(R u124 Z1449 124),Z5710,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2411 109),Z6664,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3581,(R Z7716 u108 108),Z3581,Z3581⟩⟩,⟨⟨Z722,Z4997,Z722,Z722⟩,⟨(R (R Z1657 u80 80) u88 88),Z6082,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z6877 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4170,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1128,(R Z5341 u84 84),Z1128,Z1128⟩,⟨(R u102 Z1969 102),(R (R Z6326 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2999,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z380 72),Z4424,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1355,Z5520,Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6538,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3328,(R Z7500 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z546,Z4675,Z546,Z546⟩,⟨(R u93 Z1492 93),Z5842,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2492 49),Z6765,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3637,(R Z7762 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z894,(R Z5074 u84 84),Z894,Z894⟩,⟨(R u102 Z1750 102),Z6136,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2616 113),(R Z7138 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4074,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,Z5104,Z979,Z979⟩,⟨Z1819,Z6194,Z1819,Z1819⟩,⟨Z2787,(R (R Z7197 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z172 72),(R Z4274 u84 84),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1195 u88 88),(R Z5403 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6386,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z3085 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z466,Z4472,Z466,Z466⟩,⟨Z1395,Z5580,Z1395,Z1395⟩,⟨(R u109 Z2314 109),Z6582,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3451,(R Z7565 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z581,(R Z4940 u84 84),Z581,Z581⟩,⟨(R u93 Z1529 93),(R Z6002 u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),Z6800,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3729,Z7812,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4119,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,Z5142,Z999,Z999⟩,⟨Z1835,Z6242,Z1835,Z1835⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7299 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨(R u29 Z1255 29),Z5438,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2146,Z6428,Z2146,Z2146⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7462 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z496,Z4525,Z496,Z496⟩,⟨Z1421,Z5656,Z1421,Z1421⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6624,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3496,(R Z7631 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4967,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),Z6046,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),(R Z6841 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),(R Z5320 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1868 u108 108),(R (R Z6294 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2946,Z7349,Z2946,Z2946⟩⟩,⟨⟨Z290,Z4377,Z290,Z290⟩,⟨Z1333,Z5488,Z1333,Z1333⟩,⟨Z2191,(R Z6508 u108 108),Z2191,Z2191⟩,⟨(R u124 Z3297 124),(R (R Z7480 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨(R u124 Z1458 124),Z5732,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6676,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3591,(R Z7726 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z5007,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6098 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6958 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4187,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),(R Z5351 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1974 102),(R (R Z6334 u16 16) u80 80),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u124 Z3026 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4430,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1359,Z5526,Z1359,Z1359⟩,⟨Z2243,Z6546,Z2243,Z2243⟩,⟨Z3337,(R Z7521 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z558,Z4705,Z558,Z558⟩,⟨(R u93 Z1496 93),Z5962,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2497 49),(R Z6772 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3644,Z7770,Z3644,Z3644⟩⟩,⟨⟨Z908,(R Z5078 u84 84),Z908,Z908⟩,⟨Z1762,(R Z6144 u108 108),Z1762,Z1762⟩,⟨(R u56 Z2647 56),(R Z7152 u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4079,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u84 84),Z5110,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1823,Z6202,Z1823,Z1823⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4292 u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1199 u88 88),Z5419,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u102 (R u72 Z2069 72) 102),(R Z6398 u64 64),(R u102 (R u72 Z2069 72) 102),(R u102 (R u72 Z2069 72) 102)⟩,⟨(R u124 Z3093 124),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z473,Z4487,Z473,Z473⟩,⟨Z1407,Z5598,Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6590,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,Z7585,Z3458,Z3458⟩⟩,⟨⟨(R Z590 u16 16),(R Z4947 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨Z2522,Z6807,Z2522,Z2522⟩,⟨Z3735,(R Z7819 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,Z5152,Z1003,Z1003⟩,⟨Z1839,Z6262,Z1839,Z1839⟩,⟨(R u56 Z2852 56),(R (R Z7305 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4331,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1292 93),Z5448,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z6436,Z2156,Z2156⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z7468 u16 16) u80 80) u108 108),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z500,Z4531,Z500,Z500⟩,⟨Z1430,Z5666,Z1430,Z1430⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6636 u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3505,Z7697,Z3505,Z3505⟩⟩,⟨⟨Z688,Z4973,Z688,Z688⟩,⟨Z1606,Z6064,Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R Z6849 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4152,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),(R Z5327 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6306 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u62 Z2965 62),(R Z7370 u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z300,Z4383,Z300,Z300⟩,⟨Z1344,Z5498,Z1344,Z1344⟩,⟨Z2199,Z6520,Z2199,Z2199⟩,⟨Z3317,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z524 15),Z4651,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1484 93),Z5742,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2469,Z6696,Z2469,Z2469⟩,⟨Z3615,(R Z7734 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5020,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6112 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4256 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),(R Z5358 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1981 39),(R (R Z6344 u16 16) u80 80),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u124 Z3031 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4443,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1368,Z5535,Z1368,Z1368⟩,⟨Z2249,Z6556,Z2249,Z2249⟩,⟨Z3352,Z7533,Z3352,Z3352⟩⟩,⟨⟨Z562,Z4907,Z562,Z562⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨(R u49 Z2505 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3656,(R (R Z7781 u64 64) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R Z930 u84 84),(R Z5087 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u39 Z1782 39),Z6154,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7174,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4060 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,Z5092,Z936,Z936⟩,⟨Z1811,(R (R Z6174 u16 16) u80 80),Z1811,Z1811⟩,⟨Z2731,(R (R Z7188 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z161,(R Z4262 u84 84),Z161,Z161⟩,⟨Z1160,(R Z5372 u84 84),Z1160,Z1160⟩,⟨(R u39 Z1996 39),Z6362,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z3037,(R (R Z7435 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z440 65),Z4450,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5546,Z1381,Z1381⟩,⟨(R Z2263 u60 60),(R Z6566 u64 64),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3373,(R Z7550 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z568,Z4914,Z568,Z568⟩,⟨(R u29 Z1506 29),Z5988,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3710,(R Z7797 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4096,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z5122,Z992,Z992⟩,⟨Z1828,Z6218,Z1828,Z1828⟩,⟨(R (R Z2834 u103 103) u120 120),Z7268,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4312 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5426,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2110 109),Z6414,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7453 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z483,Z4496,Z483,Z483⟩,⟨Z1412,Z5611,Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z6604 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3465,Z7608,Z3465,Z3465⟩⟩,⟨⟨Z605,Z4955,Z605,Z605⟩,⟨(R u29 Z1564 29),Z6024,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z6830,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3756,Z7833,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4136,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),Z5182,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1851,Z6272,Z1851,Z1851⟩,⟨(R u49 Z2895 49),Z7318,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4350,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1321,Z5458,Z1321,Z1321⟩,⟨(R Z2183 u108 108),(R Z6446 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3257,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z505,Z4551,Z505,Z505⟩,⟨(R u124 Z1443 124),Z5693,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2362 109),Z6656,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3566,Z7708,Z3566,Z3566⟩⟩,⟨⟨(R Z719 u80 80),Z4984,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1654 u88 88),(R Z6076 u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2574,(R Z6863 u108 108),Z2574,Z2574⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1108 24),(R Z5334 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1963 102),(R (R Z6318 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2987 124),(R (R Z7400 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4419,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1349,Z5514,Z1349,Z1349⟩,⟨Z2235,(R Z6532 u64 64),Z2235,Z2235⟩,⟨Z3324,Z7496,Z3324,Z3324⟩⟩,⟨⟨Z536,Z4670,Z536,Z536⟩,⟨(R u93 Z1489 93),Z5774,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6750,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3632,(R Z7748 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5046,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z6130,Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z7091,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4066,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z959,Z5101,Z959,Z959⟩,⟨Z1815,Z6184,Z1815,Z1815⟩,⟨(R u102 Z2770 102),(R (R Z7194 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z165,(R Z4267 u84 84),Z165,Z165⟩,⟨Z1192,(R Z5381 u84 84),Z1192,Z1192⟩,⟨(R (R u39 Z2002 39) u47 47),Z6378,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u124 Z3080 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z459,Z4467,Z459,Z459⟩,⟨Z1391,Z5571,Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R Z6576 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3422,(R Z7556 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z575,(R Z4937 u84 84),Z575,Z575⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5996,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2514 113),Z6793,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3721,Z7803,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z35,Z4103,Z35,Z35⟩,⟨(R u24 Z996 24),Z5133,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1832,(R Z6232 u64 64),Z1832,Z1832⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7296 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5433,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u109 Z2122 109),(R Z6422 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7459 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z491,Z4513,Z491,Z491⟩,⟨Z1416,Z5638,Z1416,Z1416⟩,⟨(R u109 Z2328 109),Z6614,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3491,Z7618,Z3491,Z3491⟩⟩,⟨⟨(R Z615 u108 108),Z4961,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6034,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2531 49),(R Z6838 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4142,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1050 29),(R Z5315 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1863,Z6286,Z1863,Z1863⟩,⟨(R u113 Z2928 113),Z7345,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4368,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1328,Z5467,Z1328,Z1328⟩,⟨Z2187,Z6500,Z2187,Z2187⟩,⟨Z3261,(R (R Z7477 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z509,Z4568,Z509,Z509⟩,⟨Z1451,Z5711,Z1451,Z1451⟩,⟨(R u109 Z2420 109),Z6666,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3582,(R (R Z7717 u64 64) u108 108),Z3582,Z3582⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5002,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6086,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z6880 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4171,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1138,(R Z5342 u84 84),Z1138,Z1138⟩,⟨(R u102 Z1971 102),(R (R Z6328 u16 16) u80 80),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z3018,(R (R Z7405 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z383 72),Z4425,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1356,Z5521,Z1356,Z1356⟩,⟨(R Z2239 u108 108),Z6540,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3331,(R Z7515 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z547,Z4690,Z547,Z547⟩,⟨(R u93 Z1493 93),Z5856,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2493 49),Z6768,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3639,(R Z7765 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z904,(R Z5075 u84 84),Z904,Z904⟩,⟨(R u102 Z1751 102),Z6138,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2617 113),Z7139,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4075,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z5105,Z980,Z980⟩,⟨Z1820,Z6196,Z1820,Z1820⟩,⟨(R u56 Z2792 56),(R (R Z7198 u16 16) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4276 u84 84),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1196 u88 88),(R Z5407 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6388,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3087 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z470,Z4475,Z470,Z470⟩,⟨Z1396,Z5587,Z1396,Z1396⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3452,Z7580,Z3452,Z3452⟩⟩,⟨⟨Z585,(R Z4941 u84 84),Z585,Z585⟩,⟨(R u93 Z1531 93),(R Z6004 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z6801,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3730,(R Z7814 u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4120,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),Z5143,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1836,Z6252,Z1836,Z1836⟩,⟨(R u56 Z2846 56),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z264,Z4324,Z264,Z264⟩,⟨(R u93 Z1281 93),Z5442,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,Z6430,Z2150,Z2150⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7463 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z497,Z4526,Z497,Z497⟩,⟨Z1424,Z5657,Z1424,Z1424⟩,⟨(R u45 Z2333 45),(R Z6628 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3498,Z7688,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4968,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6050,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),Z6842,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4147,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),(R Z5321 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u108 108),(R (R Z6296 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 Z2952 62),(R Z7352 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u102 Z291 102),Z4378,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1335,Z5489,Z1335,Z1335⟩,⟨Z2193,Z6510,Z2193,Z2193⟩,⟨Z3300,(R (R Z7481 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R u15 Z518 15),Z4587,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1460 u84 84),Z5733,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6680,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3596,(R Z7729 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5011,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6102,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7021 u64 64) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4188,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),(R Z5352 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1975 102),(R (R Z6336 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z3028 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4431,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1360,Z5527,Z1360,Z1360⟩,⟨Z2244,Z6548,Z2244,Z2244⟩,⟨Z3339,Z7525,Z3339,Z3339⟩⟩,⟨⟨(R Z559 u79 79),Z4707,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1497 93),Z5966,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2498 49),(R Z6778 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3647,Z7772,Z3647,Z3647⟩⟩,⟨⟨Z926,(R Z5081 u84 84),Z926,Z926⟩,⟨Z1765,Z6146,Z1765,Z1765⟩,⟨(R Z2652 u60 60),(R Z7154 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z986 u84 84),Z5114,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1824,Z6204,Z1824,Z1824⟩,⟨(R u39 Z2801 39),Z7202,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z182,(R Z4293 u84 84),Z182,Z182⟩,⟨Z1200,Z5420,Z1200,Z1200⟩,⟨(R u102 (R u72 Z2071 72) 102),Z6406,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R u124 Z3096 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z475,Z4488,Z475,Z475⟩,⟨Z1408,Z5601,Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z6594,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3460,(R Z7587 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z591 u16 16),(R Z4951 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1554 29),Z6016,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z6810,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3737,(R Z7824 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4131,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,Z5156,Z1004,Z1004⟩,⟨Z1845,Z6264,Z1845,Z1845⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4341,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1293 93),Z5449,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,Z6438,Z2157,Z2157⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z7469 u16 16) u80 80) u108 108),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z501,Z4534,Z501,Z501⟩,⟨(R Z1437 u60 60),Z5667,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2356 109),(R Z6638 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3517,(R Z7698 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z689,Z4974,Z689,Z689⟩,⟨(R (R Z1629 u16 16) u64 64),Z6066,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6850,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4162,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R Z5328 u84 84),Z1095,Z1095⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R Z2970 u60 60),(R (R Z7382 u64 64) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u15 Z314 15),Z4401,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1345,Z5502,Z1345,Z1345⟩,⟨Z2205,Z6524,Z2205,Z2205⟩,⟨Z3318,(R (R Z7486 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z525 15),Z4652,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1485 93),Z5746,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2475,(R Z6710 u64 64),Z2475,Z2475⟩,⟨Z3616,(R Z7740 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5036,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6114,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4257 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R Z5363 u84 84),Z1148,Z1148⟩,⟨(R u39 Z1983 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z3032 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4446,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1369,Z5536,Z1369,Z1369⟩,⟨Z2251,Z6558,Z2251,Z2251⟩,⟨Z3355,Z7537,Z3355,Z3355⟩⟩,⟨⟨(R Z563 u79 79),Z4908,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1501 29),Z5976,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3680,Z7783,Z3680,Z3680⟩⟩,⟨⟨(R Z931 u84 84),Z5088,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u39 Z1783 39),Z6156,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2708 113),Z7175,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4061,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,Z5095,Z941,Z941⟩,⟨(R Z1812 u103 103),(R (R Z6176 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2734,(R (R Z7191 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z162 u8 8),(R Z4263 u84 84),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1167,(R Z5375 u84 84),Z1167,Z1167⟩,⟨(R (R u39 Z1998 39) u47 47),Z6366,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z3044,(R (R Z7436 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z441 65),Z4451,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z5550,Z1383,Z1383⟩,⟨(R Z2266 u60 60),Z6570,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3375,(R (R Z7551 u64 64) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z569,Z4915,Z569,Z569⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5990,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2511 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3716,(R Z7798 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,Z5126,Z993,Z993⟩,⟨Z1829,Z6220,Z1829,Z1829⟩,⟨(R Z2835 u120 120),(R (R Z7277 u64 64) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4313,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5430,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2115 109),Z6416,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z486,Z4510,Z486,Z486⟩,⟨Z1413,Z5612,Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z6606,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3467,(R Z7614 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R Z612 u80 80),Z4956,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6026 u64 64),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2528 49),Z6831,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3758,(R Z7845 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4138,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,Z5186,Z1009,Z1009⟩,⟨Z1854,Z6278,Z1854,Z1854⟩,⟨(R u49 Z2907 49),(R Z7319 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z284 72),Z4351,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1322,Z5459,Z1322,Z1322⟩,⟨(R Z2184 u108 108),Z6494,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3258,(R (R Z7474 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z506,Z4563,Z506,Z506⟩,⟨Z1445,Z5697,Z1445,Z1445⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6658,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3572,(R Z7711 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R Z720 u80 80),Z4986,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1655 u80 80),Z6078,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,(R (R Z6868 u64 64) u108 108),Z2575,Z2575⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4168,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1111 24),(R Z5335 u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1966 102),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z2988 124),(R (R Z7402 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4420,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1353,Z5515,Z1353,Z1353⟩,⟨(R Z2236 u108 108),Z6534,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3325,Z7497,Z3325,Z3325⟩⟩,⟨⟨Z541,Z4671,Z541,Z541⟩,⟨(R u93 Z1490 93),Z5778,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6757 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3633,(R Z7750 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5050,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1737 u38 38),Z6132,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2614 113),(R Z7094 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4070,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,Z5102,Z960,Z960⟩,⟨(R Z1817 u103 103),Z6190,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u102 Z2779 102),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4268 u84 84),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1193,(R Z5397 u84 84),Z1193,Z1193⟩,⟨Z2030,Z6382,Z2030,Z2030⟩,⟨(R u124 Z3082 124),(R (R Z7440 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z460,Z4468,Z460,Z460⟩,⟨Z1392,Z5572,Z1392,Z1392⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6578,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3430,(R Z7560 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z579,(R Z4938 u84 84),Z579,Z579⟩,⟨(R u93 Z1527 93),Z5998,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z6795,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3725,Z7804,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4104,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,Z5138,Z997,Z997⟩,⟨Z1833,(R (R Z6234 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u56 Z2841 56),(R (R Z7297 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4319,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5436,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u109 Z2128 109),(R Z6424 u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z492,Z4514,Z492,Z492⟩,⟨Z1418,Z5646,Z1418,Z1418⟩,⟨Z2329,Z6616,Z2329,Z2329⟩,⟨Z3493,(R Z7622 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4965,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),Z6038,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),Z6839,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4143,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1051 29),(R Z5316 u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1865 u108 108),Z6288,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2933 113),(R Z7346 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4370,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1329,Z5468,Z1329,Z1329⟩,⟨(R Z2188 u108 108),Z6504,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3263,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z510,Z4569,Z510,Z510⟩,⟨(R u124 Z1452 124),Z5712,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2435,Z6668,Z2435,Z2435⟩,⟨Z3585,Z7718,Z3585,Z3585⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z5005,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6088,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6882 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4172,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,(R Z5345 u84 84),Z1139,Z1139⟩,⟨(R u102 Z1972 102),(R (R Z6330 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z3020 u60 60),(R (R Z7406 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u72 Z386 72),Z4426,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1357,Z5522,Z1357,Z1357⟩,⟨(R Z2240 u108 108),(R Z6542 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3333,Z7516,Z3333,Z3333⟩⟩,⟨⟨Z548,Z4691,Z548,Z548⟩,⟨(R u93 Z1494 93),Z5954,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2494 49),Z6770,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3641,(R Z7767 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z906,(R Z5076 u84 84),Z906,Z906⟩,⟨(R u102 Z1755 102),Z6140,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2626,(R Z7145 u108 108),Z2626,Z2626⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4076,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z983 u84 84),Z5108,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,Z6198,Z1821,Z1821⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7199 u16 16) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z176,(R Z4286 u84 84),Z176,Z176⟩,⟨(R Z1197 u88 88),(R Z5411 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2047 56),Z6390,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3089 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z471,Z4476,Z471,Z471⟩,⟨Z1400,Z5588,Z1400,Z1400⟩,⟨(R u109 Z2316 109),Z6586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3454,Z7582,Z3454,Z3454⟩⟩,⟨⟨(R Z586 u16 16),(R Z4942 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1532 93),Z6008,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2519 113),Z6803,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3732,(R Z7816 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4126 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),Z5147,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1837,Z6256,Z1837,Z1837⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7302 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4325,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u93 Z1286 93),Z5443,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z6432,Z2151,Z2151⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7464 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z498,Z4527,Z498,Z498⟩,⟨Z1425,Z5658,Z1425,Z1425⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6630 u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3500,Z7689,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4969,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z6058,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R Z6847 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3767⟩⟩,⟨⟨⟨Z87,Z4148,Z87,Z87⟩,⟨(R u93 Z1077 93),(R Z5322 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u108 108),(R (R Z6298 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2953 62),(R Z7361 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u102 Z292 102),Z4381,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1336,Z5493,Z1336,Z1336⟩,⟨Z2197,Z6512,Z2197,Z2197⟩,⟨(R u124 Z3309 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4588,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 Z1473 29),Z5737,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6692,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3613,(R Z7731 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z830,Z5014,Z830,Z830⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4253 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),(R Z5353 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1976 102),(R (R Z6338 u16 16) u80 80),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u124 Z3029 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4432,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1362,Z5531,Z1362,Z1362⟩,⟨Z2246,Z6550,Z2246,Z2246⟩,⟨Z3341,(R Z7530 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z560 u79 79),(R Z4905 u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1498 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2500 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3649,(R Z7776 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z927,(R Z5082 u84 84),Z927,Z927⟩,⟨(R u39 Z1770 39),Z6148,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u124 Z2662 124),(R (R Z7157 u64 64) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,Z5116,Z988,Z988⟩,⟨Z1825,(R Z6206 u108 108),Z1825,Z1825⟩,⟨(R u39 Z2807 39),Z7216,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4295 u84 84),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 Z1203 24),Z5421,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u72 Z2074 72),Z6408,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7450 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z476,Z4490,Z476,Z476⟩,⟨Z1409,Z5602,Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z6596,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3462,(R Z7596 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z593,Z4952,Z593,Z593⟩,⟨(R u29 Z1555 29),Z6018,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3738,(R (R Z7826 u64 64) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,Z5173,Z1005,Z1005⟩,⟨Z1847,(R Z6266 u108 108),Z1847,Z1847⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7309,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4342,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨(R u93 Z1299 93),Z5453,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2158,Z6440,Z2158,Z2158⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z7470 u16 16) u80 80) u108 108),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z502,Z4535,Z502,Z502⟩,⟨(R Z1439 u60 60),Z5671,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6640 u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3519,(R Z7704 u64 64),Z3519,Z3519⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4978,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1639,Z6068,Z1639,Z1639⟩,⟨(R u113 Z2556 113),(R Z6855 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4163,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1098 24),(R Z5329 u84 84),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u102 Z1956 102),(R (R Z6312 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u124 Z2975 124),Z7384,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4402,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1346,Z5509,Z1346,Z1346⟩,⟨Z2209,Z6526,Z2209,Z2209⟩,⟨Z3319,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z529 15),Z4654,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u93 Z1486 93),Z5768,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6712 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3618,(R Z7741 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5037,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4258 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1154 24),(R Z5366 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z1984 39),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3033 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z406,Z4447,Z406,Z406⟩,⟨Z1370,Z5537,Z1370,Z1370⟩,⟨Z2253,Z6560,Z2253,Z2253⟩,⟨Z3357,(R Z7538 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z564 u79 79),Z4909,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1503 29),Z5978,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3682,(R Z7790 u64 64),Z3682,Z3682⟩⟩,⟨⟨(R Z932 u84 84),Z5089,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1789,Z6162,Z1789,Z1789⟩,⟨(R u113 Z2713 113),Z7177,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4062,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z944,Z5096,Z944,Z944⟩,⟨(R Z1813 u103 103),Z6178,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7192 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z163 u8 8),(R Z4264 u84 84),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1187,(R Z5376 u84 84),Z1187,Z1187⟩,⟨(R (R u39 Z1999 39) u47 47),Z6368,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z3051,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z446 65),Z4452,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1386,Z5566,Z1386,Z1386⟩,⟨(R Z2267 u60 60),Z6572,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3413,Z7552,Z3413,Z3413⟩⟩,⟨⟨Z573,Z4916,Z573,Z573⟩,⟨(R u29 Z1508 29),Z5992,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3718,(R Z7799 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z994 24),Z5127,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1830,Z6224,Z1830,Z1830⟩,⟨(R (R Z2836 u103 103) u120 120),Z7279,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4314,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1212 24),Z5431,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2116 109),Z6418,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7455 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z488,Z4511,Z488,Z488⟩,⟨Z1414,Z5616,Z1414,Z1414⟩,⟨(R u109 Z2325 109),Z6608,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3488,(R Z7616 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4959,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1566 29),(R Z6028 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),(R Z6832 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3759,(R Z7847 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4139,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R Z5313 u84 84),Z1042,Z1042⟩,⟨Z1856,Z6282,Z1856,Z1856⟩,⟨(R u113 Z2921 113),Z7328,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4352,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1323,Z5463,Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z6496,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3259,(R (R Z7475 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z507,Z4564,Z507,Z507⟩,⟨(R u124 Z1446 124),Z5701,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2409 109),Z6660,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3575,(R Z7713 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z721 u80 80),Z4990,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6080,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6869,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4169,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,(R Z5339 u84 84),Z1114,Z1114⟩,⟨(R u102 Z1967 102),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2997 u126 126),(R (R Z7403 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4422,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1354,Z5516,Z1354,Z1354⟩,⟨(R Z2237 u108 108),Z6536,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3327,Z7498,Z3327,Z3327⟩⟩,⟨⟨Z542,Z4672,Z542,Z542⟩,⟨(R u93 Z1491 93),Z5782,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R Z6763 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3635,(R (R Z7753 u64 64) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z883,(R Z5073 u84 84),Z883,Z883⟩,⟨(R u102 Z1749 102),Z6134,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2615 113),Z7137,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4072,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,Z5103,Z962,Z962⟩,⟨Z1818,Z6192,Z1818,Z1818⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7196 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z167 u8 8),(R Z4270 u84 84),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1194,(R Z5398 u84 84),Z1194,Z1194⟩,⟨(R u39 Z2035 39),Z6384,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3083 124),(R (R Z7441 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z462,Z4471,Z462,Z462⟩,⟨Z1394,Z5576,Z1394,Z1394⟩,⟨(R u109 Z2313 109),Z6580,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R Z7563 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z580,(R Z4939 u84 84),Z580,Z580⟩,⟨(R u93 Z1528 93),Z6000,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),(R Z6799 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3726,Z7808,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4118,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,Z5141,Z998,Z998⟩,⟨Z1834,Z6238,Z1834,Z1834⟩,⟨(R u56 Z2843 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z244,Z4320,Z244,Z244⟩,⟨Z1254,Z5437,Z1254,Z1254⟩,⟨Z2136,Z6426,Z2136,Z2136⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7461 u16 16) u80 80) u108 108),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z495,Z4515,Z495,Z495⟩,⟨Z1419,Z5653,Z1419,Z1419⟩,⟨(R u45 Z2330 45),Z6620,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3495,(R Z7626 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4966,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1581 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z6840,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4144,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,(R Z5317 u84 84),Z1065,Z1065⟩,⟨(R Z1866 u108 108),(R Z6290 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2942,Z7347,Z2942,Z2942⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4374,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1330,Z5472,Z1330,Z1330⟩,⟨Z2189,(R Z6506 u108 108),Z2189,Z2189⟩,⟨(R u124 Z3296 124),(R (R Z7479 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z511,Z4571,Z511,Z511⟩,⟨(R u124 Z1455 124),Z5716,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6672 u64 64),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3589,Z7719,Z3589,Z3589⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z5006,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6094,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4186,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,(R Z5347 u84 84),Z1140,Z1140⟩,⟨(R u102 Z1973 102),(R (R Z6332 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z3023 u60 60),(R (R Z7407 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z392 72),Z4428,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1358,Z5525,Z1358,Z1358⟩,⟨Z2241,(R Z6544 u108 108),Z2241,Z2241⟩,⟨Z3335,Z7517,Z3335,Z3335⟩⟩,⟨⟨Z554,Z4692,Z554,Z554⟩,⟨(R u93 Z1495 93),Z5958,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2496 49),Z6771,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3642,(R Z7769 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z907,(R Z5077 u84 84),Z907,Z907⟩,⟨(R u102 Z1756 102),(R Z6142 u108 108),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2628,Z7146,Z2628,Z2628⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z984 u84 84),Z5109,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,Z6200,Z1822,Z1822⟩,⟨(R u56 Z2796 56),(R (R Z7200 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4288 u84 84),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1198 u88 88),Z5418,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 Z2067 102),Z6392,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3091 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z472,Z4486,Z472,Z472⟩,⟨Z1406,Z5593,Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,Z7583,Z3456,Z3456⟩⟩,⟨⟨(R Z588 u16 16),(R Z4946 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1534 93),Z6012,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2521 113),(R Z6805 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3733,(R Z7818 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4128 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1002 24),Z5151,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1838,Z6258,Z1838,Z1838⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7303 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4326,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u93 Z1287 93),Z5447,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z6434,Z2152,Z2152⟩,⟨Z3211,(R (R Z7466 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z499,Z4528,Z499,Z499⟩,⟨Z1427,Z5662,Z1427,Z1427⟩,⟨(R u45 Z2336 45),(R Z6632 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3501,(R Z7696 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z671,Z4972,Z671,Z671⟩,⟨(R u93 Z1594 93),Z6062,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),Z6848,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3773⟩⟩,⟨⟨⟨Z88,Z4151,Z88,Z88⟩,⟨(R u93 Z1082 93),(R Z5326 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6300 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u62 Z2964 62),(R Z7363 u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u102 Z293 102),Z4382,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨Z2198,Z6518,Z2198,Z2198⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7484 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z522,Z4650,Z522,Z522⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5738,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6694,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3614,Z7733,Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5016,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4254 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),(R Z5357 u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1978 39),(R (R Z6342 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 Z3030 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4442,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1363,Z5532,Z1363,Z1363⟩,⟨Z2247,Z6554,Z2247,Z2247⟩,⟨Z3351,(R Z7532 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z561 u79 79),Z4906,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1499 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2502 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3651,(R Z7778 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z928,(R Z5083 u84 84),Z928,Z928⟩,⟨(R u39 Z1772 39),Z6150,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u124 Z2668 124),(R (R Z7173 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z990 24),Z5117,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1826,Z6210,Z1826,Z1826⟩,⟨Z2828,(R Z7247 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R Z191 u84 84),(R Z4296 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5424,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u45 Z2084 45),Z6410,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3100 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z477,Z4492,Z477,Z477⟩,⟨Z1410,Z5603,Z1410,Z1410⟩,⟨(R u109 Z2321 109),(R Z6600 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3463,(R Z7604 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z594,Z4953,Z594,Z594⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6020,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2525 49),Z6813,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3739,(R (R Z7829 u64 64) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),Z5177,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1848,(R Z6268 u108 108),Z1848,Z1848⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7311,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z281,Z4347,Z281,Z281⟩,⟨Z1307,Z5454,Z1307,Z1307⟩,⟨Z2159,Z6442,Z2159,Z2159⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R (R Z7471 u16 16) u80 80) u108 108),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z503,Z4536,Z503,Z503⟩,⟨Z1440,Z5688,Z1440,Z1440⟩,⟨(R u109 Z2359 109),(R Z6646 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3563,(R Z7705 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4980,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1645,Z6070,Z1645,Z1645⟩,⟨(R u113 Z2557 113),(R Z6856 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4164,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1105,(R Z5330 u84 84),Z1105,Z1105⟩,⟨(R u102 Z1961 102),(R (R Z6314 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u124 Z2976 124),(R Z7391 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4403,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1347,Z5510,Z1347,Z1347⟩,⟨(R Z2210 u47 47),Z6528,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3320,Z7490,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z530 15),Z4655,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1487 93),Z5769,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6748,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3619,Z7742,Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5041,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1733 u38 38),Z6120,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2605 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4260 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1155 24),(R Z5367 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z1987 39),Z6350,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3034 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4448,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,Z5541,Z1376,Z1376⟩,⟨Z2255,Z6562,Z2255,Z2255⟩,⟨Z3359,(R Z7546 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z565,Z4910,Z565,Z565⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5980,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2508 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3684,(R Z7793 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R Z933 u84 84),Z5090,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1799,Z6164,Z1799,Z1799⟩,⟨(R u113 Z2714 113),(R Z7181 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30139 ok30139)
