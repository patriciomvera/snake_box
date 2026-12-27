import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s17203 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1130538757541249062) (lf 155659) (lf 155659)) (lf 12282388627) (lf 16980353229) (lf 3506559)) (node (node (lf 112711552835723) (lf 6051171642093026263048) (lf 112711552835723) (lf 112711552835723)) (lf 2056381) (lf 68727060930637) (lf 100067235512366)) (node (node (lf 10256777044238822162438) (lf 1107966880112705556) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1630279) (lf 139104664461525) (lf 8855355984270085161004)) (node (node (lf 860197) (lf 1153030367264423972) (lf 860197) (lf 860197)) (lf 9003002018649834406084) (lf 3211529) (lf 1130504671069667342))) (node (node (node (lf 4630683653) (lf 140749837656120) (lf 4630683653) (lf 4630683653)) (lf 134702591025317) (lf 1892581) (lf 131951059927056)) (node (node (lf 96216999387275) (lf 7969741112153366380552) (lf 96216999387275) (lf 96216999387275)) (lf 8389107757) (lf 130307497500845) (lf 123158187999296)) (node (node (lf 1302559) (lf 9076861016248450646038) (lf 1302559) (lf 1302559)) (lf 127557845958852) (lf 135805928259766) (lf 738675560167014408)) (node (node (lf 7315234853) (lf 9076861025044543668262) (lf 7315234853) (lf 7315234853)) (lf 135804250415303) (lf 3424565) (lf 1071941933398343700))) (node (node (node (lf 1543626759) (lf 1071965573368102982) (lf 1543626759) (lf 1543626759)) (lf 105015777091751) (lf 15638241445) (lf 8855355968876922372112)) (node (node (lf 1140957193) (lf 9076861010750892507148) (lf 1140957193) (lf 1140957193)) (lf 4228243487) (lf 131957436268718) (lf 112161729380396)) (node (node (lf 10625756967207516225552) (lf 1071965570347876384) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 130305886871693) (lf 1693418338057388088) (lf 1071941932593037320)) (node (node (lf 7449468943) (lf 9076861042636729712710) (lf 7449468943) (lf 7449468943)) (lf 14564384981) (lf 3178833) (lf 127553751547936))) (node (node (node (lf 1188959098322862084) (lf 1130538761970434152) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 466999) (lf 16040911047) (lf 100066161770526)) (node (node (lf 14161191059) (lf 6789140487533087719438) (lf 14161191059) (lf 14161191059)) (lf 140750441922748) (lf 140753663541484) (lf 131955623329876)) (node (node (lf 126456052433063) (lf 7305658340891777351716) (lf 126456052433063) (lf 126456052433063)) (lf 925793) (lf 25636487230) (lf 972862741059141644)) (node (lf 385041) (lf 2056403) (lf 3244397) (lf 140748495478820)))) (node (node (node (node (lf 1204357) (lf 891813891691561016) (lf 1204357) (lf 1204357)) (lf 1482805) (lf 1843297) (lf 116557896908816)) (node (node (lf 112711552835717) (lf 738665108095631368) (lf 112711552835717) (lf 112711552835717)) (lf 2056383) (lf 110016382146554406048989228) (lf 117659421818926)) (node (node (lf 100615985488007) (lf 972859988789952534) (lf 100615985488007) (lf 100615985488007)) (lf 15503777927) (lf 1135041812513980628) (lf 8855392014166615818286)) (node (node (lf 466953) (lf 8781695104366632828964) (lf 466953) (lf 466953)) (lf 9003002017000365523092) (lf 3162383) (lf 1130531059349127182))) (node (node (node (lf 11074084997) (lf 1044942876092203076) (lf 11074084997) (lf 11074084997)) (lf 9002857885867424759956) (lf 1990887) (lf 9297870661063897497616)) (node (node (lf 96217938911371) (lf 1153049057083326472) (lf 96217938911371) (lf 96217938911371)) (lf 12685058221) (lf 8855504637150434525356) (lf 117661971955796)) (node (node (lf 10551816850382935736334) (lf 1044925280483049504) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 127557845958792) (lf 7986913385) (lf 828747552714588168)) (node (node (lf 130303739125901) (lf 9002983986652628320312) (lf 130303739125901) (lf 130303739125901)) (lf 9076798002144061571270) (lf 3408193) (lf 891797948437413910))) (node (node (node (lf 9597689991) (lf 1130538759688732742) (lf 9597689991) (lf 9597689991)) (lf 135802102669479) (lf 16443547845) (lf 1409068)) (node (node (lf 139273) (lf 7969669057857863204878) (lf 139273) (lf 139273)) (lf 12953575599) (lf 62129856946281) (lf 112162266251316)) (node (node (lf 125906229502117) (lf 1071975465952673824) (lf 125906229502117) (lf 125906229502117)) (lf 990904631520952460) (lf 2056427) (lf 1130538755527983112)) (node (node (lf 131404458746023) (lf 9076897081329353392216) (lf 131404458746023) (lf 131404458746023)) (lf 761939) (lf 3359063) (lf 138005219033120))) (node (node (node (lf 1006739467) (lf 1108015261108060268) (lf 1006739467) (lf 1006739467)) (lf 532537) (lf 15503777959) (lf 117658348077086)) (node (node (lf 1220629) (lf 8560027918612425900046) (lf 1220629) (lf 1220629)) (lf 1459221260487196741) (lf 16577896691) (lf 131956428636256)) (node (node (lf 319525) (lf 1153012775078117412) (lf 319525) (lf 319525)) (lf 5839167571) (lf 141304224555201) (lf 1062934733606715404)) (node (lf 368657) (lf 9224371956932425629850) (lf 3424633) (lf 1130511269750145062)))) (node (node (node (node (lf 80273610948740) (lf 1130531062167699512) (lf 80273610948740) (lf 80273610948740)) (lf 101716973740197) (lf 141302345490649) (lf 86871082516496)) (node (node (lf 918828891447050372) (lf 1107960283042938888) (lf 918828891447050372) (lf 918828891447050372)) (lf 2056363) (lf 139104127639757) (lf 105565196386356)) (node (node (lf 963857191810515078) (lf 9076536757075279380502) (lf 963857191810515078) (lf 963857191810515078)) (lf 13356277897) (lf 2023543) (lf 8855401042256591503444)) (node (node (lf 11745468587) (lf 9076870031144286797860) (lf 11745468587) (lf 11745468587)) (lf 65426915254343) (lf 3162391) (lf 1130537656418992142))) (node (node (node (lf 13221601413) (lf 1130534361507938372) (lf 13221601413) (lf 13221601413)) (lf 1499191) (lf 7315726437) (lf 8855211853688846254096)) (node (node (lf 783713206245908618) (lf 972854491231813644) (lf 783713206245908618) (lf 783713206245908618)) (lf 1564735) (lf 1957999) (lf 138552827412566)) (node (node (lf 999886538786652302) (lf 1107976775717404704) (lf 999886538786652302) (lf 999886538786652302)) (lf 13758980235) (lf 7986815033) (lf 891797947497889800)) (node (node (lf 846771849111306380) (lf 9076861034940148318264) (lf 846771849111306380) (lf 846771849111306380)) (lf 9076798002144061472918) (lf 3195205) (lf 1071941933532561430))) (node (node (node (lf 10134610055) (lf 1130534362850115672) (lf 10134610055) (lf 10134610055)) (lf 9076653869361651925158) (lf 1892455) (lf 1572928)) (node (node (lf 79724123619464) (lf 828740400520101902) (lf 79724123619464) (lf 79724123619464)) (lf 12819226783) (lf 7584194665) (lf 117659958689846)) (node (node (lf 125356406513796) (lf 140753058463776) (lf 125356406513796) (lf 125356406513796)) (lf 1062970472097415308) (lf 1711436585662906428) (lf 85221546655756)) (node (node (lf 1071952929991475342) (lf 9076870068527682142312) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1810635) (lf 3318163) (lf 882795697320525860))) (node (node (node (lf 7453250302387237781643) (lf 1130538762373087342) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12886417590) (lf 16175145191) (lf 95669054717996)) (node (node (lf 98966046916740) (lf 9076536752677232869390) (lf 98966046916740) (lf 98966046916740)) (lf 14295867589) (lf 9224480056519836713138) (lf 7084333437505344225310)) (node (node (lf 466983) (lf 7305793448880598712356) (lf 466983) (lf 466983)) (lf 14430134419) (lf 141304157438144) (lf 140754333827084)) (node (lf 532497) (lf 6241820749) (lf 3375485) (lf 1130522264866586662)))) (node (node (node (node (lf 4630585349) (lf 1130534360702631992) (lf 4630585349) (lf 4630585349)) (lf 103916265447589) (lf 140752589668572) (lf 112159850332176)) (node (node (lf 3154255887) (lf 7969732104954111623176) (lf 3154255887) (lf 3154255887)) (lf 4362575925) (lf 139104396091597) (lf 138550679928886)) (node (node (lf 253979) (lf 8560181045397803286550) (lf 253979) (lf 253979)) (lf 15638143173) (lf 7986667575) (lf 698139315229851656)) (node (node (lf 15772016811) (lf 8560172046994641551398) (lf 15772016811) (lf 15772016811)) (lf 12618104419557713788998) (lf 3490079) (lf 1130494775867523092))) (node (node (node (lf 1006706695) (lf 1044943975603830854) (lf 1006706695) (lf 1006706695)) (lf 93696104730989123407757334) (lf 6778560549) (lf 7822284257551779889168)) (node (node (lf 1140973581) (lf 7305649320498383061004) (lf 1140973581) (lf 1140973581)) (lf 532543) (lf 132507192090799) (lf 105563719991326)) (node (node (lf 35736342749201) (lf 1062957271447273504) (lf 35736342749201) (lf 35736342749201)) (lf 7315496973) (lf 7852466233) (lf 1044920334828765192)) (node (node (lf 1062952877763625100) (lf 8560262136579375169606) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 5973401685) (lf 3342661) (lf 91269867290656))) (node (node (node (lf 13355901063) (lf 1130533264412213352) (lf 13355901063) (lf 13355901063)) (lf 9076653868811560468630) (lf 16577798375) (lf 1835104)) (node (node (lf 1204243) (lf 1071934784021987342) (lf 1204243) (lf 1204243)) (lf 141300197728441) (lf 141303419363565) (lf 138551351017536)) (node (node (lf 10847144912193109417990) (lf 140753461166112) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 7449665551) (lf 9445872513899808129212) (lf 828747552983023628)) (node (node (lf 385069) (lf 1153056760375722092) (lf 385069) (lf 385069)) (lf 1827019) (lf 3490145) (lf 1130531060825522212))) (node (node (node (lf 81000834017446539126980612) (lf 5239505895649074839560) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1564861) (lf 16040960235) (lf 112161729380396)) (node (node (lf 1237015) (lf 9076689875064563744782) (lf 1237015) (lf 1237015)) (lf 14295801989) (lf 7852433461) (lf 7084333445201925619756)) (node (node (lf 7046897703) (lf 8707755005684329529380) (lf 7046897703) (lf 7046897703)) (lf 48933972254741) (lf 3260675) (lf 1130493675953225742)) (node (lf 3691421747) (lf 15101305037) (lf 3359103) (lf 1130533259983028262))))) (node (node (node (node (node (lf 1161938600137375748) (lf 140748629696550) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 16308953267) (lf 15101321431) (lf 1179664)) (node (node (lf 95117487743109) (lf 6124958618387998687240) (lf 95117487743109) (lf 95117487743109)) (lf 1564851) (lf 68727060930605) (lf 105564793733166)) (node (node (lf 100615985488019) (lf 7305649324896429572116) (lf 100615985488019) (lf 100615985488019)) (lf 1468229559387742214) (lf 139104664461493) (lf 7896026214343152943150)) (node (node (lf 3825508361) (lf 8560262117887677497380) (lf 3825508361) (lf 3825508361)) (lf 8117540287063797563540) (lf 3326217) (lf 882790748645785614))) (node (node (node (lf 4630814725) (lf 891820488761327684) (lf 4630814725) (lf 4630814725)) (lf 134702591025301) (lf 1925349) (lf 138548129792016)) (node (node (lf 87420906365063) (lf 8560036922513145774088) (lf 87420906365063) (lf 87420906365063)) (lf 12953559221) (lf 139104127393965) (lf 138551351017536)) (node (node (lf 18144022421519) (lf 747687700647411744) (lf 18144022421519) (lf 18144022421519)) (lf 118760544960648) (lf 135805928128694) (lf 1130493675550572552)) (node (node (lf 7315234829) (lf 7969885253729721565240) (lf 7315234829) (lf 7315234829)) (lf 119311441649815) (lf 3424567) (lf 1130534358286712852))) (node (node (node (lf 4764852231) (lf 1130534361642156102) (lf 4764852231) (lf 4764852231)) (lf 105015777091735) (lf 16443613413) (lf 9298077826646756917264)) (node (node (lf 2214731789) (lf 6051198666989325418510) (lf 2214731789) (lf 2214731789)) (lf 516143) (lf 131957436235950) (lf 117659287601196)) (node (node (lf 1351717) (lf 1107994367903711264) (lf 1351717) (lf 1351717)) (lf 130306960629957) (lf 1693417238545760312) (lf 1130534357481406472)) (node (node (lf 96218744414351) (lf 9003056061838852423768) (lf 96218744414351) (lf 96218744414351)) (lf 15101272279) (lf 3211601) (lf 138004279394336))) (node (node (node (lf 9731907719) (lf 140754334580840) (lf 9731907719) (lf 9731907719)) (lf 4362543157) (lf 16040911015) (lf 105563719991326)) (node (node (lf 12013723795) (lf 7231862345302922264590) (lf 12013723795) (lf 12013723795)) (lf 140750441922744) (lf 140753663541480) (lf 123159664394326)) (node (node (lf 126455515504774) (lf 7969741127546529169444) (lf 126455515504774) (lf 126455515504774)) (lf 794641) (lf 210014640652350) (lf 1130522263121756172)) (node (lf 925743) (lf 1728667) (lf 3309933) (lf 828753601303609382)))) (node (node (node (node (lf 1138823) (lf 1130512370469748792) (lf 1138823) (lf 1138823)) (lf 93091568025198314593337380) (lf 6510321697) (lf 123154966773776)) (node (node (lf 774698310208405636) (lf 747672307484590088) (lf 774698310208405636) (lf 774698310208405636)) (lf 1466539) (lf 139104396091627) (lf 123156980039726)) (node (node (lf 118208171532423) (lf 1107967979624333334) (lf 118208171532423) (lf 118208171532423)) (lf 126458200121478) (lf 1135041812513980596) (lf 8265096220299510841420)) (node (node (lf 860217) (lf 1153049058962374692) (lf 860217) (lf 860217)) (lf 9003002018649834291348) (lf 3211535) (lf 1062934733740933134))) (node (node (node (lf 13221568645) (lf 1130531062973005892) (lf 13221568645) (lf 13221568645)) (lf 9002839869819446395028) (lf 1990891) (lf 6420241635954756255760)) (node (node (lf 96217938911367) (lf 9076861008551869251592) (lf 96217938911367) (lf 96217938911367)) (lf 16980091061) (lf 9298240007368015970476) (lf 138552693194836)) (node (node (lf 105014031999119) (lf 1107975676205760544) (lf 105014031999119) (lf 105014031999119)) (lf 127557845942408) (lf 7986913369) (lf 1130504670667014152)) (node (node (lf 103915460010125) (lf 9076770962947600744504) (lf 103915460010125) (lf 103915460010125)) (lf 8191327264458147414166) (lf 3506497) (lf 1130512368188047382))) (node (node (node (lf 10134560903) (lf 140754334302278) (lf 10134560903) (lf 10134560903)) (lf 100617327796375) (lf 16443547813) (lf 1425454)) (node (node (lf 270353) (lf 9076473702282449567758) (lf 270353) (lf 270353)) (lf 12953575583) (lf 7584211053) (lf 117659824472116)) (node (node (lf 98967590576260) (lf 1108004263508508704) (lf 98967590576260) (lf 98967590576260)) (lf 1062962225558880396) (lf 2072701) (lf 140747891343368)) (node (node (lf 131403384938639) (lf 1153056759033544792) (lf 131403384938639) (lf 131403384938639)) (lf 1558296054108602394) (lf 3424599) (lf 17181925408))) (node (node (node (lf 9597722763) (lf 1130538762238869612) (lf 9597722763) (lf 9597722763)) (lf 106115288719541) (lf 9076870068535266164902) (lf 123155906297886)) (node (node (lf 10182981059645083369476) (lf 8707601871202370748430) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1459212463857246212) (lf 16443662515) (lf 138553498501216)) (node (node (lf 3825524773) (lf 7305739405685070168100) (lf 3825524773) (lf 3825524773)) (lf 14430150867) (lf 141303419248833) (lf 1071941932861472780)) (node (lf 925741) (lf 6510321749) (lf 3449251) (lf 891803996086911014)))) (node (node (node (node (lf 1089541) (lf 1062950677531951160) (lf 1089541) (lf 1089541)) (lf 101716973740181) (lf 1153045214564942040) (lf 94567664025616)) (node (node (lf 918828891648401540) (lf 140746615422984) (lf 918828891648401540) (lf 918828891648401540)) (lf 2056347) (lf 130307900154029) (lf 105565330604086)) (node (node (lf 963870386419851410) (lf 7305739397988488773654) (lf 963870386419851410) (lf 963870386419851410)) (lf 15638143175) (lf 974935) (lf 698134917183275016)) (node (node (lf 11611234443) (lf 1153055656032239652) (lf 11611234443) (lf 11611234443)) (lf 48934106488855) (lf 3277079) (lf 1130538755930636302))) (node (node (node (lf 11074183301) (lf 1130537660042870852) (lf 11074183301) (lf 11074183301)) (lf 65424633159703) (lf 7047258181) (lf 9297933711458680799248)) (node (node (lf 783713206245908614) (lf 1062926485121400844) (lf 783713206245908614) (lf 783713206245908614)) (lf 4362592311) (lf 925807) (lf 131956428636256)) (node (node (lf 999903581552459926) (lf 891813885987192864) (lf 999903581552459926) (lf 999903581552459926)) (lf 1679437) (lf 7986683961) (lf 1130512367248523272)) (node (node (lf 1062952877763674276) (lf 9076897063737167347768) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 9076798001593970114710) (lf 3227973) (lf 1130534358420930582))) (node (node (node (lf 11208351879) (lf 1130537661385048152) (lf 11208351879) (lf 11208351879)) (lf 9076653869361651925142) (lf 7986798663) (lf 1671244)) (node (node (lf 9731948684) (lf 891790796242812942) (lf 9731948684) (lf 9731948684)) (lf 1581121) (lf 925805) (lf 138550679928886)) (node (node (lf 1026919682631049348) (lf 1108015258624950304) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 909383) (lf 1711436585126035516) (lf 738675560435449868)) (node (node (lf 1071961176664260750) (lf 9076897090125446414440) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 2056413) (lf 3375457) (lf 891802896575283236))) (node (node (node (lf 1155085) (lf 140754334629998) (lf 1155085) (lf 1155085)) (lf 12886417588) (lf 16175145189) (lf 98967589650476)) (node (node (lf 116558232961156) (lf 1153011674090078222) (lf 116558232961156) (lf 116558232961156)) (lf 15369609413) (lf 2007157) (lf 8855220868584682405918)) (node (node (lf 319497) (lf 8560172045895129923620) (lf 319497) (lf 319497)) (lf 1089988771796639890) (lf 141303352131776) (lf 698140415144149006)) (node (lf 925761) (lf 8389369941) (lf 3391869) (lf 1044926383417786406)))) (node (node (node (node (lf 1409392645) (lf 1130537659237564472) (lf 1409392645) (lf 1409392645)) (lf 103916265447573) (lf 140752589668568) (lf 116557896908816)) (node (node (lf 3154370575) (lf 8560027915313891016712) (lf 3154370575) (lf 3154370575)) (lf 8389140541) (lf 139104396091565) (lf 112163071557696)) (node (node (lf 1302683) (lf 8560262110191096102934) (lf 1302683) (lf 1302683)) (lf 14564237449) (lf 135805995245751) (lf 698140414741495816)) (node (node (lf 1053937981860438154) (lf 8560262118987189125158) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 12618104419557713788950) (lf 3277089) (lf 891797948303196180))) (node (node (node (lf 1543577607) (lf 1130531063107223622) (lf 1543577607) (lf 1543577607)) (lf 101717107957927) (lf 15906709733) (lf 8265006115321614434320)) (node (node (lf 2214731791) (lf 8781388846397831544844) (lf 2214731791) (lf 2214731791)) (lf 4228309039) (lf 132507192058031) (lf 116558836432926)) (node (node (lf 53328528793617) (lf 1107993268392067104) (lf 53328528793617) (lf 53328528793617)) (lf 59928551661581) (lf 7047159865) (lf 1130531058946473992)) (node (node (lf 1433647) (lf 9076770970644182138950) (lf 1433647) (lf 1433647)) (lf 6510288983) (lf 3162439) (lf 101165472088096))) (node (node (node (lf 13356032135) (lf 1071984265065775208) (lf 13356032135) (lf 13356032135)) (lf 1515577) (lf 15638257863) (lf 1966192)) (node (node (lf 1543675923) (lf 1107963581577822222) (lf 1543675923) (lf 1543675923)) (lf 106115624304824) (lf 141303419363561) (lf 123158993305676)) (node (node (lf 100617059360903) (lf 1108019656671526944) (lf 100617059360903) (lf 100617059360903)) (lf 794701) (lf 9335178535360133824700) (lf 882790748511567884)) (node (node (lf 4362461229) (lf 1153055660998295662) (lf 4362461229) (lf 4362461229)) (lf 2056415) (lf 3514795) (lf 1062939682415673380))) (node (node (node (lf 9887797121270329483268) (lf 630578716770140168) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1548467) (lf 15906726059) (lf 116559775957036)) (node (node (lf 47832447049751) (lf 9076770939857856561166) (lf 47832447049751) (lf 47832447049751)) (lf 125908377247941) (lf 139104664576213) (lf 7527055302971760164908)) (node (node (lf 7046750217) (lf 8781541981979301953572) (lf 7046750217) (lf 7046750217)) (lf 64327403610133) (lf 3449251) (lf 747682759824424974)) (node (lf 12282405043) (lf 16980386013) (lf 3383707) (lf 1071947981182058534))))) (node (node (node (node (node (lf 1106053) (lf 140754334040102) (lf 1106053) (lf 1106053)) (lf 16308920467) (lf 15101321375) (lf 86871082516496)) (node (node (lf 112709673787525) (lf 7969633025762309292040) (lf 112709673787525) (lf 112709673787525)) (lf 1564843) (lf 62129722466349) (lf 112161863598126)) (node (node (lf 118208171532435) (lf 9076861015148939018260) (lf 118208171532435) (lf 118208171532435)) (lf 15503909063) (lf 139104664330421) (lf 7822338317239982850094)) (node (node (lf 7046897701) (lf 8781623046772594769956) (lf 7046897701) (lf 7046897701)) (lf 9003002018649834406036) (lf 3195149) (lf 1130512367651176462))) (node (node (node (lf 9463472261) (lf 1130512371275055172) (lf 9463472261) (lf 9463472261)) (lf 134702322458773) (lf 1990885) (lf 6420178585559972954128)) (node (node (lf 96216999387271) (lf 1153012773199069192) (lf 96216999387271) (lf 96216999387271)) (lf 12953559213) (lf 9298240007368016167116) (lf 117661435084876)) (node (node (lf 10551816850933027127318) (lf 891802890870751264) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 127556637982856) (lf 135805122822326) (lf 747682759421771784)) (node (node (lf 95119232770189) (lf 9076689898154307928120) (lf 95119232770189) (lf 95119232770189)) (lf 135804250415255) (lf 3350935) (lf 738675561106538518))) (node (node (node (lf 4764917767) (lf 1098987171132375110) (lf 4764917767) (lf 4764917767)) (lf 135802505339063) (lf 15906676933) (lf 9298239956233342550032)) (node (node (lf 139277) (lf 6051207674188580175886) (lf 139277) (lf 139277)) (lf 516127) (lf 131407344877742) (lf 123156845821996)) (node (node (lf 3557138469) (lf 140750776483872) (lf 3557138469) (lf 3557138469)) (lf 130305886822541) (lf 2072827) (lf 1130537656016338952)) (node (node (lf 131403384971431) (lf 9076843038133824847960) (lf 131403384971431) (lf 131403384971431)) (lf 15101272277) (lf 3244369) (lf 138005084799008))) (node (node (node (lf 9731907717) (lf 1130534364192292972) (lf 9731907717) (lf 9731907717)) (lf 4362543157) (lf 16577781959) (lf 112160789856286)) (node (node (lf 14161207443) (lf 7305649321597894688782) (lf 14161207443) (lf 14161207443)) (lf 140750441906360) (lf 140753663525096) (lf 131955757547606)) (node (node (lf 126456052375686) (lf 8560036937906308562980) (lf 126456052375686) (lf 126456052375686)) (lf 925713) (lf 141304224686305) (lf 1044920335097200652)) (node (lf 7583834159) (lf 2056395) (lf 3285391) (lf 1130504672680280102)))) (node (node (node (node (lf 1204359) (lf 1130522266074546232) (lf 1204359) (lf 1204359)) (lf 93091568025198314593337364) (lf 6510288929) (lf 131951059927056)) (node (node (lf 918813498284261508) (lf 972852292208558088) (lf 918813498284261508) (lf 918813498284261508)) (lf 1466523) (lf 132507057873101) (lf 138550143057966)) (node (node (lf 118209782210711) (lf 7305649325995941199894) (lf 118209782210711) (lf 118209782210711)) (lf 14564253893) (lf 1135041812513849524) (lf 8855392030659290234956)) (node (node (lf 860169) (lf 8781713118765142343716) (lf 860169) (lf 860169)) (lf 1761367) (lf 3244303) (lf 1071941932995690510))) (node (node (node (lf 10000375941) (lf 1062957274601717828) (lf 10000375941) (lf 10000375941)) (lf 9002857884217955877012) (lf 133056612319460) (lf 7084324422609508073488)) (node (node (lf 711647915559436422) (lf 1152999579327774732) (lf 711647915559436422) (lf 711647915559436422)) (lf 16980091053) (lf 9298226494919463764140) (lf 123159664394326)) (node (node (lf 122606218043535) (lf 972868784883023904) (lf 122606218043535) (lf 122606218043535)) (lf 630859) (lf 7986913337) (lf 882790748243132424)) (node (node (lf 130304812884133) (lf 9003056044246666379320) (lf 130304812884133) (lf 130304812884133)) (lf 9076798002144061571222) (lf 3522881) (lf 1044920335768289302))) (node (node (node (lf 11208302727) (lf 1130531064315183192) (lf 11208302727) (lf 11208302727)) (lf 135801968320663) (lf 15369543845) (lf 1474612)) (node (node (lf 79724190736521) (lf 738668406630514702) (lf 79724190736521) (lf 79724190736521)) (lf 12819292335) (lf 7584211053) (lf 123157382692916)) (node (node (lf 125356406571173) (lf 140751984590880) (lf 125356406571173) (lf 125356406571173)) (lf 1062970472097464460) (lf 1711436585663037532) (lf 698136016963354636)) (node (node (lf 855780147877691534) (lf 8781713156148537688168) (lf 855780147877691534) (lf 855780147877691534)) (lf 1827037) (lf 3490135) (lf 747687708499165220))) (node (node (node (lf 11476787339) (lf 1099009161364930670) (lf 11476787339) (lf 11476787339)) (lf 105565532897460) (lf 1908841) (lf 131951999451166)) (node (node (lf 117110136283283) (lf 8781388847497343172622) (lf 117110136283283) (lf 117110136283283)) (lf 1459221259950268420) (lf 16577880275) (lf 138554572243056)) (node (node (lf 2617548809) (lf 8560118002699601379364) (lf 2617548809) (lf 2617548809)) (lf 16309199059) (lf 141304157569248) (lf 1130537656284774412)) (node (lf 7583834157) (lf 6510321741) (lf 3187075) (lf 1130512369261789222)))) (node (node (node (node (lf 872488965) (lf 1130533261190987832) (lf 872488965) (lf 872488965)) (lf 134702591025331) (lf 123709958095064) (lf 95667175669776)) (node (node (lf 1171471) (lf 6125057697579801018376) (lf 1171471) (lf 1171471)) (lf 9224227824150015983770) (lf 132507057823949) (lf 112162400469046)) (node (node (lf 963870385950048390) (lf 7969822184643240591382) (lf 963870385950048390) (lf 963870385950048390)) (lf 14564253833) (lf 974903) (lf 698136016694919176)) (node (node (lf 15772000427) (lf 1153056755543883812) (lf 15772000427) (lf 15772000427)) (lf 65426915254295) (lf 3359007) (lf 738675560972320788))) (node (node (node (lf 13221666949) (lf 1130538759554515012) (lf 13221666949) (lf 13221666949)) (lf 93696104730989123407855654) (lf 7315693637) (lf 7084333429808762830864)) (node (node (lf 783713206178758790) (lf 1107962482066194444) (lf 783713206178758790) (lf 783713206178758790)) (lf 4362592303) (lf 7584210991) (lf 94568603549726)) (node (node (lf 999903581552459918) (lf 1107986671322202144) (lf 999903581552459918) (lf 999903581552459918)) (lf 7315497029) (lf 7852597337) (lf 972862740790706184)) (node (node (lf 1062944631225090188) (lf 1153056756886061112) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1777753) (lf 3260741) (lf 1130537656955863062))) (node (node (node (lf 13355835527) (lf 1130538760896692312) (lf 13355835527) (lf 13355835527)) (lf 9076626847213796245654) (lf 6912794663) (lf 1736788)) (node (node (lf 9731948680) (lf 972855590743441422) (lf 9731948680) (lf 9731948680)) (lf 4362543137) (lf 925801) (lf 117660629778496)) (node (node (lf 1368103) (lf 140753326932000) (lf 1368103) (lf 1368103)) (lf 581647) (lf 141304224719085) (lf 747682759690207244)) (node (node (lf 1071961176664227982) (lf 9076870070726705397868) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1810587) (lf 3408225) (lf 1130512369127571492))) (node (node (node (lf 42334217707533) (lf 1130538762775740532) (lf 42334217707533) (lf 42334217707533)) (lf 499763) (lf 131957033582820) (lf 100067101294636)) (node (node (lf 116560313360530) (lf 8560036925811680657422) (lf 116560313360530) (lf 116560313360530)) (lf 13758931077) (lf 8389566549) (lf 8265060166213724373022)) (node (node (lf 860199) (lf 7969885242734605287460) (lf 860199) (lf 860199)) (lf 1744981) (lf 3187075) (lf 85221680873486)) (node (lf 925713) (lf 8389369933) (lf 3416479) (lf 1130531060959739942)))) (node (node (node (node (lf 2483134469) (lf 1107986671322202139) (lf 2483134469) (lf 2483134469)) (lf 134702859493557) (lf 140752589652184) (lf 117657408552976)) (node (node (lf 81604190059559036492267526) (lf 1153011673687425032) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 4094074925) (lf 132507057627309) (lf 116561118134336)) (node (node (lf 1269907) (lf 1153040261929697302) (lf 1269907) (lf 1269907)) (lf 15637979273) (lf 135805189939383) (lf 85221278220296)) (node (node (lf 1417261) (lf 1153040263003439142) (lf 1417261) (lf 1417261)) (lf 12618104419557713690646) (lf 3162407) (lf 1044920335634071572))) (node (node (node (lf 2617319431) (lf 1062958374113345606) (lf 2617319431) (lf 2617319431)) (lf 101717107957911) (lf 16443580645) (lf 7822338300747308433424)) (node (node (lf 2214731791) (lf 8707754992490189996044) (lf 2214731791) (lf 2214731791)) (lf 4228309023) (lf 131957436268774) (lf 123155906297886)) (node (node (lf 53330676293663) (lf 140750642249760) (lf 53330676293663) (lf 53330676293663)) (lf 130305886871749) (lf 1693418338862825528) (lf 1062934733338279944)) (node (node (lf 3154436111) (lf 1153040265150922822) (lf 3154436111) (lf 3154436111)) (lf 6510288981) (lf 3227975) (lf 108862053597216))) (node (node (node (lf 7305658333200028598407) (lf 1130534363923857512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825655861) (lf 15638257831) (lf 2064508)) (node (node (lf 10134659219) (lf 140747018076174) (lf 10134659219) (lf 10134659219)) (lf 1153027620231151800) (lf 141303419347177) (lf 117661971955796)) (node (node (lf 127005875364007) (lf 140753998102560) (lf 127005875364007) (lf 127005875364007)) (lf 925773) (lf 25636552814) (lf 1130511268005314572)) (node (lf 7583686701) (lf 1826971) (lf 3539297) (lf 1071946881670430756))) (node (node (node (lf 95117487743115) (lf 1152998479547695112) (lf 95117487743115) (lf 95117487743115)) (lf 1548459) (lf 9224444023324234301610) (lf 117659287601196)) (node (node (lf 10256632915856606773254) (lf 9076861011850404134926) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 117111747289221) (lf 139104664576181) (lf 7822230229749414133804)) (node (node (lf 466981) (lf 9002902910864219226148) (lf 466981) (lf 466981)) (lf 64327135043605) (lf 3547567) (lf 1130494775464869902)) (node (lf 12148170899) (lf 14832804045) (lf 3408255) (lf 1130534359494672422))))) (node (node (node (node (node (lf 1138821) (lf 1130511270958104632) (lf 1138821) (lf 1138821)) (lf 1089971177462849682) (lf 14967038111) (lf 95667175669776)) (node (node (lf 112711552868493) (lf 8559928836122088685576) (lf 112711552868493) (lf 112711552868493)) (lf 1564827) (lf 68726792233005) (lf 116559910174766)) (node (node (lf 118209782145171) (lf 891795194289324054) (lf 118209782145171) (lf 118209782145171)) (lf 14430036103) (lf 134705544077493) (lf 8855355985369596788782)) (node (node (lf 7046733833) (lf 9076770951952484466724) (lf 7046733833) (lf 7046733833)) (lf 9002984002601856041108) (lf 3244301) (lf 1044920335231418382))) (node (node (node (lf 10000343173) (lf 1130522266879852612) (lf 10000343173) (lf 10000343173)) (lf 6936804533563976614036) (lf 1925351) (lf 7084261372214724771856)) (node (node (lf 96217938927759) (lf 8560117987306438590472) (lf 96217938927759) (lf 96217938927759)) (lf 16980123837) (lf 9298240007368016167084) (lf 131955086458956)) (node (node (lf 10551816850933027127310) (lf 972867685371379744) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 1044953874094915720) (lf 1112522164304265398) (lf 1130494775062216712)) (node (node (lf 130303739125925) (lf 8560262128882793775160) (lf 130303739125925) (lf 130303739125925)) (lf 135804116066455) (lf 3375425) (lf 747682760361295894))) (node (node (node (lf 4765048839) (lf 1130537660177088582) (lf 4765048839) (lf 4765048839)) (lf 101717107859607) (lf 15906676901) (lf 1294366)) (node (node (lf 2214731785) (lf 7305586271203111387150) (lf 2214731785) (lf 2214731785)) (lf 12953575607) (lf 1974385) (lf 123156980039726)) (node (node (lf 99517413499013) (lf 1044953867785797664) (lf 99517413499013) (lf 99517413499013)) (lf 1062970472097464516) (lf 2056435) (lf 1107970729612066824)) (node (node (lf 105015105872015) (lf 9076861052532334362712) (lf 105015105872015) (lf 105015105872015)) (lf 123159866687700) (lf 3260753) (lf 135250333057056))) (node (node (node (lf 79174032212100) (lf 1130537662727225452) (lf 79174032212100) (lf 79174032212100)) (lf 466997) (lf 16577781927) (lf 116558836432926)) (node (node (lf 7748434236364146507923) (lf 7969732108252646506510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1613893) (lf 7986913395) (lf 138552827412566)) (node (node (lf 1035927981531652230) (lf 8781397866791225835556) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1513271053890715664) (lf 141304224686273) (lf 1130531059214909452)) (node (lf 532525) (lf 1663131) (lf 3252619) (lf 882796796832153638)))) (node (node (node (node (lf 1204363) (lf 1044936279022436408) (lf 1204363) (lf 1204363)) (lf 93091568025198314593222676) (lf 1585320401323098144) (lf 138548129792016)) (node (node (lf 918828891648401546) (lf 1044909887320227848) (lf 918828891648401546) (lf 918828891648401546)) (lf 1400987) (lf 132507057873069) (lf 100067638165556)) (node (node (lf 118209782145159) (lf 7969732112650693017622) (lf 118209782145159) (lf 118209782145159)) (lf 15637995717) (lf 1135041811574325428) (lf 8855401037858544992332)) (node (node (lf 7046897673) (lf 9076861023945032040484) (lf 7046897673) (lf 7046897673)) (lf 48934106587159) (lf 3277077) (lf 1130534357884059662))) (node (node (node (lf 11074117765) (lf 1071964473856475204) (lf 11074117765) (lf 11074117765)) (lf 9002857885867424645268) (lf 1876069) (lf 7527046280379342618640)) (node (node (lf 783705509597364358) (lf 882782497342226444) (lf 783705509597364358) (lf 783705509597364358)) (lf 1135012671898681516) (lf 9298240007367613317292) (lf 131955757547606)) (node (node (lf 855771350710796430) (lf 1044926379994693664) (lf 855771350710796430) (lf 855771350710796430)) (lf 15772262603) (lf 7986815065) (lf 1130511267736879112)) (node (node (lf 130303739076749) (lf 9076843020541638803512) (lf 130303739076749) (lf 130303739076749)) (lf 9076770979996205891734) (lf 3178821) (lf 1130531059885998102))) (node (node (node (lf 13355786375) (lf 1130533263338471512) (lf 13355786375) (lf 13355786375)) (lf 7010591510958326464662) (lf 9003074085041038983332) (lf 1490998)) (node (node (lf 79724123619464) (lf 747675606019473422) (lf 79724123619464) (lf 79724123619464)) (lf 12819292319) (lf 925807) (lf 131953475846196)) (node (node (lf 125355869642884) (lf 1108013059601661984) (lf 125355869642884) (lf 125355869642884)) (lf 8707854107422429315212) (lf 1711436585663037500) (lf 698139315498287116)) (node (node (lf 1071961176664260774) (lf 9076861061328427384936) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1810643) (lf 3490139) (lf 828752501791981604))) (node (node (node (lf 13624270987) (lf 1130537662861443182) (lf 13624270987) (lf 13624270987)) (lf 12416630964) (lf 925801) (lf 138549069316126)) (node (node (lf 117110136283269) (lf 9002749776382260445198) (lf 117110136283269) (lf 117110136283269)) (lf 1459221260487139332) (lf 16577880243) (lf 9297933719155262193694)) (node (node (lf 7046750245) (lf 9002839860469435924516) (lf 7046750245) (lf 7046750245)) (lf 14295916691) (lf 141304157569216) (lf 1130538755796418572)) (node (lf 7583670289) (lf 8389402717) (lf 3219847) (lf 972868789379727398)))) (node (node (node (node (lf 1409359877) (lf 1071957876786708536) (lf 1409359877) (lf 1409359877)) (lf 134702322573461) (lf 1153045214564942040) (lf 105562780467216)) (node (node (lf 2080514063) (lf 6789140484234552836104) (lf 2080514063) (lf 2080514063)) (lf 1548349) (lf 132507057823917) (lf 116560447045686)) (node (node (lf 963870386419851398) (lf 9076626829067826954262) (lf 963870386419851398) (lf 963870386419851398)) (lf 15637995657) (lf 7986667575) (lf 1130481580922486792)) (node (node (lf 11745452171) (lf 8560118003799113007142) (lf 11745452171) (lf 11745452171)) (lf 65426780905495) (lf 3408159) (lf 747682760227078164))) (node (node (node (lf 13221798021) (lf 1130522267014070342) (lf 13221798021) (lf 13221798021)) (lf 93696104703966975552176150) (lf 7852564549) (lf 8855220860888101011472)) (node (node (lf 1187857) (lf 140746883858444) (lf 1187857) (lf 1187857)) (lf 4362592287) (lf 909359) (lf 98966650126366)) (node (node (lf 8191210140077751713934) (lf 140749836845088) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 5167947789) (lf 7852597305) (lf 1130522262853320712)) (node (node (lf 1062952877763674252) (lf 9076861041537218084932) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 53332287348821) (lf 3293509) (lf 90170355646496))) (node (node (node (lf 11208417415) (lf 1062977065811017832) (lf 11208417415) (lf 11208417415)) (lf 9076653869361651826838) (lf 16040927463) (lf 1753174)) (node (node (lf 9731932296) (lf 1044913185855111182) (lf 9731932296) (lf 9731932296)) (lf 11806208975238779568160) (lf 132507192107241) (lf 123158187999296)) (node (node (lf 3691372583) (lf 1108016358136594464) (lf 3691372583) (lf 3691372583)) (lf 909327) (lf 9445872513900345000124) (lf 1130494775330652172)) (node (node (lf 8781505959233624260750) (lf 9076897092324469669996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827027) (lf 3440993) (lf 1044925283906158628))) (node (node (node (lf 9887797105876965343236) (lf 140754334679156) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 516147) (lf 7449976939) (lf 105564659515436)) (node (node (lf 116560313360516) (lf 7969885230639977381902) (lf 116560313360516) (lf 116560313360516)) (lf 15369674949) (lf 8389566517) (lf 9298113863140357341214)) (node (node (lf 3825524745) (lf 8560181053094384680996) (lf 3825524745) (lf 3825524745)) (lf 64327403610181) (lf 3227907) (lf 738675560569667598)) (node (lf 1466419) (lf 15101305045) (lf 3441021) (lf 1062940781927301158)))) (node (node (node (node (lf 4630618117) (lf 1130538758749208632) (lf 4630618117) (lf 4630618117)) (lf 101716973625493) (lf 1594336947366314084) (lf 123154966773776)) (node (node (lf 87420906365067) (lf 6789149491433807593480) (lf 87420906365067) (lf 87420906365067)) (lf 8389107765) (lf 139104127590605) (lf 117660629778496)) (node (node (lf 1269899) (lf 9076843001849941131286) (lf 1269899) (lf 1269899)) (lf 15638143113) (lf 135805928259798) (lf 137997836353544)) (node (node (lf 3020201997) (lf 1153049059096592422) (lf 3020201997) (lf 3020201997)) (lf 119311441748119) (lf 3391797) (lf 1130531059751780372))) (node (node (node (lf 4764803079) (lf 1130533262130511942) (lf 4764803079) (lf 4764803079)) (lf 135802102669491) (lf 15638241477) (lf 7896125277042280857616)) (node (node (lf 139279) (lf 8781713105571002810380) (lf 139279) (lf 139279)) (lf 516151) (lf 1080995317913796782) (lf 131951999451166)) (node (node (lf 53330676293649) (lf 972886377069330464) (lf 53330676293649) (lf 53330676293649)) (lf 112713566560397) (lf 1693418338862694456) (lf 1130533257969762312)) (node (node (lf 7449468967) (lf 9076843028238220197958) (lf 7449468967) (lf 7449468967)) (lf 123709622509781) (lf 3260743) (lf 138003205521440))) (node (node (node (lf 1122313) (lf 1130537662458789992) (lf 1122313) (lf 1122313)) (lf 4362543159) (lf 16577847527) (lf 95668115193886)) (node (node (lf 12013707411) (lf 6125057700878335901710) (lf 12013707411) (lf 12013707411)) (lf 1153027620231151800) (lf 132507124990184) (lf 123159530176596)) (node (node (lf 100067236438150) (lf 6789149506826970382372) (lf 100067236438150) (lf 100067236438150)) (lf 630801) (lf 25636552766) (lf 891797947766325260)) (node (lf 532527) (lf 1728715) (lf 3162467) (lf 1107975678689460260))) (node (node (node (lf 112709673787531) (lf 639585916024897544) (lf 112709673787531) (lf 112709673787531)) (lf 1548443) (lf 1941613) (lf 138550008840236)) (node (node (lf 10256777031044682629126) (lf 972858889278324756) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1026937276964839556) (lf 134706483601589) (lf 7822338316140471222316)) (node (node (lf 303113) (lf 9076689887159191650340) (lf 303113) (lf 303113)) (lf 134704470204565) (lf 3178761) (lf 828747553117241358)) (node (lf 16308936883) (lf 16980353237) (lf 3441023) (lf 1130537658029604902))))))
set_option maxRecDepth 524288 in
private def p17203 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2a565c0cb11992b2656188ee958f0fe41a3496786ae0c2c230896693130d5c185846113112b1607680e68867007c2194ac389d22a5a21bc43705dd2b0613c8258957f0f6420c4abd85a204ba4c3c2cb025d24461cb8986921f243c1c889109577116453b4ab98402039a2f3c5e712da05d44af4ab787f20d2455ac3d908292ace1c9839512fd2ac62c285b2826310140984aaf8a7625aa556c975081a24924bdc35706aa25ea555c33100e12a8e3e987d507d12a1e19b82ec8b1725dc0ba896088670cdc219407780ee15e42c54a3f93fa2a5a4eec56b05c5037606e8a61022a269e16785ef880a27aa2f5c35506a623b22f3c18b02e225922f2c46302c5176e02b8aa282cf046c0b341a988f206a22e7c54913b913362668a8684c70b4c131421381be084a2e2c529134d16962a28a3e824f04640934129823204a2092c11902490f2e2ed83ca8b0716942c145a18bd616822cdc5e50b3516162f385c48af317bc2c243cb8b9e0f2a001c579000515de2bb8002955310ac2534a6f877e29ba529c54714a503de2a280f693e70b244f940e7823a039a278c54709e111f62a4847c8aaf15142ab4131823604c209bc11b026d04be08d812e8ab715142ad4a2380ae288a53ac05714e9285e02d8a168bbf10042ef40438086011c46f4aa785160a141284aa584de0a8c1384aa38226029c0af41b9813e00420dac1b504fa06e2550c04f06152a6e007808a8b3b0b342ce41c5809a292423181c503922a6a54fc04d14f52a76198834c9537059454cc23b052927e622f845313f12a5e22f851e952b019c00380ae94470934511416782ce04ba549c24908ce0582548c05b14312a3e1238116951b01541854a7b88ce29ea545c4e91513119c28f45ed81b604022c4c5ed0b112a1e0d18435067629f2542c19703992a0e00080fc8d3f068c03d40eb86f2008407545bd887611e426b84a88717009c0334387870e0f3c1c542d585aa07ac34f89f30cf916362c685bc81b3040406c80f08b1b179c2c6809c9503116423a4a7f88ea10b40cc84b903a516462f6859094fb11dc24440f5844603d211ec23d052929ee124816494f3135c5124a7789d2147a53ac45d146529ce1ec834688a710ac26243b1886e0ddc17743af875e0f5c1d8425788a60e5c181425584aa0a0c12b4a718bce16322c9c005022108be2f28592845708bc13d822a94df0fdc506c4030829045e02d8a0c8227045c006811284c7098c286450f805e052a286c2690d2112be1fb83c5082912ae28784250a19108e2578423095529b61fd8565083129ae2b7841a94d311340a94a6780d6022a532c4c509bd04d613f8279080a04d20b3c2cf05a2059a531c2cd049d298606e811094bf11141a284ae94bb0ef432a4a03888a280a292c5450ae1148e29184290a4916b608d85ad07d1296e1648a1e8ab30fdc1fc82fe883b156432c441b883a0f3420d45a38bd6168a52cc659027e194252bc405082904e632881390c8d2956035808c94a70db42784a5180d602b2109c21301e1293e0c9801093930b2416d49b3936614dc29a89aa936726cc29d89c8949b011c1814a4b83f60a524d3c52d0a56269a01ac03501e50e7e072839f06e52926231804d02c5291e006800f015929160c881cc89db10b42a384ed07d1290e22b84748bd317dc29f857b8af617a22a6c3ef0a9916ee2f685ba93db27b44978169125127b60c08175124515561ea83e7069106a60d484d9088615542b689fd13d92906231842c93db0f1428441a989b2110c2aa84a7094a15bc2b682a507f2290420a81a907b60f7426089fd13da27cc2858215052910ce21982ec948315bc15284c113fa27b44f981910a1608840d84a3f8a0a155a049c0dd01e5023e0478007012528f61fe82f1069128ee08c82c10136049a27dc50109f610b251cc5130ab9176615084870aa516ae2ec85db0b5504ce08d81328ab304ec32340f78802156207ac0f5001203da51bc33700ed28d601482e5889608840a842e385ca09e417143a780b20e9a50dc5f90ba50e9e1d38a1a9467091c0b24a3188ba0592517c203052928b600781109457037408a4a29806e00423c6c191036117463c7878d07d116de2e885b680e3047c03845fb88c211a40e7432782ca117423483268b2b17ec2ca4a278962074a512c4790979288e23381648bf717ec2e94a218856142a50fc19103a528761fe8382943711941854a1988d20c2a50bc46902cd28562d985878bce161a509c2a705c1163e2f2858e8bc3179c2f04a1187f20d22507c5450ab116c62f785b0941b11a40b24a0b8be617522e4c5c90bf617c22e6c5db0b99172e2bd85ca94130a944f84a078236047c0564a0589ee0a7c2a84a0388f2129a500c45f097927fe0c881ce93fb10a421584bc93f7108421184bc93f3117c29049f78bf217c24fac4b30ab927ce15282da83af0a2c0eb49f1832206da4f3c9e10ac117d619883e88bbf151415684a30ab516b607281328b3f17d42cf459d83f615f60c882a90529130e2f6859c8983130421384c28167025c4f340b18162002c05945758afa16b220fc5750bbe107a4f7c4b30ac127b6164856e93d7046c09a45f38bea17ca4f4c5fb0b29279e08c84b3058a158409389e58c0216662ed85988bf317ec2fc49e385460b6a4f0c5f90bf6169a4efc32f068d277623e828f07d1) (ReplayFast.packedGroup 6 0x145447888e292a7127404381b6924b0fcc5024921854e23aa20bc2d1082d2446162855f121f2794093490d896e1582482c5fd120717cc50248fd87e613d42a848f393ee1542478c53f11df15ec2ff48ed87961802475c2c905c1239e16481d291cb14642af48e3857e14542af48e187ae0e021dfc403077d105e05385ee877f0efc20b48c5814e074a461c45d02c123062bd85f68b9b173430048ab858e09ac4f1463f8882053221bc607013618121d8c44106fb00a40a7414386fa10da06cc05301b1000e00188ab028618fc1d889cf02fe23022c4c0330b11081e27582069183263c2208a4290d7113401b866a90d3015c51947d58066112c11281508cf30d6c359466d889a00dc17f463f82860ec44e784db13b1045e11881168b1b00dc336410182020e341854589888215de10f8150887310e417642d588722a1a0b3c32f08f9050e4ea80031156050c0b388c1005e0b520b3c3b1139e004c00188ab02e606240bf80c1134226c44c78a75006e00cc49089b7120a00ec03085810b620d4c4e08313066e059c4e343b18006063445542ef88d2058a0a1c0031156050c16ac17f131d050e00188ab028605cc4d0414393aa000c455886b10d206344e7866d00b6014c4e0835911f903f610c80fc8007000c18a831f1382273c0ba89a1009a0d4c1aa89d501b223f207ac44b02a101060fd82cd04a5000e4358869138e01044c780290006013c17789cf05aa268408b80f508d2058c2ce814281eb0bbc4e78041131e00a44e380f502a10b5617782d5139d0e2e1e683ac870f118426f4303855227c2177c317000508be04381c8843700a4026866c835711040a74143829e03d6225821a800703d400180630082263c014886b10d20c843368441134205440a181711361050e07a89b70082263c51a821f13ae24141c3837d0ca903d618e89cf0082263c4e3853513ae14ec51a89b08083010418e8181139d01060d58921136e254c0b489a1009a06044e7845d02ca08c40b181bb02fa26c401184390006010447e80cd028501064e38003016e048c02085af045e0bbc1d8890506ea03d44eb4041808216242c88a83013908761eb8414828726dc0a188c1036a07240cf83370cf1000e10e8002845f0de4177421d8356263c01485be835706040b4817d139e268453a89b081fb06ac0a5400381fa27040278003118203fe012806681fb03f41aa88fc81fb000c4608025003701240334003800623f40248073003603f44e08311062e26dc4e781c909aa0cdc32084df02ea03644d040fd938e248400d830107260ebc07f80fd139d03fe039831d136e072419b863e81fb062c0c0821c8037030c4a940039242271c03480b90faa0484001838b0082013c02689c113420e4c22a81bd0b1a0c0a001c121017201a4490890501b6006c02080030aee08bc53880fd01fe02741188393037606f44e08a1713411f5649080b912a61de609186108cdb1174220866b82ca058c0a8859d029d19a622681508bdb0a9416d85eb850a06da2f2c44d029d16fe025806686a300a40a5434b819a019a16ac9c702de05e410ec98f136228d410dc53513ad07261a583d106a1059e0108a3681bb127426f40d983961792022c90f07262442021c167008603744728669118a011410e88e70726072454f88f104ae16fc11785eb0ef21ddc0268463038a059411885ed1186009c10d80d88393059c06e88e50cd2231410e88e70726010c2f588e1009a118c0b181c9031623a433586af05aa2332335c4db11e50876021816701ba23943bc8777063e23a433588e1153e23c429488ef11e608740e285ea8cd7059c18f818b11d119a60b380dd11ca010c0268a2311e219a4473831f11d219ac2318165048e14c4470466b82ce03742f588e48cd3288c478866911d229d429988e08cd301342f5846302ca091c0c588e085bb0b1c16e45c388ce058a29bc1990859059e1aa816685d3109c25241678086059c17485c30fa61f5429b8a9f12fe14a44be898112f6071410ec21d05b209ca29bc96b0a6214dc4bf8a8b12f9170e021804d062a26120b3c0430b8603744bb81670cd225aa0b3c45d124a013453a8a9f02cd19a629c853312fa2aec4bf45c3808611b406e89910a5e2a7c4bf4167921a059c0918ab30cd11706559890c85d30ba44bb831f12e90ba618a831713050376021804d1431010e06e8acb01ba237c02188e7063e19aa021c0dd11be19b447288ed08aa010c466840d0bd6240c474831d11c629e44758335086a0d9c2e185c10b6216ec17483b90605240e2978535155d23b626a84d3099e23a44758a7911d919b618b866b82ea23a206ec35501b9162e21a8069003e068c03c8a1505d9037606e8961009e259a06ec58b063e0c5c5568925037a0374486812312f619ac53c841b026225e426d84d30cd903762c5831f062e0c7405f804b12e225d4556897b14f225e419a84d3086a0d9c2e185b105d20ee41bc86ad01ba240a335c66b157a1a2a4c4c9fb1485162e4c4858b062a2b0e0ba898293130ed45618989064129e622b8a78955f2b244784989809e26224c8caaf12ed26261ab8989061614bc232846113212b0e18889770a5e14d44bf897d158625ea51bc37905d502f601080bd00d228da567c43b08e929860258a60930b0d5c18584611309088e111838085bf0b2416f4acd88c2)) (q (ReplayFast.packedGroup 6 0x6243f5880914ea01ec3d44117807a032437f801302020b9c0c4811704ae0d4c1aa8a7907ce0a3c1ee828707aa0f8c08f811b039e174212bc015087629d43ad84d706a601ec3d84117807e00540b987e3022e160403041178af210ac3bf80d906a6205a01ec01505ce1bfc009810108760f9c08e83d5023e06740cf803d0b0215fc2d885bb0312095c51483490b7a047c08e8a2915c200cc08b83531012208c3cd814d0286211208bc82f022e205c0a1814d10d9095e1f383dd07aa0f8c55187cf007e2b9453a8a7b0f4a095c3ef403d8dfe004c080863d007e00f401d87eb0f5229d438cc189101118f600a85918192018208bc7dd102e16243d041018e72047408f817f0e9e1f5a06dc17f0fad004e37f87190e72032408f811d0c7a0044009846902fe1f5c019879d02021eb408b80da82032a3c40740db8076036c030857f0b22040203dc03b00c216042bc807a8e3318f41ee83e3061e1c64547831314f60eb4565471985ce1c6439484dd03122082394c63d08d22b3c173471985ce10ec31e84690e0b11d426e874a8c7b18f43928713105a0b9c1f3828f023a0a1c1ea83e3023e05c457287291452162418983490e5a1c641c18735066e0de453c81cf0e8206fc382463d905a0f9c08e83d507c6047c064817303122b943aa87e31452162418983490fce0e0c3cb87ef066e0de406b863c905b1bfc409c73902e61fca407c189101d1d860e78ae88eb7117423a47599442129a37fc18d0dfd1d3e51483248dff1bfc3a083570e2a035c50346ff85ce11e43a584d902ea1c9423184bc8df70604390422388f22902078c11d07aa0f8c079822301e1173e21384ac869f0194062874e85cf0b9c13f828f036e2b8437d882d0b9e1cf40148add07aa0f9c1a787690dfe1e2c05c80650e9f0cdc31746ff823e046c03280ac8b9f0b9c13f828f036e173c0c688568b9f05fc3ed844107ce0a3c143817303121fdc409845d02c6173c216847d01b229fa37dc02b0e7a00dc0bf87da885701a405c807885cf09fc14781b715c20b9c21581a30c9110ae1f383d50e2600ac0148027069e2b743a981810eca2b7c18f874f0eb60f541f1876107060de437f42e78df60b9c3e9818d0eca115c3b2827f051e06dc143817302fe06243aa87530eb2058c220842a8fa7047c08d80b5039605cc3aa46fb86720f9c1ea834d0182068c02f827f051e06dc06b862e885710ac53f458b8676162a2e7c28d07c629ec57642e784fe0a3c0db83e707ba0a1c1ea828d07c6173c37d81cf05ce05fc0c681890eb21f4c3ee885b15de205a3acc28d07c61d4c3b2875915df110422e8a7b15dd1f4e1ea83e715c20a3c173817f031a1f4c1a7827f036e2b7c57c4af18bc616dc1764aef885a2bb60a684f08fa700dc3eb830f06a61f4a173c28f15c209fc0db8af115e62bb41738aef03021ce418783530e612bb65798713034609fc14781b707ce0f541a78aed0e592bce13f828f036e2b841f383d5005600a41a78add15be1b02578c3e707aa1dac3a081a300562bc2577caef006e00ac3904aef8e5a00a43e846fb95de1bec579872115ca06340b1845d0fad2bce37d8aef15ca05fc0c0816308ba1ce237dcaef0df61d4c0c081690eca2bd43aa46fb87aa0f9c570802b069e09fc14781b715de2bdc56e802b0df62bcc3e846fb805606040b486fb067620a457a87e695ef1f740c0816915ed174605a85d095e30d3c576882e95df09fc14781b707ce04741ea811f14520d3c578882f15de1daa57cc1a30d812bde3fd885b15eb11740b14af187aa0f9c08f811d14520d3c570802904fe0a3c0db8af10e2605cc3aa816308ba06343b24af183462bc4579c33b0df712dc37d4af18e5a05cc3f3816308ba06344144aef83462bb619d86c095bb2bb456e876895db067c0d187da95d72bac0e081bd0ff52bae1f383dd07aa0f8c3bd81bf0ba12ba608f811b01690ade15b82d695cf2b8c18e8ae595ca05a40bf872495cb1f340b9872095c72b8c0c081750f992b8e3eb81690fe52b8608e811f00212b7e19c83350eb52b760d087528b4b0ffc15585a490d711a402d886a829b08840a64adb891a12542164ad9888a110c1c04ad7820a042c00844fb893210041b583c105e22af41c089df09f52b5627e850308592b4e4718a1b081d2b461678407021a04ca565c32b0646116c1854ac9859e04240974abd88e20c141904a19824e16562ca840e8277185c09d86b883ab0b1450c41d183aa0a140e84aa7954e073a55dc51313c52ace1fc8a0c941f0fec5074aaf8896053a556c3ef14092a2e1b880e6950f0a9c2b482e0944f0b1428c8a2695070b142b04a71853a0514133820e946f111c0a74a0f8ad2283a519c2a311d523be29f88ef0abd289e07d8563143327940944a15812a289a4f7c44702990efe1fb83be8bb30fd42ec49e386d20ee41cd49d9880610624ebc15b14c5275624b848f891e10b24e7c2b912f9271e15c855e9383145429f49b7858a25f24b3c2ad12cd020e1fc841480fb020c03e49b18bf2268616289ee80fb01f40084991810e128c4b8498f87b20d324c2c08701ad259e1fd89669307014c0e9453d91de14f24c0c36f01cd259e2b2896692ff159420d497d8a26157a4bdc5f1140925de2238150846b0a94475415782ae08d24b8cab5069925ae029801092cf126c507496189ea) (ReplayFast.packedGroup 6 0x9dc11b40df81be081a0d4c447035a053a0b0c04b1455036e06d818d02e623d206dc88302ea221a063c051016902f609e864680bb1354310401585ce017400a80c3017a01ec009805b00ba005405e807b0026030c0298232817b063406d401580ba005405d873900f61bea02eca7904ae01ec00a80bb00ba02f40c48816817b005412b807b0176017400980bd00b61c64029835903121dfa02ec05d0876095c03d8013000a054400a80bb14f22a040d485bd018e09ac29183070c21017602e801504ae01ec05d801300ae01640288a790b7a05841ac81730fd505860b9877a80bb095c03d8013002a0a3c143811b02c2116c22e845700ba073c2bc40bd82e602f20b0c25700f6004c00281ab0876054400a80bb050e0a341a7825302c211d426e85d082c30a3c143805302c229e40e9434f88760a341f1822109e2123c23a407b805e01ea12bc01515ca117412b81af0e95095e00a8ae502fe11743f081af8876095a0d4c28f050e2a4c4c18a7a822f06a408b8738835306a43f9816d0fad06a60bd81870f99045e392816f0e4101ee22381af029d005608b828700f609fc16d83dd0c7a013c024811b02720134002811d07aa0a340318015083210541e2831f01e62b8c1a7844702a210ac0d48228822f1bfc3dc804d00f6155408b46ff80f605c43dd407b80f618f4024804d009e012c3d387730f5205d43d68a7906b21ec231ec013004a2b821bcc31f075101ee03d8005004a004a078c1390c0501ee31e807b15c20124026804f15c60c7c07c83dd07c60eac078837902d2010a03dc63d00f60134573463d888e053c0d7801300920a1c147804d039a00f431e8a7915d6018c30a463d80260124143828f009a073401e811b069e018c21b437987c60f541c183dd01f20eac3f787eb0fce1e5c1c983790d51187e147827f023e0234047802f03650b9e173863d0c3e1f6c18e818110ad0b9e37f861f05ce1da4147827f0366035431d4703823a047c02d80108c7b187c3ed82e70ed20f9c1ea83470c7a0a3c13f811f004a06cc04846ff8c3e1f6c1738769051e09fc0d9863b019a18f60bf873c8c770f9c1ea811f011e022c01883468c3f0b9c3b4811f005e0474008863b107a187c1aa878a8c3f012430f463b809e187e39e863b0c3e014c02d863d0f151b0601780108c3f0b9c3b4857f823e00bc08e801085cf01cc173878b0c3e15fc0b9873c8c3f1fdc02980128aff0b9c3c580730afd0b9e08e811f0d821cf417387f706aa20f4027831710ae0044014861e85cf1b0439e8073009a0b9a360c0730c76004c02d863d86aa20f231dc1730fed187e0b787da8aff0124173413b800a02d2080c0530169005608d813b02360052063c101018e15fa308c17306a61faa2e8c173100516f60b987fa8aff0a3c143801300a6073c024811b0af3035c058442b86ae0d5442042ef80b60bba1d6ca7b07590406069803d0c05031e06380d302010d3e3c381750ef5040606384d909ae00f400983dd07aa106408080bb0186016c119c18d069d06f60c687c08203046c0268617020204ee308813d0c3d04063e081750f71031e26b801300a6012405d80c382e606343f940bd83121f8a05dc013000a02ec38a8053018609fc14780bd036e06ac57240bd8186004c05d871500aa014c028843b0e4a0a3c1438a790e82073c0df80bd08b21c12061c01301761c5402980c18e4a05d439c40bd8e361c9439883dd050e0a341f1874704b20ecc1cb82330e0502ee00980bb00ae1c6c04a803d0236033c3bc871c8177025414782870e4a07340de803d019e185201ec03d0026031c06180bb0e2601243a6403d80261d4405c80c10eea012438e4015827618ea009c42b05ce00f4009807b020229e406c8015023a047c0088029004e15e421985b30b0e06043bb8795017a1eda2bcc0290afd10ae17383e707aa004c03d8349020229e400a828f023a09fc08f8829066e004401481b10fae067c360434f8f0e0d5441c401582020b9c00a8a790ec90056009811d023e00540c087528203004c08e811f002a004c01e842b02020f9c1ea807b06920a3c13f81b115c215e41a7857f905206043e84101820215560148ae082030f741f18555020211a42bc819f0fae062c3e78a8f14f60c2c18a83ac8aab15542bcc75303021d922aac19f06a61f72215c28f050e00f422e801302c6074c08e811f023602b4032801084af137423a41178f6e05f43dd410187ce0f741ea83e30ebe067c551407b823a047c0158010807b01ec01e801307ce0f741ea83e315c60c5c3f58169154501ee01e807b051e04041f3827f007a06c400983d515ce0d2408b8ae104ae067c1a7425786aa1dda08bc3550f05040601e810115c60b9c13f828f007a06c400985bd063a1552080c28f050e1d8203dc75502d21d4a01ec11f023a004c00ac0290021004e08b80150dfe004c08082e704ae10ac19b875f007a01ea215c82306a60d54417878308f2135c22b84bf039605cc3f34257802a045c19986ff0026040417383e7051e047413f83dd07aa0f8c08f8a29036216f412b817f1545095e1a9825680f701ec3af425782fe1f7200ac015022f004c39886ff02020b9c53c83530e81005617386ff0026040421d80150ebe05cc3aa875b09ae01ee1a9876a807b0d543e9874c802b00f406486ff0026040408b801502e6))) (q (q (ReplayFast.packedGroup 6 0xfbc296487b893a1382159c25f0565177620282cb026503d611080f48aeb0cbc1a6445588aa2932266c33b003e2bc4266455b87fa0e02079c00d01e5155e2b485568a5b0a6c207828d0baa17742f985750efe14b416b4501854e159c07b44918a260a6443d890e82cf12440b3449f893e14042ad4a698ae608da486c3bb081d04a6162812885870b0c146474d87de1d323adc2c3121910f621e875a94b30a3c00a847f04fe06da102c11d0409294e15085509463062c0c4817d113528a60058005012121e606480c510f1288600580050115286e234842c831f0d140c7487f817e032443f4885817e03244424a1581921c723b4c2a903661da40db48a1864a0bcc21645cf8812107210cc36f0b9d07fe0ff82188df7046c37d472b8e5606240c688109133111c256487b93c2271a20ec41d0c051b4628a86d08f4f0aac56a855a8de3032c378474b8f4e1d2c0ba818b113d1d2e3d388a302e2229a382c705114205a444c470582fe05cc4b146f9810a00422e7c1fd15891656223837c85ff10842e7421989fe294a05ec0bd0ca1063e22282fe830b0a0c13c822c824b1654092418387760ef4354417984321c120b5c16b02f2060c0b78187030905e60b5818f02f206120c1c89702f6257a0b5c6f90e9605ac0c181848e97265c0b688a68df325b44b28177113504fe204813f14b2185a1d2c3a50265112622485088de30314064887a8c5b0a2c13e822c8c5718ac31646358e960a52316c62d0df207a431a462b83e218aa312c3bd0ccd078631281f103c1189631281df0c4d07860f086f082af0aec0ab462b83be079c315472180161c82316c1e103b218b231ec5f913d20644166863c93df15e44f7850f03910836279820c84770a5411d81cc92df05144b74a138896142a247c0510221054e2478153088e0d1a3e8c0490fa202b2507c007000a02b2503c8450f0d1f9e01480668ebf101c3af42bf857e1f9a4dac29b0aa513b623284ec8eab0f643aa49b387ea2812229c42908a50836074820c846f0ab411b44a5888e1292275c4eb0a1521f606280c910f908162a38205052926a64f485f90c7926462b6823493070b2c4b5c2a505c1243e15c890e92bb17e44be495188b610b2086c2cf02190d0e1658342921f099416b475984fa0b6a221c4430eb1239622388a88497092c0e648d7896228e2467c19113e223360d988c9805e1742454c02902a122264fb897c90db10f423a84290a151dd622081b48e5b117439642b385660b5a31ec2c50ee90af615e863c90b710842854857806e19a2422c009001a019a07ac02f01e921063e08572907b023c45b483985a20b6a417c2c9068503ce00280f28453024c114482d83a6073c0298a509053148c4da43ff855614141ff855a824f0b14093482385fa03bc50e4821845200a4113481785462722407c305065120260268a3090070bc41c447fb87820dac3fbc2f114391fce22184a68fdf2a0c162890e8453089c114814e8fd7111c25347e78a32158a3f1c1c314c51f861b583c107fa0bc41c047df884e129a084c109020600423eec7db00ae0732394c5470e511f6e0e981cd0faf118c0b247d3911e222c0b788888fa3001c03347cf81fe0094005808a8f9b0dc41f44229844e112c11446fb83f61bea0cdc19b05291c5616287148f83100424c855a8f77101c09b47b7859627aa3d8c3fd068d0436203810d026d0e6e28b8369077203ec1cd4185913e22540c288a28f5b0f841e983828f5311c426f46b3809201340e641f583ea1aca3cdc2a904221e6a3d3c189031a05cc4cb47a590d21cb4097458b858a162a3d0c8a502ea22a23cec1fb049d1e6e0d382948e571cac0c5873a8f2f0dcc1f44777858a10e407d87768f2b0b0c4be478b80922a523c3c04b0229081e2d182068b1706440e689ff012a12c42c581268b8701342e14783809a0592115c0270455162e4f28a82892f125c2c5477f85361542293c45f0a4d1dee24e81b481ef126407b4779893a06ca3bbc9e502491dd65418a15024d1dce1e6898e8ed715240ca82948afb04740fe857c8ea702ac3a94769828e29523b2c9eb00d61c920b1c25300ae058a38cc3fd0e311d8617881c88ebf2b5c099475586621c923a9c0a900211d460ff84f08e9f24dc4a8853112b91d361fa86da8e9707f4008474787fa0bc430883808e831c6c002802b06160ca239ec1cf0e5a074a0cdc32f0662066a39cc3d507ce18ec1a64735919e23340b788d6806300c419547318a6e0a520d5c02f03551cb602981648e5307fc14a471385521c4a392c13313d6014405742ff80620bfa390c00f02291c6e1958aa10641057e026815e8e330bc41a34715812e049a389c1b30e0b084414a46ff832a059a37dc2cf052918f607d81248c230f7c1a345e58af2053c014832a889f0bcc227458b855205240c881b2897312e425d842c85ab0fec4c8413f827e180a05cc0b90b15007600e82d488730afc4724023804610e20a6c44b0299050e01081428ba311040a840fd805e03f22dec2cb0bdd085e4d985290a6214bc4d440df842e037a2bcc0370bc915561538a0e891f00dc534442b858a157a1a7c3f908250d0e2b38a1285cf10142b58418851b103c50d855e850f073c0e9806b12d509de14d88fc84af0a1413c849d036d08e61c888c8846f128c07b4233867a0d0c1f442078472) (ReplayFast.packedGroup 6 0xfe00c830d0632063441d801f86a6217200cc01f02ee286c217805b08d200fc40f804700be0a4c4158019066a0bb406485b90b060c2c19583a30f5e00ec0304293831a011a0bbc047003e207c039c18d106500fe00f881f008e2a842a3818d02e621643fa84a5007e11a44ea401f808e017c1928047003e209400c844100e620fc21a833505da16cc2f08177033a0a4c41a88428527132c53e4177803e2094039883f066a011c00c843505da16bc22085490a8e18fc216845d06f21fb442381770442202a023caa1003e0a4414080470882207c39983b100e606dc41a88430e1e0a4a039c01f103e2a8425284dd1095011e00f80470e66007c41d807302450a4e1ab878480e7007c41d80730316202a039c01f00e5048e0ba87ec808f011c09182930e7e111c180ca1b15010a4e18a8aa10a8e1eb414985350a5e219c43a84a5007e11944ea42938a920f9414983db07a6213c42984470a5213b442a4123808e2a842a482910a8e0a2442c882b00f6111c3b38a1b085a0cdc3fa846110ba073c0df8684808f2a842a4854707a60f840238301024620ac42e833508c210b4225885f062a21341c08377109a0f6c1e987c3082a10343854123824620c418a85470a921184216844b104d048e18a83a11436112c19a83ad10de036450d844b0f22214c55083db05120f4c20a87c513d6103437a818b0246206c54787b4875b0e84027846906160eb429a818b10190eb61ed83e1151e0eb21d0c5490a8e0e84230842d089605d43ff83150a6a1fc21d0c1750ff90c0602385490a8e1cec3a18461085a112c3a281c18a5214d43a483a10e6d011e023872f066a1cec26584b108fe2a8414882890602137c38381c1039e1cac02a8a7b12a22a4c3a44047899612c423f8aa10052107c21884df08660cd4266831503820ecc0238763089614d43b641c189620a4414481d305de1c1c0e084ac8867132c2588291051210cc1d981d305de05d43f4443388fe0a4414081b70eba0ce40d18700808f007c0238029029e06741ed83d30a920f9414984ed08620cd424485e30b6e10cc3b7852f062a21da20fc4cb08fe20ac19a882b09622a841e983e109be0c54426841f0896217c1c083770e19107e55084b10512286c2f287f513fe06fc383437988a2115c22c8843109211dc273841e860306ec0df82ef0e4d01ce54f8a351425011e2988644807f15242a28898803f15242a3803f003e1104403401f9002007c19a8337008e216403d8766808f00fc400801f066a0cdc023807300f613643b840739002007c19a8521031605d440a87f9153e28d4001852910cd011e55084a510b2011c0a5401f807e20045508301003e1294039814b012a0c9402487e7019a0de43b340739542007c252803f06020a44140814b008e01cc0db8325005227ec0a7414b8a920a4414484bd0982118c0e6401f803e00fc264876706aa1e2406c87f502e6052c39d44c9807e007c0238355095a06340c587170f022a7c51a87930a521e42023c0d9008e05d40c6872702970124551404782ea1d5a00fc0471002131c1aa801f00e600fc06284e506f20634219818b02ea16cc2c3858506ce102429284c901b2118c53f87810f0600a4135814a89931a7c3fc43798a8e21643c48435067603642d787f50b7611541c68513152e2182023c03f09b2111c01f8379100a05cc40281750e7605d40b88811146a00cc42f88630f3e011c43044ad8f1205d43be43798a8e088a01fcaa10a9215141a98379007e219422384ad0b221d0c3d9885d031605d440c87fd146a2a7c26447b389ba21ca2c8c547031a05cc42e87fd08ba275201fc353100210d419a87b30e8600fc00c82ed0b72160c2c847b388fe0de41a98aa109be0a4414083b106aa1e3c0db870f80520ece0668a5486f30d4c1808801154215242a383db07c2129443283350766217422084d3085a116422e88710ffa05cc289874306f21c3a1d9c80106a62a842528865066a0c0423684d106aa0c943c78029076610840a7804905220a0455181b6876711b41808aa1064a0f6c1f0818b02ea20643fe8869153e0ecc3d98871072e1c3a562c0cd01fd12962a4854509492006400835310612a8e06687e6900320044158441106b15242a3880788ae10b2400c18b031a05d4403872f0fd2013453d853110690cee00f833a898714d42614521831a1cfa261c53b103505661c88800808f20ac0a185af098616ec290845108ce117c3fa885d008e11541c681590a4514862a3851f0a420e3412484550fe9056611884b702b11eb622587ac8aef15142b64033806615da43bc5290f5a214a431c8630a5221da3d6c5470a8a1f543d6850895430f941e9834900f60d1a0a5c2910502052c0a88447036d2a5640f844d143620ce0b987f48a6314c4294880712a220ca264c8710a5221ba244c47709921222549c5290e892a060ba8726903f110440f4a1b8a92151c50d4a7f88c615241aa84c503961c5a1d0c54708ca0e8428f4827906614d44134a13908e14a442449518a8e15141108a12903f15242a389508c8b15241f2829307b60f4c41a84ed10490cee19d82ec8c8702f432c4487890e2032320c5490a8e113421645578a7614bc40f44878a622152242c2a70aad120e2418645090e1902241c4850906190a491c7d3030e05ec491424b8516092a526c2b90a5b)) (q (ReplayFast.packedGroup 6 0x224453a890b007611dc49d821b1202008403085810b62050c4ad843d003a22d407a858c803b11dc49d8337003a0564175892b00060dd4110814d093612aa386c31f1295086e10d889101b30c5c4a1870d01b20d4c4ab421b843616242c6c17f1255086e10d870f1121086e3e3821b0b191c3e0c489348a7705a449545358a6a252a226c44d006511de387831b08ee253c387894b0e2e24ac29d8a350e4514ee29d894e8e4714d44ad470f8e1e224238bc4770302253a388c18112551c3e23b8709831a253a29dc53b129511de38484770e1b0d5446d458d926a05f449544778b1a012402984768b1b1c34495831d11221f1c2c684628e1b0c740bf88908e1703644ab4709861e250a29dc53b12691c1e1f784f70bd22812004c009000a0452381c11d00fa2962380c1b50dff215c0e441ad803206b21a7c565069d092e141824a8b1b00642c642df854a0b7a24fc401093d086e00c821a8df3110445446f589261bfa36ec0190fb108ee166823a8d4f00643cd4179803205e234fc20309e10f861f0840e8cf315ac4c1466d810e1dea335c1690302267a218c43102d205fc44f4669859a0962322c40502651906505890c824b0eec09246338786106a02fc05f07ee2382318c3ef0efd18be1de85308c1b0fbc20745e78572279c48745e5896e026c51345e3814e07322f0cac312c5176e1fc89708b83248c3e9892f02da24a21a7c3fb069e12644c74045808a17044ba45b988b62a32241c0bf10f11206241862f0c62120431945b786c20d8c30645ab88120d8433c86a68447074c11181cc883f1d4c0e9429180320a4420f81b109b20a1a046c00b000a02322c9c1fb13ad164620284188b0b0b442f741678332059a2c1c2d1014e04ba276c191039a27c427681b0835b069c0d682948aaf15e42ca81c88a630fac207441987f21062253c43b09ba129a297c019030206343914227851609f41134529806e15e418186688847108c22283488a4301fc37c44ed888e088a273c57f0025133600485928997132c4478173125d132e0c68175111513263ad89e51475130e1cb893e895b029c1688a1e894b0b444624489880e0d2a243c46f13a1121616489fe88f7179c0be818102d2265a23bc89108c705cc4984435886a133220fc291083d11661ab894088a3021c1a4444b93ee1762219c17f02d20604451443192be05cc44b442f814e043216ec2a305b9109e4c5817512d10d2e053834a866b0cdc19a88b2883f00640d9440d80320a4414081b287c316ac16b43d3920617521d9c0190cd50eb62b385a485bb09ac16e43a984ce25ba127c1fb04d60b1c12743a38eb627dc13b43a1824624221bdc18102d2266a1bcc40307550dde1648a4486970b444f5433b8bf21d6a19cc2a305c10c9e19c893886030f7c3d84031804a00c2120c24115310bb623c847b03a507062108427095105de19382cd15e9056621a833a8247048c48383951285048e1c983911215017e1fb8414808f0fec242401f806e0064381886a8033006402f831b003d00fe04380d2803f007c00c8641007e011c23381c0808f007c01f8557003e121c01fc03f00be006422683d307c228d4023403f87b60064226805f06220c6c1f08641007e119c1d48579003e11b433685490a8e290406e84d5006e048c388815910a2062c40c8a35006621bc1bd87a282b3006402f83110636190401f8467003e0d4c41b852f1091048e1ed83e10752062c091835306ae202c41b88490f0a0e543d582470bb616fa091c84310e20e44428403f8032007c01f805f062205d417687ec807f006402f831b003e00fc0ba87f0807f0064226801f007e05640bb87d50066130a01fc3db0032113402f831106360f84320845f075219b400f803f0af2151c2a285090245056600c844d003e151c2a2837b0a1205620e0c17503161f920bbc1750f3105660ba87fe824714d4433849d09aa1c440ba81590fd9007e02f803f00321904226857907b60f4c1f08377063a0c6c42c883b109a048c51a803310be0e143cf866d06f6127400f817708be21841d483910db905de3fa82910512073c42e84cf037e1c2200fc83b0a92151c520801e8247017c00c831d06362134320881102e21fd4233853310c1017e00c805f024605dc54a80190c8220ec22e81730fd905de0c681238032215c091822100be1ccc3a2881f03821cea091c05f003211340bb8733103e048a149ca810e7505de02f801902ee2a540c4880a82ef11b4395405f803211342a4854702ee2904320845d003e06342a480190a8e11340bb8a4100bd05de00c864102ee0a4c180845710650c060b982ed86a61ff2149c73b08ae017a0bbc18d1501048e180873a807f00fc0bb81230e762a040bb803f02461cec00c857908fe0a4414081b70c82119c3a4872b01ea2a4a091c177003219041bb829308c60bb4091883a85db0a4c00c857908fe0a4414081b705da1904231817706aa12b2149c0190af211fc1488281036e0d2c14982ed803200dc176434b86ee0d2c4214377862200621a5c47f003215e41488281036e0064188803706ae1e14176c049069505de00c803f0c82207c22b831d02ed0a4e1aa83530f1d05de399805f86a61d0a01fc03f00be0064320818d152a0ca422b845d02ee05cc1a987ec82ef05cc3fe404780660e1201fc0190c8200fc231831900e5) (ReplayFast.packedGroup 6 0x29bc32b851312fa17f430085f30aa6281423f864d081a0aa4134832d078a10541ee87110e2e148c089881d1356245c1c783ca8677077c32582b912ce197432a82770be217e44be865711c6157c2b0864f0a2212c416689ff143e056c05083c3080610541c5810700fa1c2c00842b3867617c2120c6fb0cb20acc2d3870d0ad608d211dc20303220b2415282410c3e1624416823b0976178228cc64f0a32195a391c6990a321ac2386c56b130625ac16382bf0cbe198425b851512b227e400047038cba193c4b086548b4f194c15986590df61c0c32985a7082e191c2d387270ad623ac151827d0592197432683f50e191c0e2b587228c7b0c7c06a45a78c920764325458b8a46000423cc5130cad0ace32c86fb0e561ccc32882b303e2180a15bc9670cb90ace20b864712ce197415982cd0c7a162c2d3815b056e1c0c13182a908f10ace159864e8e671cbc32844c989921a0a397c1df0c951cae32884b583ce19221afc35f0c050afe264864a857b0af425a82be8e4f15a4490407580ea22da391c07510791c5e139871104e11436133850c8d27098434940758c0601d432446fb8ca60d7432d46ad8d5a105c34445a98eee1a6215fc5990c020afa295c2a90df50f4e204852a85af029c3ee8582847b160c25281c704fa091c4e440cd8a4603320b2c58306960f6c05382d102360ddc50f823d00ae12ec0b242c38a260b0a141c29b0572293414182d70b5217e42f983d3138d1c4e0cb862e849f0dd40e1824e8e230b34525461589761852387c0a1014a0042100c01904011c364d4897a8c5f034c06a8025012109060c8878d14b218bc00c824084cb099400842ff89ca0bfc01d470b80ca035a384ca29019d0e961d2894c835b111c0d643b7876e14c21bac2c706e90c9e167832682b30e340ac46c180922b12148c9f303220b2452c82a50d810a2614482908e031034389435b86b6194a37cc5150d251bce2828388840306441004203802a080c52c46d1842e270a2adc3630c0514760c68173133d146e28d851d0ab51b0e52781b08c3f0b1c2c040c5817e0312100c15b0402139c14a420388fe187a100c20302ba0802360c1790361156e11f855a8d2310ec3ba468f879a29ca026c04d00cd19a63a582ef0651190613782da8c6323340db4175928e05d449642e988420ba201dc4e300761312297c52f0e7518be0db84470361156e3b5842c844b156c1128a1c8c2b11c42714611879e1842283c0ed0fed0bee28382fa87c30ae41f0460d81121c02132c11d0f9903ae13280eb0d2509960758264821f043c083801084cb0994347438b879e0e2a250c1fb04b1124e250849308590bee17d855a8bdf101c16889eb026604143a945e193aa10322ddc35b0c3116d60ef86148317062c4b442418482160425c81ce89c312e427045b382ba19a22d8c2f1078a0c8a275c4eb039914ae0c1852a8b5f0d8437244a995b212a20f7c1ef0dc9163e30e81f10da9081e10385fe8b1b10945544589811a29422c3c5230da200022a1c46f04ce150a28bc2a10a2d16062a38a2e8afb2a6c088423d85920a940c8823d13e507be0f786c2883f0b4408d849d0552064424b83030e52103404484b90afa107a062c0c511590ec61d885508a770b3c193806b0bdd08064ea82008a6b23f44fb88e28a570f1c4a642e787f20b9a275c0e309d5095613982548a2f23f4505862e89d7015c08a42d78b4e174c2f882d70c1a14e431842b38536238c4f082b288f30644166859d0b161ca4206815d13a911de23984e488c709ac40b4455814627aa1e9c52b0aa104de2038ad7026d06e61e9840e8147028c0dc443d85a21d4c097443581462b221e4c3ef0c82281211bc569046d049e5418357024d0ece28285de84630fe452b41598462148c0ac43b189e6154c23f8746873315ac4b5437b93be10b215bc29b056d097e12f85cb0bfe26da1bac2a314950d6604c80970de50cde1bd85e0866b06940bc4201832209ec10081b30d8227c212fc3c90a260e62075c25f04ba1a4206cc0d901d50c9e20282eb821204ca172c3ef120a238a141c2b9053629341f782d70a6614e447989c6843712745044215872a0e4448941d78506075a0e3c0a703a107164898917072224520d6c1ad029d00de01b82e483531c641ef87f6831705fc452417d82e622720b8c17102fa22520acc5170001050e2028a6c81d70cd445740d9866a0c9a066c5130001032613b85f10bf2273a03cc8f3136d01861cf83e88077138c23c84e480430f0c506401d842a13aa000c001003a2242000c0010e110076000894f0e220074001803b1262013401089570002253c3e387c9088e00a42ca8151076606a40d3818b08d224d44a186a704820d640af81c711b500ee0008175129d0086000894f0f8e1f240c681750302062c4488931125624d401481a903890076000894f08ee24ec0c681750302062c4488931125624d400e88b5017210d438588da803b28d44ad8001129e1f1c3e480fd038a255c1a98943062a14d2000c01d126214ec01d88910e1a00ec448831712861be410483b1033a00a400e893108ee24ec0308589146a24044ad8021028616bc2d985b50b76161c2c7845506aa048c46d85bf019a02dc45a833700f200040754061926a00740b889308077118c00ec0d9112200ec00e870e80770324448401d81b2)))) (q (q (q (ReplayFast.packedGroup 6 0xe344558009102e0d7420483c70306251c0ba87a50842053c0c0892680af0a8c31a8375001100e6104809b002e02ac09680d1071a0b4420488ab1456281c08a80390ada0ff42a28505091616b201cc0d1071a22ac0048209013602ac05482a305a2046c20483c7030622343df8635038605cc4964017854603441c6820901360b442048017037e09ac3db898707ae15b42918009140e14141ff83b3093e28dc3a88223051608b4515805703a22624265401781a20e340c18409078e0ccc104809b05a2048408d81bb037e09ac4c388d50ada281c4468885002e06442518700802f00e41c687210012024c04588ff1162005c0348077013906fe104809b054620e20b3c009045204de14584ea81a304dc06888ab0b0d04de104809b0912156a086c36304c1042e15182d105c103461ad8209013606fc15a80a701a204142a082770da9041615584990f82140c27e84b902ce074426f845d15a9034605382d10f76043408581050a420a0c06881370052009c13882270fb5071e05382d11522071c1b5c1cd13fa27ec2308536856b06fc15a85ae8583029c168811b03220aa425680870e5213b215dc2ed0fe50ad6104848901350a0e0cb8aaa837f082404d858f06b617bc2db8283076a06fc52e42838812082404d840705a22b4415d81250ae20e9400082b505061be215ec7c10a0613f425c81670f522b5215dc35b04830aac3e082090136140c27e84b902ce2b5424c87a8837f0dac41140fb8482192c0ab809b017a191c45585e50c9d026e04d88ab01f5025e04b8436824b0fbc32e40fb813609043258157024a06fc16085a907de03ea0dfc6610cde0aec25a4125824a0e34291811308120eb42b383c703060af448e89cb076e0e5c2e989bd0bf2285c4ce81bf14710af61d88666824b0af432340fb8c9e03ec09242b586c6183a04dc64b0482026c1bd865d077a102415a83f107da194a1dec2b507d6195215ac2b507950dee15a83bb0a59026e32581570cc60904160837b0d460fbc1dd809a86f710241de869d07e20dec34d43bd87d60f2a15ec65b057a193a1d8c7770d2d0a6e1c684090ae60a6a120c2410cad0a6e2d283d284c3188c30d85170c250906120855b06b60d8428088ab0cba193c1f788e30bfa17fc2f9857b04c21954112c36b05e20f041d882250cda0a82130c261077909de14186e684830d6c0ab80bd057e090204dc09b143109061b0864b02ae102432182410d72156c225855284830a6c35c82770552156c4a98087048109de312853d0cce103c2ea85f304ee076c377429b8cc6156c14d855383b61ad22a0c3ef0dcd14f61f783eb0ded0ef61de84f513810dee1f683ca85f70ff4178836b0fc22af417d84ff15b60dea0d3c1a7034a072228ac52106be035a0abc1570c9512ee214885a82af055c32644b587de0f2a24dc47b06a21d2a245c3df07fa200a13ac52101ad055e397855b0ca21d6c2ff85a306b60d8416582a30a02197445582db0c9e096c28a81d902ae192413a844b0a6a1952236c5130dc9066e1f2819a8897021c24e876085870eec161440d8776195a1fac10304310d861b0865a8327064c55543f18556141442085a4879724344ae85d28747021c24e86ff0cd905ee0bd88de85d70b3c175438b84f62b02063c051145a031a1b4c059022104ee003813a86bf01940318010865b0f64099429b855a021c25189f112a609060c981df81ae034c03180b482330a6c156824109360464043850113e21a840ef868a8483090408c829b0946021c0da85df0bda28d406b4241853629a412042ff8a7a10aa14dc6c5065a0a6c2b3892105fd0a6e14d86d6856f148415b433b859e10d419d812e865b0cb437440cf8a1e0d44067435d931229d40e3433b82061484069432d83d61b1217fc1d90d8d0b4e0cc8a00856f07241a682fd06620042158c51311e21e5214dc1e70d89090636d835d0dd1026608c8240812f026404b865e84830d7c32941438a26278c2e488fc80f313dc14f80788283191c07d864e82330a6c32c86fb023215ac319411985361bec12086590ad60b8c12d84c708360ed405b82d3023204841658679082e050c0a082e105fe166c151846d0b8e0d9c32e8657056e144c46085408233194c32c829b0df604642b582e304b6106c1588399058e0ed41e287028563196414d86fb023215ac20d82b1054623ac17f831f0c7a0e2c06b42b18676197208cc82f150e0b1c08c86a50746199208cc647150e0b1c15885550916011c4b3856b05c604641d6826e8233046441782e304de2b5423884e309620cb41e583690cf60764343436987e20da21e5c68903b219f21b4c51306d223b42b142a1854219221d1c6850bca1a521c7c29f0c990e2e514806b01690cee32382c50cae222415b429b8536194215cc44b12f90a6e37d865904820a6c329833b071603c415c8a6f0b1d0ae615c83f512fa17f42f985d9140a26d423f86490e5e16140c887690c990e2e078833b0caa09dc2f885f90192163c56888e30c9d0cee32e814301e10ade1fa85d9140a19ca14dc6530cb21bec25a829b056e101425742b78cb21bec25a829b056e0e2c14d841706760a6c56882b7082e09dc2f885f90746238c340438b87161ab41d186a887170ae420b897d0bfa17cc13b833b83be1a1a14dc9670cba0fd414d82b903be192c0c8833b07ee) (ReplayFast.packedGroup 6 0x1542104c3430cb9081e0ff81570ca20a6425b85e683ff0afc32341f784de0b8a0e3cadb069906fe02581108337191c32785e50c950666251822e83270d6c1608076817b021c25182ad13e100261b080038006005c32680030792064c1ad80090a02049400183bb0796243456982c50ba602f433785f911ae08f20c9c00307920d6c0048501024a000c161868c8013000c00b80090c9904ce26486628013002400181330776198c28982c512220a341aa825e8267000c24840bd87921a62004c00306b60e3400480a70676162a004c00300120e340c9819b033219da004c003002e0d6c1c68087093a1834069877304ae028c09981030b15000e1ad8003017a140409280eb0c9a00240a9c087052103ae07d864c817b1024321835b02ae029c069864d010e01da001c0030776144c13387068007000c1ad85010cb9000e00180bd04120e341ad84090ae20e8c324819b0c96029c19d80ea800708241ad838d0932100405e83a30c9206fc32580a70696035406983d9067600940a985230a26010c0d08002837f0d6c10483a30c92066e0ed86508333124433e41938d12124434140eb84da03ac289882882b312743368159010e0c0a0c1c3fd056d05d61668aa682cf125423b4159874627ba07dc20901f505560408192827f091428d413785020a22097c50f06a2035a096c29d028a099c538820b01d207dc545410589f2150a077c465151902a625b84b30c6d01de00b840b001201dc09f801680ef0d6c10480fb0012005c20486430912029c1b0833b0a4601dc05481ff00d102a629185190151027629b847c8013082407d855b020a12244558583014e1c8406a87870c5e00241da81090305002610480fb020a156c455848906960f6407783430b06002415189c9014e1c8406a862f0592046c07c81610cae144c16b825b11d604b438c809d09b218b40e884f302aa04bc34c81210ce904be1038438825b144c2918409078e23ec09685cb0bfe0d5c2ae412d86aa0e72077c20901f6156c45582c9020a0b5c0cc84890b060d2c1e683d7014e0a8c47589c9023610240e3835d0ada03bc0978523025a144c47d8355137504be0c183ff015612a2077c13700121c841e3850507fe06b411680ed02c228ac0778708825b19f40f586ae824f01c40774105820a191a090c5e914a5041609682a3024e005c0908209081203ec32e85cf0c9223ac45582a10ada193c29a88e30caa17f42f985d90ca601c41128104824f049c096c017024202f2093c20901f620bc1b0411587ce066a085c1e70c25005e1ad80170776195c1b0801702160ed417d410b94ba005e0858125002e191c20785d3021b17e44f48126821709041b0410986de141a082c113043203ba038c19701420cc403f807081df0d7c06a80d7014a1482068c9df09790336523848e813b2abc04e40b98cd6109a055c2f1064102761fe8211043e06b42bc83010711026e2fd8a8c80eb14743d0405780ce1f9c1154017802e03441c6811b0412026c02b83d30f9602ac04e859d00ea029c21a861511ba0c2c1aa894480eb023c03a8652815702741fa82f107fa0b4403484ff06da07fc1c480ef087a1d4c084824d150902a620483c70306272a034c61515b611dc270405780ae082404d80a9014e01a2054c2090136046c0548409115614942ce80570ae20aac38881970c5e01a2054c0d1013b0e34066406986c616ea02bc0690812015c455809c80af01a42048057013b0fc42b840578412026c03480170ace0b4404e80a7083e03441c680570f9e281c1968a3c80af005c068838d0412026c034856705a2027405580a9014e107c08d80b914ce1d4c3b08a3d043213741f280570386132a05cc06901a20e3417880170412026c168800902661a3c26e83251522132a04ec0d1071a148c00083fd0412026c00b841f05a227ac09783d707b2027406a816105e21fdc38c8389076a11fc27980b9081e0fbc0ac86d2817317542f9854d0e4502761c687210012022c51e4077814e04142b8406980d2082404d8409002e15c41558499057901a6104809b00d2029c00b841f0ace0432034c0d1071a060c20483c70412026c1688069025e035446a835706aa012c4a48acd127d01a6104809b002e107c068838d05a2102409780770ae20aac3e0850309fa12e40e981d10a6e057403440778812060c1e388ab0ace281c442826080732a441b581d0802f082404d8017014e16da00bc20901360b4409780770072005c068838d0412026c1e985ab06960f6416882f1147a0cec34780d500f609c416b8161044d01de03b8039002e03441c6820901360b4408d87cb11ba27ac1e9812f07ae0f3404e859d022a09f40cb810901de0be41c4893d0576042c4aa808f017222da08ac1cd03a6288c12389890e9d042e178811b0f96167416889eb079a0f5c0978711032e0424077838905761a3a04ec271140e24dc0c4889280ef00e414d80d080d309c40b34039802e0824085809a802f16ac20485730412026c08d84090aee005c01c824f05a201a41fe82190ea603bc17e813307ae1bcc2b6406981a20e340c18409078e00e400b8523121200041cb893f152216e40ba4039930e005e104809b002e029c01c4017854603441c6820901360b442048017058222ac2b68009026e01a428283ff146e08b40b080d480d3082404d82d101a2)) (q (ReplayFast.packedGroup 6 0xe02050c03d14061cf204dc3c5005a035405280d70a42038407682c907ee01d42b58a8700a6297c2218380805b00b41648a8700ea15ac1fb802501a629bc06b809b0a46009c38780ed01c20f1413780a106fe0c7405e40a1870221b4190402d859200940168a29012202843ed4075804a0b2409640258592029c03a89dd13e6033c0568a87004a22ac09780fb020e041427b86ec820f12ec53b41058752192207dc12f13ba29bc255864902e60ea203ac0a7004a0b241248075054a0e644ff8377147e27ec002813e80eb033c32d88ab014e04bc01282490ad601d2067c0a705920094263809907f2033c124823f01d20014082848501f5033e0678098820b0b2422f8a3f13f627f44ec815705b21cc2074c1cd05a60742067c2c9014e0b6c13e89f3098e2a1c01280cf147e073c0ae851f084a163423a821e819f06e405340ad9156193203ac07508360c7c05c40a7915604140538209115602b408383a302f60a7c06780250a2210ac2fe85ff0b3e17cc2bd89250c9207b40a284f7041e153c29f80e908fe0ed40d4410783ea05ec08389b2814f02b401282c9014e1d6409e4107804a1444164812904fa04f42f885f9020d04f62c18a230bc504a62f885f9015a009428882c905b6029c083c42b041102b6056810702f5033e4558267020900960678003004a04f2067c2c9150e009432e40a7814e033c0b2833b0e2501d603a863f031605a40be41078a962642067c2cd014e261c12385e2804b22ac10380cf0ad6196c01284170caa0e3c32388fd136217c2012c8ab004a096c1038417019e15ac32d8a6f0c9a13dc23c864708de0bfa067c207115608d432480cf025e19342a584f7020e0efc25581451325041e0a281eb08da2652067c207046a192420b854b1156106c06786b702521b2420c83d7020d04a616282b90c661b2a067c8ab040e08d4097841b019e1922083c069078a12ac34f40cf89ee152c0a28993078a12aa012c8ab059a00940ba815b05c627244f9827b052e09f41538253094a239c07c80950c92033c0c38105041204a427b85970b3217cc3008a05124a153c4db874d03da11fc10581070305061e2b581eb0d9e1afc09485970b3217cc3008925136e1b8453786e4819f04f42b586ed017607ac37740bb83aa2682012c2e3059a22ac4e4827b054e0a94128825302ba072c04c8071030e0092056c0bb0c91009606780d501a600940878043015a19220c3c56b07f203544fe89fb1312004c285831b017905be2638008824707cc0b7812282f7000c09e416f800604f4263854b0ada260c07d416d82de221c47a816d11d105be0bd888302de22020bdc18702f508761e7821c8457128412a4229845a07ec1384215842a2692113c3910726247a112c0a3026107de1e88abe83670f4455a41738dc213d437640c1818219fa096c33903ed03d60f184170c9503462898abb0b9a27d2060c4f709ea1bf205dc1eb025902b60a2810480a71c641ec84ae80930e7c0ab83e8807b10843ef4013944a0342002c11d000a029400985210131001613f82c905b6005423f828f023a09fc164803d040629640d980890d82139c143805100a601540028463029203d400a847f0236012405680bb09ca15ac20e84ca8177204c00a84d10cb502b61ee83e314860c6425c83ab0a461d42024c01508fe0f9c1ea8346807b047c08d80ad002a11fc13f80530092288405d80c10aaa089401e801508fe1ce424040c1823610740b987b8800b2b94060800509cd08962b588ea8187004c273828f04fe005423f81b30c75030657285d101860302111c2a50ef1087e26984cf09aa273210bc96502e6226a08cc087093a0722001c003023102660018098841b000c1b3420b80061b8a104c0030d79081e001865883f3000c36241f580061b6a0f6c0030dbd0796001860a83a706040bf873a83730f0c55941938a6e074a0abc5470a9210b20a9c2790bd504f600186ea825b000c374412580061b1a091c0030dad048602a8acc8003048c2618000821b0fe4228410580061b32075c3b5056102f605e86d1042e26b429989d2817b13cc2e28217138a14e44d7407987e6048203bc4d70c61005e28982c511dd00260fa8003800601dc09e86470ab6002432b84890c96005c1ad81db0c92079403c865a801300242ad4079810e127412b80d30c1a027c3af4077820a1944075855b00f219341ad815300ed01e62ad80eb024a191c075855b06b60fbc03c82e5155a13dc32b864f0be217dc2fc85a11342196c09380bd020e04b432440eb8c96082c07541058cba0d84328850106b503ee0f58648802f064c07d4003802e000a05ec0870435000e326855b0006041432e835b081a0a7c1f781570372281421785f1021a191a001c55b06b6055c05e86490006140410441b9881a297432781f911c6097410385fc800704142ad800314ba19440ab835b017a19240f68656824b00242448656820b041409281b90cb904162ad835b020a19540018657041a19442808360841b0d6c0ab80bd0c9207b60f684fb0cb5000e0ab835b017a1924001820983d6196a082c35b07d614c410485d70ca215ec28081050cb5082614c826307c1081e2cf87fb041a1f820ffc191059a160425c8191059a16044ff815d040227540d941578c9607fc0ab820b040e07fc104836084170fbc14f84f70566) (ReplayFast.packedGroup 6 0xb3c0818454828705040e4834909ba0f640a1420786b2188204ec42d09720272011c20d1562008a08fc141023e17d207dc1b501f500960128206813f027c1034095812a081a03ec07d040d05ee0bd8206827f04fc10341b98372081a03ac075040d0446088820682df05bc103420b958e081a104c9d9040d014e02982068403089410341ff956e081a0a2c145040d07e610e8206836706cc10341f78462081a086c10d040d07d633c820683e70b9c10341ed8a76081a0f5c327040d020e04182068043008410341e98bb6081a0f1c34f040d07762c8820683b7161410341d98bba081a023c047040d07562de82068383259c10341a994d6081a098c131040d04d609a8206833b295c103419b9422081a0ccc403040d062e208820683130f1410341878786081a0c1c565040d05d6202820682e315ac103415b8836081a0a5c415040d050e209820682830fe4103413d8276196a090c1c1005a0ba2087c3150242035205dc207021e02ea09dc207013206e400481f30ca1004e10383f908ae004a097c20701320fe40108008824b026c0854123809e2b3202ec1d500b904762c781130a46050a07cc5b1040d03d6218818902e103ae06b80870355034627284cb0b2a27b2060c8c3142e057c19440bb86e20de2059c18305bd01f62b2807d000502860248656812b0f0c04a8656813f0b3c21a833b0c8a027c0818514812b02641e280490aca01f624c81f7158e0c6427240498caa0e34004865d0192194201fc4e302420c9201ec35706a6234a01cc22904e5009617883c5156d00761d38a9104a1005e0ed864880170cc40ef40098012195c00b89b70c02166430180cb0e29002600b8009040e195c04c800b00ea140400e868d03b219fa00ec5130ad6106c1da89dd04b601d4162809905ce23bc27b864d05ba066a00bc0990012081c1738646801712742b580870ee61062004c65b00120d9430140098016081c00485dd0cb612cc01c8a830bfe172c0ee80170c96009400e803d0d621a641cd86aa807b06741508140802f081c0238569030e04bc279841b0d12096c1da80168073081c00485dd0c8d002e10380090bba191c32b8207013200f400580470ad208dc0c3812f09e6106c338825b01d5002e1038099007a196c25982c5001217741fc803f00720a9402f808701a6077c04a813b027a002c54e8a2700fa25dc45581e30d0100fe1038099007a00242ee801d0c92021c06981df00de28f201ec60306ca196a01cc67f033219ea004c6570cb6026401f8039001200f407a8087018e034a01ec0f9014203e404b80bb06ca1812004c0390132196c01f80090ad202cc1638049018e130407c80c107b2104401e818b147a07b201ec0d501a600f4563831d043d00f601e83450351030601c80990cb600fc004856901660b1c02480c7098212cc1fc80f9082a12bc0f680d501a606fc18f811d01ca087c1a083e909aa2172024c3f9023603d42028a57095e1d543b2834d0846163401e80488167044c39082cb01ea101439240398cb600fc07c803901ea028201cc0c1001200fc07c8113099a0094066818b004a02642b4865b0072072417881e9019602ca01cc2c9007200942c682ed007a129c51288a1009a0742060c05f0182044c066824b14b60ddc0a5815b018605d2060c03f00be196c07c80a1880a12bc0f6403f8cb6028404c812302260094063812503ba00fc0fc4009840e026432d800902260b1c068802508360b7454382e1098212cc1e284ab054a276c0f580c081a3196c07c81f48167034405986ba83eb106c1e281ed86ca07a60688608801303d42c8800882f30b240c882a514b620b40028a0f13e206c40bc897681ef03dc0e441e58552125c0ff41d5817e072e0e581d5072a0e5c47b41d58472231a0e5c8f911f60e4c4654197868a1374195408b832e064404541c589de147a0d4cacf0e3506664be85fd0be60a8447e4143838a050c4d183971355050e1c982148283195432b81410285062e2668a210af905ee2bc8ac700f628420a9c153143d042e085861682d326640b4897282e705ec0b94107820e1e9a001c97f0005037e06f820681eb03d409141878e4e000a0c1c025047505f61668200801300240f2417b844e246c1cb89c4800300041d0417583220a94164829482e724644dc8395137d05be08e83f907d21014523416589be087c31041458ab2008209fc46900b6100c185411180961e1c4d38110805b00b404c407d80fa1b0a016c02d00060b5418d8198827b003c00680b4825f000c2b482e2805b00b406b412992660d54468410787f6081a03ac56b00e9041656687a9061503ee32480fb1172068445e40fb833e068c4bc40f78a5206d2076c2690d25037e155856501ed033e02c8acc815b0d544a040a7893a1392050c16f03c9026e0f4864881230a2c3f1405f804a27cc1378291005b021c04c401d805a27cc0c882a505922a1c01283f7078a12bc10e83db07ba0a5400e838301be017a00ec2f705f2084c00e8384805b0f1401681970136035406b80a514de2b2c17c82f10121026e5378025082e0b24016827d05b6065c089826f04320d7a016c099004a29bc20b802d02260864093402d824e29bc0128417022600b4164898104f61902016c3f700ea15ac1648a87004a00b4038809b004e1acc00880ed01c2014c22180a1078a))) (q (q (ReplayFast.packedGroup 6 0x6fc006803300560c6c0268023152e03742bc80f1002900ce09e801b001a0254190401f898e0ccc08281711492056c0538167063603441be80430196007a00dc31d0035002e005819a8047025c0e5401b88e211cc03640158e6a0d5422c4013802a0c6c0198015003604f403880230056003400980ab06be01a4138818301760282019c015003604f40ac8579002611ec18d82f105e601a425c818309be142456d8467017900be022818102e5006e011801500560034009804d00ce006c18d82f303a2012c25c81b903a2163c017820d0a4d00be02e817280470054015800d00260b24014804d00ce006c18d82f300460ddc025814f01d20ebc021818102e607bc30e402980ea04f2011c17100d10066078858a802b0034009820f0641004e18e8015002600640e8880908ba0b340c940198d82066c1ec81b4802b10ec34781b4802712e4009400d80520bcc1868311003200340118015006600bc04180d7027e074a019c029003200340118311002a11a401b4029803200340118015005207fc18a8036805306e4548402388b60c3c56781c8801b0064006830f0626050a006c01900460bcc008830508d20032008c141085a0cbc0e3400d80460c4400a811705e20bcc00c80110ee60e1c00640118076008c188801502d609cc019811705e20bcc00c830d03c6142417a8adb08ca0c24008800f06e608cc0ba8369040a00d40c2401182d600cc08b8011007e08cc0ba80d7005100fe13880e501c20e2c01c4023807600640e4849d0152066c18a81b2803300541998047027a131c00c804f06220c5407f86c1016e020c0dc8043027e007e011818102d1006600c813d00e6011c00f801502fe28c413980df007e0ed40c481870b1e026c32481e700c318e436c84f50a2601e201fc019027a01cc023801f06560bcc1a284df097218aa00cc13d008e050403f8085007e0cac17882f3067e0064037403f827a01cc023801502fe09c413981fb03120c340c3818d1522045c042807f0282035408781eb00aa2a34077803f016a137c2d9818b0682018201dc10502e21184034803a80e706e4004406d828201b2023c30f08b60504023806d885a277c2468474808f0c4c187843b00d9007e00f804708b6124c189806c808f021c023804f01fd01b63478082808f007c00a8141065606240c38a91008e277c01b81c100da118421684c5089e125c255406d82d6021c0448105005207b41384047893a00de0db865a803f0204044814106220c34179830f067e0064548801f006701cc149401f8622005418781410112020418682f3067e0064548811705e2007c02a8309085a00340ca86f500660ddc11184c0806705d454880870051007e1888015068a0c3c0a0808901020c34179833f00322a440438011159a007c1eb816f017e05b2014c0f10b81007e186808280330664407830702ae099200ac1410032005417a857900520cfc040801f03320c1c132401f802a15e401481a5010e0d1410980f7006e177c42b82f505e60c34188801f003200cc0b28a8d01b6011c13881a90a5612e404b4047814e0ddc260403388c2137c10f865a805300542bc82f3005e0c141848028805f050421684930ae900a600a821301ee0bd41868311003e2b3457081e90af200dc226885704220bd41788019067a1a9c24e8029001e05541b9811f02ea035c058848501e2132a014c5df002200a416381a88053050401480e5022605d41f4402983f2039a00ac21301ee03f42108305061200cc017847f00f600540cd83df0662011c195802900ce0df41af88e503ee07f407386a70486044a023c421060a0c24017807b006611a4232846103be0c54036814d0152011c08287ea8153035c378810a80db01ec0cd833107be11fc00a80dd00da09cc13881470d4e090c55c801080db26142428657015e036c0ea8483040e02a42898486805f00cc0e4820b0c2200bc2bf833102a2053c0088211066a039c121806d04e103f60ef821301ee00640a0842d088e0724347820b01fa0f9c0a58315030e0c2c5468149152208540d383770e2d08562238215039105260a0821301ee077c216844703921a3c0a58187151a0c2c18a82ef0292085606a8a208293111c0e481df010e052413980a703aa036c25f821f040d077e0a081de8427050422d830f088210b40efc32f13be01ec0cd40f783be084c086808701ee19a418881fe821b06cc0bd40f78426077c04380f7092611a43a581b30219084e109804f0fcd084e0ef832b003e1d2a0efc315030e2a443a5410d82f6013c188810d0fcd059621686f5029d029e0b880a6817f02fc0b241d3813618840dbc43309aa085a0c6c1d30a5e063436e417f946205fc44b818d12d905fe0bf8181114d00360a08157061610b4006832f0f2d06d618f8082831f05d40c741b18332063e04c80950105016609f830b00b2096204ecadb013904860da83030ba104160b884e280df035c06a818f00aa0412036c2cb0225017e107815a800b01b4152805f059200140c8882d00de29e4467406f83220b2440b8a790e0101b6152806d00be064450781b105221742036c2a50162077c34880d700de01b40db821302420c7c0b04121824211d2109c31d0219083e04a813c841b0b34074420584e61284138416182e2056a081c2af0409028e08880a3037d009e5308161004e) (ReplayFast.packedGroup 5 0x136c00487d1141e0c8c09085290c9203ec1a9801f117e068445d401f8346067c4c6401d800600241668a91003e033406781d70039007e5488009059a08ac53184650389006e001827101da0472004c0090e6607cc04c4017863e0d4405c400d8006180a004c00d030e002400180f10006078409980970fde12dc0f88606801b00340418098801b0264001815b02e2005c26e868f063a00342da8616802f0264001815b02e2005c24e862a802f008426f401580061aec31480c90c4d000e001813d0132083c0dc807d02b606cc26c87190141000e00a80d501ae01ac00f8003016a015400b820f0651005e097801501aa035c035801f000602d402a81010132083c0dc808701f203ac32b80170e09000e1078027000606cc012847d00460b340e7815d020e06ec04c81b90035009e0168023059a005406a828b0386024412883a70132009c1944003804a06cc01182cd0052005406a80a5039e057409e809909be11cc001809d04ea0564081402582b600b401182cd002a03540128091039e00ac22e81ae805b083c01481bb027a026400181b9003609ca011c0230052005406a872d04e20264013c0eb01e9008e00a80d7027a137c2718099041e065a00ac13d002a0c7c0d9831d00be13740114015802a009c031802d06150056013805f027a060c04c8015014100b6214800b013100ae06b8329065600c4548844502890096012802783720262012c0d501ae014456583450131008e10580988043114c005401f8132083c0fb401b8132195c325812702120122009c8c9066a06aa008c3e309e1003605b80b1027221fa005c13d0016083c006832908e20c8c21f8011067e02742168adb05ea03e403981410042056c28f84db030611f40b2844905160a1413e80130072006c049820480370ca40798af4802703d40b180c080170504005801b108a004c3c58021022204c200dc00b02ea004c0068141033a006c0c38065063e0c6c00f800f05d6057c01180e3004a09c455281d50596148c26086c108d607240cd8493022900960a0819d030e019400f80e302ea009c18d831f08f600943608087026a208424d40258236034c0e4812b0359008e0ee81d9026215bc13886c1005a155c23d401f8146080200dc00b002607cc0a0819d013e0c7c18d815f04e2046423d81df06fa16542108a64802b0624055400b83720054031813d0036004c0068141003e1b0406380b50016009454e831b093a16540b08657002e0cdc2e1802e803f06e409e80150036004c00680d3003e021c04a8321015604341a284df14920cdc32b80178c96005c1dc869c802b004c0dc813d00361e2c00f8657108a)) (q (ReplayFast.packedGroup 4 0x60d880070002063c00d800b003a0254194400b8006063c00c4007800600040c780f1108a1f440d881bf00160074003850d0251002e001818f03620062003c00300120b3402085930f3a2a2427480568003000c0c780f10012001c0dc80010fa2002c00781d08017000c0c780f1000e06e4000801f0b1e09cc1388183096213640918053002a002c2a3802106aa1fba010c00301e200243de859d024900060018001031e001c0048271059a09cc078801b0e56064424e81bd0e010006001801f031e001c0dc858f04e609c412d80f10306002438f871d0b3a000432481e7076a0624030401f8006001c0048271059a09cc0c780f10136064424e870101861acc50a400f95220082000c003000e063c0dc858f001610a4139827103f6002416680f1003606cc041874102f6003c02c80010b7e0ca2007c003031e006c13880f1049227b2003c72b000609cc13880090406007c2ce8007001e04da00fc00904e20794139401b8036007c0d885b8803f00240ed800300360c5c1878313001203c40ad81b309b6137410581d110fe186402d817701b2287c047401b812a000c0c780f108e600240ad84db003e00843e88a0f148e0c8c0a2808b050e0b3400d4021807a02b446c401f8006063c0ad84dd09b6002400f81530249007e001815b09ba) (q (ReplayFast.packedGroup 2 0x2040e6822300ee01a4104817d0442084400985230021001e04d800c8007000c00580070c05002e001800900020b240b8808f011a064416f81f5016605e43eb8a510399001e000817110fa000c003800102e21f440624007800200240b882c903b207d41718a3302b604b43788247002d0006000809502b5) (ReplayFast.packedGroup 1 0x276196c004800102e20b24001814103e6001c15280a70436064416f887b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17203 : (runProg 6 (evenMask 217) (s17203,get4 s17203 0) p17203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h20 h24 h40 h60 h63 h64 h76 h78 h80 h84 h88 h100 h103 h104 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4049 u12 12) u14 14) u76 76) u78 78)
  have u81 := (R (R (R (R Z4050 u12 12) u14 14) u76 76) u78 78)
  have u33 := (R (R (R (R Z4051 u12 12) u14 14) u76 76) u78 78)
  have u97 := (R (R (R (R Z4052 u12 12) u14 14) u76 76) u78 78)
  have u39 := (R (R (R (R (R Z4913 u12 12) u14 14) u76 76) u78 78) u103 103)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s17203 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6444,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u93 Z1292 93),(R u109 Z2363 109),Z3885⟩,⟨⟨Z283,Z6734,Z283,Z283⟩,(R u93 Z1488 93),Z2748,(R (R Z4967 u12 12) u76 76)⟩,⟨⟨(R Z536 u12 12),(R Z7200 u80 80),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1765,Z2989,Z5477⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z7538 u64 64),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,Z2183,Z3352,Z6128⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6530 u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1348,(R u113 Z2506 113),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨Z329,Z6811,Z329,Z329⟩,(R u29 Z1509 29),Z2779,(R (R Z5007 u12 12) u76 76)⟩,⟨⟨Z724,Z7390,Z724,Z724⟩,(R (R u100 Z1865 100) u104 104),(R (R Z3047 u124 124) u127 127),Z5974⟩,⟨⟨(R u24 Z1108 24),Z7625,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2223,Z3566,Z6218⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6586,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1391,(R u113 Z2552 113),Z4872⟩,⟨⟨(R u24 Z365 24),Z7029,(R u24 Z365 24),(R u24 Z365 24)⟩,(R u29 Z1567 29),(R (R Z2837 u103 103) u127 127),(R (R Z5093 u14 14) u78 78)⟩,⟨⟨(R Z802 u12 12),(R Z7457 u80 80),(R Z802 u12 12),(R Z802 u12 12)⟩,Z1960,(R (R u60 Z3077 60) u64 64),Z6014⟩,⟨⟨(R u24 Z1158 24),Z7789,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u100 Z2270 100),Z3689,(R Z6326 u80 80)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z6668,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u60 (R u20 Z1422 20) 60),(R u113 Z2613 113),(R (R Z4925 u12 12) u76 76)⟩,⟨⟨(R u65 Z441 65),Z7084,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1656 u80 80) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z5174 u14 14) u78 78)⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z7492,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R u40 (R u39 Z2038 39) 40),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6074⟩,⟨(R u24 (R u20 Z1207 20) 24),(R u109 Z2323 109),Z3813,(R Z6398 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6498,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1307,Z2435,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z292,(R Z6779 u80 80),Z292,Z292⟩,(R u93 Z1492 93),Z2757,(R (R Z4973 u12 12) u76 76)⟩,⟨⟨Z555,(R Z7300 u80 80),Z555,Z555⟩,(R u100 Z1801 100),(R Z2993 u124 124),Z5568⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z7553,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,Z2187,Z3382,Z6148⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6546,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1356,(R u113 Z2512 113),Z4782⟩,⟨⟨Z340,(R Z6873 u64 64),Z340,Z340⟩,(R u93 Z1531 93),Z2783,(R (R Z5036 u12 12) u76 76)⟩,⟨⟨(R Z750 u47 47),(R Z7405 u80 80),(R Z750 u47 47),(R Z750 u47 47)⟩,(R (R u100 Z1869 100) u104 104),(R u60 Z3054 60),Z5986⟩,⟨⟨Z1131,Z7715,Z1131,Z1131⟩,Z2236,Z3615,Z6258⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6596,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1395,(R u113 Z2556 113),(R (R (R (R Z4906 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z7061,(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,(R u93 Z1581 93),Z2841,(R (R Z5118 u14 14) u78 78)⟩,⟨⟨Z927,(R Z7470 u80 80),Z927,Z927⟩,(R Z1972 u104 104),(R u109 (R u93 Z3151 93) 109),Z6024⟩,⟨⟨Z1192,Z7830,Z1192,Z1192⟩,(R u45 Z2298 45),Z3716,(R Z6344 u80 80)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6682,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u60 (R u20 Z1431 20) 60),(R u113 Z2617 113),(R (R Z4931 u12 12) u76 76)⟩,⟨⟨Z459,Z7089,Z459,Z459⟩,(R (R Z1733 u33 33) u36 36),(R u113 Z2921 113),(R (R Z5183 u14 14) u78 78)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z7500 u64 64),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,(R u45 Z2084 45),Z3306,Z6082⟩,⟨(R u24 (R u20 Z1213 20) 24),(R u109 Z2328 109),Z3860,Z6412⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6512,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1335,Z2467,(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R Z298 u78 78),(R Z6791 u80 80),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u93 Z1497 93),Z2768,(R (R Z4980 u12 12) u76 76)⟩,⟨⟨(R Z560 u76 76),Z7318,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u100 Z1848 100),Z2999,Z5839⟩,⟨⟨(R u93 Z1070 93),Z7562,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2197,Z3422,Z6160⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6556,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1360,(R u49 Z2523 49),Z4809⟩,⟨⟨(R Z350 u103 103),(R Z6939 u80 80),(R Z350 u103 103),(R Z350 u103 103)⟩,Z1553,Z2787,(R (R Z5045 u12 12) u76 76)⟩,⟨⟨(R Z772 u80 80),(R Z7421 u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u109 Z1906 109),(R u60 Z3061 60),Z5994⟩,⟨⟨(R Z1142 u88 88),Z7725,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2240,Z3633,Z6278⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6640,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1408,Z2575,(R (R (R (R Z4910 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z7071 u80 80),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u93 Z1593 93),(R u40 Z2852 40),(R (R Z5132 u14 14) u78 78)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z7478 u64 64) u80 80),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R Z1976 u104 104),(R (R Z3181 u61 61) u64 64),(R Z6042 u80 80)⟩,⟨⟨(R Z1197 u88 88),Z7838,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2315 109),Z3756,Z6362⟩⟩,⟨⟨⟨Z244,Z6696,Z244,Z244⟩,(R (R (R Z1464 u76 76) u84 84) u124 124),(R u100 Z2660 100),(R (R Z4952 u12 12) u76 76)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z7093,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u100 Z1749 100),Z2942,Z5224⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z7522,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,(R u109 Z2122 109),(R (R Z3313 u124 124) u127 127),(R Z6100 u64 64)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R u45 Z2334 45),Z3873,Z6424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6520,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1344,(R (R Z2485 u80 80) u104 104),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u39 Z310 39),Z6799,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u29 Z1501 29),Z2774,(R (R Z5000 u12 12) u76 76)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z7364,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u100 Z1858 100),(R u63 Z3018 63),Z5962⟩,⟨⟨(R u93 Z1083 93),Z7591,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2210 u47 47),Z3465,Z6184⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6578,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1385,(R u49 Z2532 49),Z4852⟩,⟨⟨(R u24 Z356 24),Z6950,(R u24 Z356 24),(R u24 Z356 24)⟩,(R u63 (R u29 Z1557 29) 63),Z2817,(R (R Z5062 u14 14) u78 78)⟩,⟨⟨Z785,(R Z7448 u80 80),Z785,Z785⟩,(R u40 Z1940 40),(R u60 Z3068 60),Z6006⟩,⟨⟨(R Z1147 u88 88),Z7776,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u60 Z2245 60),Z3641,(R Z6298 u80 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6656,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1412,(R u113 Z2603 113),(R (R (R (R Z4916 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨Z406,(R Z7078 u80 80),Z406,Z406⟩,Z1645,Z2868,(R (R Z5146 u14 14) u78 78)⟩,⟨⟨(R Z962 u17 17),(R (R Z7485 u64 64) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,(R u39 Z1996 39),Z3208,Z6058⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),(R Z7848 u64 64),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,(R u109 Z2319 109),Z3762,Z6380⟩⟩,⟨⟨⟨Z270,Z6713,Z270,Z270⟩,(R u93 Z1484 93),(R u113 Z2708 113),(R (R Z4957 u12 12) u76 76)⟩,⟨⟨Z512,Z7143,Z512,Z512⟩,(R u100 Z1753 100),(R u60 Z2962 60),Z5420⟩,⟨⟨(R u20 Z998 20),Z7534,(R u20 Z998 20),(R u20 Z998 20)⟩,Z2151,Z3323,Z6116⟩,⟨(R u29 Z1255 29),(R u109 Z2357 109),Z3880,Z6432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6446 u64 64),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u93 Z1293 93),(R u109 Z2409 109),(R (R (R (R Z4733 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨Z285,Z6735,Z285,Z285⟩,(R u93 Z1489 93),Z2749,(R (R Z4968 u12 12) u76 76)⟩,⟨⟨Z550,Z7206,Z550,Z550⟩,(R (R Z1789 u33 33) u36 36),Z2990,Z5526⟩,⟨⟨(R u20 Z1003 20),Z7546,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z2184,Z3359,Z6130⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6534,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1349,(R u113 Z2507 113),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z331,Z6812,Z331,Z331⟩,(R u93 Z1527 93),Z2780,(R (R Z5010 u12 12) u76 76)⟩,⟨⟨Z729,(R Z7398 u80 80),Z729,Z729⟩,(R (R u100 Z1866 100) u104 104),(R (R Z3048 u124 124) u127 127),Z5976⟩,⟨⟨(R u24 Z1111 24),Z7698,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2224,Z3575,Z6220⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6588,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1392,(R u113 Z2553 113),Z4874⟩,⟨⟨(R u24 Z367 24),Z7039,(R u24 Z367 24),(R u24 Z367 24)⟩,(R u63 (R u29 Z1568 29) 63),(R (R Z2838 u103 103) u127 127),(R (R Z5096 u14 14) u78 78)⟩,⟨⟨Z883,(R Z7459 u80 80),Z883,Z883⟩,Z1967,(R (R u60 Z3078 60) u64 64),Z6016⟩,⟨⟨Z1186,Z7820,Z1186,Z1186⟩,(R u100 Z2273 100),Z3690,(R Z6328 u80 80)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z6672 u64 64),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u20 Z1424 20),(R u113 Z2614 113),(R (R Z4926 u12 12) u76 76)⟩,⟨⟨(R u65 Z446 65),Z7085,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1657 u80 80) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z5178 u14 14) u78 78)⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z7494,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u40 (R u39 Z2039 39) 40),(R u63 (R (R Z3237 u47 47) u61 61) 63),Z6076⟩,⟨(R u24 (R u20 Z1208 20) 24),(R u109 Z2324 109),Z3816,Z6406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6500,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1329,(R u40 Z2450 40),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z294 u78 78),(R Z6780 u80 80),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u93 Z1493 93),Z2762,(R (R Z4974 u12 12) u76 76)⟩,⟨⟨Z556,(R Z7305 u80 80),Z556,Z556⟩,(R (R Z1817 u97 97) u103 103),(R Z2994 u124 124),Z5797⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R Z7556 u64 64),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,Z2188,Z3384,Z6150⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6548,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1357,(R u113 Z2515 113),Z4799⟩,⟨⟨Z343,Z6876,Z343,Z343⟩,(R u93 Z1533 93),Z2784,(R (R Z5040 u12 12) u76 76)⟩,⟨⟨Z767,(R Z7409 u80 80),Z767,Z767⟩,(R (R u100 Z1870 100) u104 104),(R u60 Z3055 60),Z5988⟩,⟨⟨Z1138,Z7716,Z1138,Z1138⟩,Z2237,Z3618,Z6260⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6600 u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1400,(R u113 Z2557 113),(R (R (R (R Z4907 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u40 (R u24 Z373 24) 40),Z7066,(R u40 (R u24 Z373 24) 40),(R u40 (R u24 Z373 24) 40)⟩,(R u93 Z1582 93),(R u40 Z2843 40),(R (R Z5121 u14 14) u78 78)⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z7472 u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R Z1973 u104 104),Z3158,(R Z6026 u64 64)⟩,⟨⟨Z1193,(R Z7832 u64 64),Z1193,Z1193⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3719,(R (R Z6348 u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6684,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1440,Z2626,(R (R Z4932 u12 12) u76 76)⟩,⟨⟨(R Z483 u12 12),Z7090,(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R Z1734 u33 33) u36 36),(R u113 Z2928 113),(R (R Z5185 u14 14) u78 78)⟩,⟨⟨(R u20 Z991 20),Z7513,(R u20 Z991 20),(R u20 Z991 20)⟩,(R u109 Z2110 109),Z3310,Z6086⟩,⟨(R u24 (R u20 Z1214 20) 24),(R u45 Z2330 45),Z3861,Z6414⟩⟩⟩,⟨⟨⟨⟨Z35,Z6514,Z35,Z35⟩,Z1336,(R Z2482 u104 104),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R Z299 u78 78),(R (R Z6792 u64 64) u80 80),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u93 Z1498 93),Z2770,(R (R Z4991 u12 12) u76 76)⟩,⟨⟨(R Z561 u76 76),Z7344,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u100 Z1852 100),(R u63 (R u60 Z3005 60) 63),Z5954⟩,⟨⟨(R u93 Z1076 93),(R Z7565 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2198,Z3427,Z6164⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6560,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1380,(R u49 Z2525 49),Z4811⟩,⟨⟨(R Z351 u103 103),(R Z6941 u80 80),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u29 Z1554 29),(R u63 (R u39 Z2795 39) 63),(R (R Z5047 u12 12) u76 76)⟩,⟨⟨(R Z773 u80 80),(R Z7435 u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1924,(R u60 Z3062 60),Z5996⟩,⟨⟨(R Z1143 u88 88),Z7730,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2241,Z3635,Z6280⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6644,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1409,(R u49 Z2589 49),(R (R (R (R Z4912 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z7073 u80 80),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,Z1606,(R u40 (R u24 Z2856 24) 40),(R (R Z5136 u14 14) u78 78)⟩,⟨⟨(R Z934 u81 81),(R Z7481 u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u40 (R u39 Z1983 39) 40),(R (R Z3182 u61 61) u64 64),Z6046⟩,⟨⟨(R Z1198 u88 88),Z7840,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2316 109),Z3758,Z6366⟩⟩,⟨⟨⟨Z247,(R Z6700 u64 64),Z247,Z247⟩,(R (R (R Z1465 u76 76) u84 84) u124 124),(R u100 Z2666 100),(R (R Z4953 u12 12) u76 76)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z7094 u64 64),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R u100 Z1750 100),Z2946,Z5231⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z7525,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,(R Z2133 u97 97),(R (R Z3315 u124 124) u127 127),Z6106⟩,⟨(R u24 (R u20 Z1219 20) 24),(R u45 Z2335 45),Z3874,Z6426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6524,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1345,(R (R Z2486 u80 80) u104 104),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨(R u39 Z320 39),Z6800,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u29 Z1504 29),Z2775,(R (R Z5003 u12 12) u76 76)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z7377,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u100 Z1859 100),Z3041,Z5966⟩,⟨⟨(R Z1091 u81 81),Z7612,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z2212 u47 47),Z3472,Z6198⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6580,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1388,(R u113 Z2549 113),Z4854⟩,⟨⟨(R u24 Z361 24),Z6955,(R u24 Z361 24),(R u24 Z361 24)⟩,(R u29 Z1564 29),Z2820,(R (R Z5066 u14 14) u78 78)⟩,⟨⟨Z786,(R Z7451 u80 80),Z786,Z786⟩,Z1943,(R u60 Z3072 60),Z6008⟩,⟨⟨Z1148,Z7780,Z1148,Z1148⟩,(R u60 Z2248 60),Z3642,(R Z6306 u80 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6658,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1413,(R u113 Z2604 113),(R (R (R (R Z4917 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u1 Z408 1),(R Z7080 u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1653 u80 80) u88 88),Z2871,(R (R Z5160 u14 14) u78 78)⟩,⟨⟨Z979,(R Z7486 u80 80),Z979,Z979⟩,(R u40 (R u39 Z2032 39) 40),Z3209,Z6062⟩,⟨⟨(R u24 Z1203 24),(R Z7850 u64 64),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u109 Z2320 109),Z3763,Z6382⟩⟩,⟨⟨⟨(R Z273 u14 14),(R Z6716 u80 80),(R Z273 u14 14),(R Z273 u14 14)⟩,(R u93 Z1485 93),(R u113 Z2714 113),(R (R Z4959 u12 12) u76 76)⟩,⟨⟨Z531,Z7156,Z531,Z531⟩,Z1755,Z2978,Z5422⟩,⟨⟨(R u20 Z999 20),Z7535,(R u20 Z999 20),(R u20 Z999 20)⟩,Z2152,Z3333,Z6118⟩,⟨(R u93 Z1281 93),(R u109 Z2358 109),Z3881,Z6434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6448 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1299 93),(R u109 Z2412 109),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z286,Z6741,Z286,Z286⟩,(R u93 Z1490 93),Z2750,(R (R Z4970 u12 12) u76 76)⟩,⟨⟨Z551,Z7285,Z551,Z551⟩,(R u100 Z1799 100),Z2991,Z5552⟩,⟨⟨(R u20 Z1004 20),Z7548,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z2185,Z3373,Z6136⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6536,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1353,(R u113 Z2508 113),Z4770⟩,⟨⟨Z332,(R Z6817 u64 64),Z332,Z332⟩,(R u93 Z1528 93),Z2781,(R (R Z5023 u12 12) u76 76)⟩,⟨⟨(R Z747 u47 47),(R Z7402 u80 80),(R Z747 u47 47),(R Z747 u47 47)⟩,(R (R u100 Z1867 100) u104 104),(R (R Z3050 u124 124) u127 127),Z5978⟩,⟨⟨Z1127,Z7703,Z1127,Z1127⟩,Z2225,Z3613,Z6238⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6590,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1393,(R u113 Z2554 113),Z4899⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z7054,(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,(R u63 (R u29 Z1569 29) 63),(R (R Z2839 u103 103) u127 127),(R (R Z5097 u14 14) u78 78)⟩,⟨⟨(R u20 Z894 20),(R (R Z7460 u64 64) u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,Z1969,(R u109 (R u93 Z3141 93) 109),Z6020⟩,⟨⟨Z1187,Z7821,Z1187,Z1187⟩,(R u100 Z2279 100),Z3691,(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z6676,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u60 Z1426 60),(R u113 Z2615 113),(R (R Z4928 u12 12) u76 76)⟩,⟨⟨(R u65 Z447 65),Z7086,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1658 u80 80) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z5179 u14 14) u78 78)⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z7495,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u40 (R u39 Z2040 39) 40),Z3304,Z6078⟩,⟨(R u24 Z1210 24),(R u109 Z2325 109),Z3823,Z6408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6508,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1330,(R u40 Z2453 40),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R Z295 u78 78),(R Z6786 u80 80),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u93 Z1494 93),Z2763,(R (R Z4977 u12 12) u76 76)⟩,⟨⟨Z557,Z7311,Z557,Z557⟩,(R u100 Z1846 100),(R Z2995 u124 124),Z5798⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z7557,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,Z2189,Z3385,Z6154⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6550,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1358,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4802⟩,⟨⟨(R Z348 u103 103),(R Z6900 u64 64),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1535 93),Z2785,(R (R Z5042 u12 12) u76 76)⟩,⟨⟨Z768,(R Z7416 u80 80),Z768,Z768⟩,(R u45 (R u39 Z1873 39) 45),(R u60 Z3056 60),Z5990⟩,⟨⟨Z1139,Z7720,Z1139,Z1139⟩,Z2238,Z3619,Z6270⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6632,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1406,(R u113 Z2558 113),(R (R (R (R Z4908 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨Z380,(R Z7068 u80 80),Z380,Z380⟩,(R u93 Z1590 93),(R u24 Z2844 24),(R (R Z5122 u14 14) u78 78)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z7473 u64 64) u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R Z1974 u104 104),(R (R Z3179 u61 61) u64 64),Z6030⟩,⟨⟨(R Z1195 u88 88),Z7833,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2313 109),Z3722,Z6350⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6690,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1462 u76 76) u124 124),Z2628,(R (R Z4933 u12 12) u76 76)⟩,⟨⟨Z495,Z7091,Z495,Z495⟩,(R (R Z1735 u33 33) u36 36),(R u113 Z2933 113),(R (R Z5188 u14 14) u78 78)⟩,⟨⟨(R u20 Z992 20),Z7516,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u109 Z2115 109),(R (R Z3311 u124 124) u127 127),Z6092⟩,⟨(R u24 Z1216 24),(R u45 Z2331 45),Z3866,Z6416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6516,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1337,(R (R Z2483 u80 80) u104 104),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z300,Z6793,Z300,Z300⟩,(R u93 Z1499 93),Z2772,(R (R Z4993 u12 12) u76 76)⟩,⟨⟨(R Z562 u76 76),Z7346,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u100 Z1853 100),(R u63 (R u60 Z3006 60) 63),Z5958⟩,⟨⟨(R u93 Z1077 93),(R Z7566 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2199,Z3460,Z6178⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6564,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1382,(R u49 Z2528 49),Z4815⟩,⟨⟨(R Z352 u103 103),(R Z6944 u80 80),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u29 Z1555 29),(R u63 Z2796 63),(R (R Z5058 u14 14) u78 78)⟩,⟨⟨(R Z774 u80 80),(R Z7442 u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u40 Z1936 40),(R u60 Z3066 60),Z6002⟩,⟨⟨(R Z1144 u88 88),(R Z7732 u64 64),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2242,Z3637,Z6284⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6648,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1410,(R u49 Z2591 49),(R (R (R (R Z4914 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z7075 u80 80),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R u24 Z1623 24),(R u40 (R u24 Z2859 24) 40),(R (R Z5142 u14 14) u78 78)⟩,⟨⟨Z936,(R (R Z7482 u64 64) u80 80),Z936,Z936⟩,(R u40 (R u39 Z1984 39) 40),Z3195,Z6050⟩,⟨⟨(R Z1199 u88 88),Z7844,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2317 109),Z3759,Z6368⟩⟩,⟨⟨⟨Z263,Z6704,Z263,Z263⟩,(R u29 Z1469 29),(R (R Z2676 u84 84) u124 124),(R (R Z4954 u12 12) u76 76)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z7101,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R u100 Z1751 100),(R u60 Z2958 60),Z5280⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z7532,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,Z2136,Z3318,(R Z6110 u80 80)⟩,⟨(R u24 (R u20 Z1220 20) 24),(R u45 Z2337 45),Z3875,Z6428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6525,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1346,(R (R Z2487 u80 80) u104 104),(R (R Z4762 u14 14) u78 78)⟩,⟨⟨Z321,(R Z6805 u64 64),Z321,Z321⟩,(R u29 Z1505 29),Z2776,(R (R Z5005 u12 12) u76 76)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z7382 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u100 Z1860 100),Z3045,(R Z5970 u80 80)⟩,⟨⟨Z1095,(R Z7617 u64 64),Z1095,Z1095⟩,(R Z2214 u47 47),Z3498,Z6210⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6582,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1389,(R u113 Z2550 113),Z4869⟩,⟨⟨(R u40 Z362 40),Z7004,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u29 Z1565 29),(R (R Z2834 u103 103) u127 127),(R (R Z5068 u14 14) u78 78)⟩,⟨⟨Z787,(R (R Z7452 u64 64) u80 80),Z787,Z787⟩,Z1956,(R (R u60 Z3074 60) u64 64),Z6010⟩,⟨⟨(R u24 Z1154 24),(R Z7781 u64 64),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u60 Z2254 60),Z3645,(R Z6314 u80 80)⟩⟩,⟨⟨⟨Z139,Z6660,Z139,Z139⟩,(R u60 Z1417 60),(R u113 Z2605 113),(R (R (R (R Z4919 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u65 Z434 65),(R (R Z7081 u64 64) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1654 u88 88),Z2877,(R (R Z5172 u14 14) u78 78)⟩,⟨⟨Z980,(R (R Z7488 u64 64) u80 80),Z980,Z980⟩,(R u40 (R u39 Z2033 39) 40),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6064⟩,⟨(R u24 Z1205 24),(R u109 Z2321 109),Z3764,Z6386⟩⟩,⟨⟨⟨Z276,(R Z6730 u64 64),Z276,Z276⟩,(R u93 Z1486 93),Z2731,(R (R Z4960 u12 12) u76 76)⟩,⟨⟨(R Z533 u12 12),Z7165,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1756,Z2979,Z5436⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z7536,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,Z2156,Z3339,Z6120⟩,⟨(R u93 Z1286 93),(R u109 Z2360 109),Z3882,Z6436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6496,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1304 u81 81),(R u109 Z2421 109),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z289,Z6742,Z289,Z289⟩,(R u93 Z1491 93),Z2754,(R (R Z4972 u12 12) u76 76)⟩,⟨⟨Z554,(R Z7298 u80 80),Z554,Z554⟩,(R u100 Z1800 100),Z2992,Z5555⟩,⟨⟨(R u20 Z1005 20),Z7550,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z2186,Z3375,Z6146⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6544,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1354,(R u113 Z2511 113),Z4773⟩,⟨⟨Z334,Z6833,Z334,Z334⟩,(R u93 Z1530 93),Z2782,(R (R Z5025 u12 12) u76 76)⟩,⟨⟨(R Z748 u47 47),(R Z7404 u80 80),(R Z748 u47 47),(R Z748 u47 47)⟩,(R u100 Z1868 100),(R Z3051 u127 127),Z5980⟩,⟨⟨Z1128,Z7712,Z1128,Z1128⟩,Z2235,Z3614,Z6242⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6592,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1394,(R u113 Z2555 113),(R (R (R (R Z4904 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u24 Z370 24),Z7059,(R u24 Z370 24),(R u24 Z370 24)⟩,(R u93 Z1580 93),Z2840,(R (R Z5110 u14 14) u78 78)⟩,⟨⟨Z926,(R Z7468 u80 80),Z926,Z926⟩,(R Z1971 u104 104),(R u109 (R u93 Z3150 93) 109),Z6022⟩,⟨⟨Z1191,Z7825,Z1191,Z1191⟩,(R (R Z2291 u76 76) u124 124),Z3692,(R Z6342 u80 80)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z6680,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u60 (R u20 Z1428 20) 60),(R u113 Z2616 113),(R (R Z4930 u12 12) u76 76)⟩,⟨⟨Z455,Z7088,Z455,Z455⟩,Z1712,(R u49 Z2895 49),(R (R Z5181 u14 14) u78 78)⟩,⟨⟨(R Z988 u81 81),Z7497,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u40 (R Z2056 u36 36) 40),Z3305,Z6080⟩,⟨(R u24 (R u20 Z1212 20) 24),(R u109 Z2326 109),Z3854,Z6410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6510,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1333,(R (R Z2458 u47 47) u64 64),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R Z297 u78 78),(R Z6787 u80 80),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u93 Z1496 93),Z2764,(R (R Z4979 u12 12) u76 76)⟩,⟨⟨Z558,Z7313,Z558,Z558⟩,(R u100 Z1847 100),(R Z2998 u124 124),Z5803⟩,⟨⟨(R u20 Z1009 20),Z7559,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z2193,Z3417,Z6156⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6554,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1359,Z2522,Z4804⟩,⟨⟨(R Z349 u103 103),(R Z6936 u80 80),(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1552 u78 78),Z2786,(R (R Z5043 u12 12) u76 76)⟩,⟨⟨(R Z771 u80 80),(R Z7417 u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u109 Z1905 109),(R u60 Z3060 60),Z5992⟩,⟨⟨Z1140,Z7721,Z1140,Z1140⟩,Z2239,Z3632,Z6272⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6636,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1407,Z2574,(R (R (R (R Z4909 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z7069 u80 80),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u93 Z1591 93),(R u40 (R u24 Z2850 24) 40),(R (R Z5123 u14 14) u78 78)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R Z7477 u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1975,(R (R Z3180 u61 61) u64 64),Z6034⟩,⟨⟨(R Z1196 u88 88),Z7835,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2314 109),Z3739,Z6358⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6692,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1463 u76 76) u84 84) u124 124),(R u60 (R u20 Z2646 20) 60),(R (R Z4935 u12 12) u76 76)⟩,⟨⟨Z505,Z7092,Z505,Z505⟩,(R (R Z1736 u33 33) u36 36),(R u113 Z2934 113),Z5220⟩,⟨⟨(R u20 Z993 20),Z7519,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u109 Z2116 109),(R (R Z3312 u124 124) u127 127),Z6096⟩,⟨(R u24 Z1217 24),(R u45 Z2332 45),Z3868,Z6422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6518,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1343,(R Z2484 u80 80),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R u39 Z309 39),Z6795,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1500,Z2773,(R (R Z4995 u12 12) u76 76)⟩,⟨⟨(R Z563 u76 76),Z7351,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u100 Z1854 100),(R u60 Z3009 60),Z5960⟩,⟨⟨(R u93 Z1082 93),Z7582,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2209,Z3462,Z6182⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6576,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1384,(R u49 Z2530 49),Z4822⟩,⟨⟨Z353,(R (R Z6945 u64 64) u80 80),Z353,Z353⟩,(R u29 Z1556 29),(R u63 (R u39 Z2807 39) 63),(R (R Z5060 u14 14) u78 78)⟩,⟨⟨Z776,(R (R Z7443 u64 64) u80 80),Z776,Z776⟩,(R u40 Z1937 40),(R u60 Z3067 60),Z6004⟩,⟨⟨(R Z1145 u88 88),Z7761,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2243,Z3639,(R Z6294 u80 80)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6654,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1411,(R u113 Z2602 113),(R (R (R (R Z4915 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z7076 u80 80),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R Z1629 u64 64),Z2867,(R (R Z5143 u14 14) u78 78)⟩,⟨⟨(R u20 Z941 20),(R Z7484 u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,(R u40 (R u39 Z1987 39) 40),Z3207,Z6052⟩,⟨⟨Z1200,Z7846,Z1200,Z1200⟩,(R u109 Z2318 109),Z3760,Z6378⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z6708 u64 64),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u29 Z1473 29),(R u49 Z2682 49),(R (R Z4955 u12 12) u76 76)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z7138,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R u100 Z1752 100),(R u60 Z2959 60),Z5296⟩,⟨⟨(R u20 Z997 20),Z7533,(R u20 Z997 20),(R u20 Z997 20)⟩,Z2150,Z3321,Z6114⟩,⟨Z1254,(R u109 Z2356 109),Z3876,Z6430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6528,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1347,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨Z328,Z6807,Z328,Z328⟩,(R u29 Z1507 29),Z2777,(R (R Z5006 u12 12) u76 76)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z7386,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u100 Z1864 100),(R (R Z3046 u124 124) u127 127),(R Z5972 u80 80)⟩,⟨⟨(R u24 Z1107 24),(R Z7622 u64 64),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2219,Z3564,Z6212⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6584,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1390,(R u113 Z2551 113),Z4870⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z7027,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,(R u63 (R u29 Z1566 29) 63),(R Z2836 u103 103),(R (R Z5069 u14 14) u78 78)⟩,⟨⟨Z797,(R Z7454 u80 80),Z797,Z797⟩,Z1957,(R (R u60 Z3075 60) u64 64),Z6012⟩,⟨⟨(R u24 Z1155 24),Z7785,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2269,Z3647,(R Z6324 u80 80)⟩⟩,⟨⟨⟨Z141,Z6664,Z141,Z141⟩,(R u60 Z1420 60),(R u113 Z2612 113),(R (R Z4923 u12 12) u76 76)⟩,⟨⟨(R u65 Z440 65),Z7082,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1655 u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z5173 u14 14) u78 78)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z7490,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u40 (R u39 Z2034 39) 40),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6066⟩,⟨(R u24 (R u20 Z1206 20) 24),(R u109 Z2322 109),Z3765,Z6394⟩⟩,⟨⟨⟨Z277,(R Z6733 u80 80),Z277,Z277⟩,(R u93 Z1487 93),Z2734,(R (R Z4964 u12 12) u76 76)⟩,⟨⟨(R Z534 u12 12),(R Z7195 u80 80),(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1763 u97 97),Z2982,Z5474⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z7537,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,Z2182,Z3351,Z6126⟩,⟨(R u93 Z1287 93),(R u109 Z2361 109),Z3883,Z6440⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17203 ok17203)
