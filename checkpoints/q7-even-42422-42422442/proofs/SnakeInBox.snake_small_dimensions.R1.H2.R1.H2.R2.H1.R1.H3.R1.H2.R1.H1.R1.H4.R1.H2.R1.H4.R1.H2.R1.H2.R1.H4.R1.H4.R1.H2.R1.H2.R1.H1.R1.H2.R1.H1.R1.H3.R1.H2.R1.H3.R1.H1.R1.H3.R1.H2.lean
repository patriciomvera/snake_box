import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s34313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 7969885242734605287460) (lf 57349)) (node (lf 7046733833) (lf 116554004594755) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964805) (lf 900819986804178998) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 135250333057104) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499205) (lf 3359103) (lf 8560181064089500958776) (lf 110510650499205)) (node (lf 7583670289) (lf 95668115193886) (lf 7583670289) (lf 7583670289)) (node (lf 61028197556295) (lf 1107970729612066824) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368015970476) (lf 7969741112153366380552) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44531361898509) (lf 16107462768) (lf 1108013059601662032) (lf 44531361898509)) (node (lf 135802505322663) (lf 116561655005256) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 137998642053140) (lf 65426915254295) (lf 65426915254295)) (node (lf 974963) (lf 8707691942095406694412) (lf 974963) (lf 974963))) (node (node (lf 1302559) (lf 98966985883700) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 7822230229749414133804) (lf 516151) (lf 516151)) (node (lf 6510338135) (lf 1130531060959739942) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 1062930883168305172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3408215) (lf 8781623046772594769956) (lf 1335435)) (node (lf 3020201997) (lf 95667175669776) (lf 3020201997) (lf 3020201997)) (node (lf 48933703852041) (lf 954873077937373256) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 1130537662458789992) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 878300893047848976) (lf 9076843020541638803512) (lf 7453250302387237781643)) (node (lf 1482805) (lf 109962706092076) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 891797947766325260) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957436235950) (lf 882780299124572168) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 79724190736521) (lf 918821190502998046) (lf 1153056759033544792) (lf 79724190736521)) (node (lf 106115288719541) (lf 14227783764) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288981) (lf 1130511268676403222) (lf 6510288981) (lf 6510288981)) (node (lf 7986815065) (lf 7305586271203111387150) (lf 7986815065) (lf 7986815065))) (node (node (lf 794641) (lf 918841539252813888) (lf 794641) (lf 794641)) (node (lf 106115624304824) (lf 8855355984270085161004) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095064) (lf 138001057972280) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490077) (lf 8781388851895389683734) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 828753596270444582) (lf 13221568645)) (node (lf 1433647) (lf 8264852992934283558928) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258696) (lf 9298167936022699835476) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131957033566408) (lf 140753864188020) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 774698310208405636) (lf 1080943082922860560) (lf 1098986069003206724) (lf 774698310208405636)) (node (lf 103916265447573) (lf 123156980039726) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309199059) (lf 1130485979371716622) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363561) (lf 1044909887320621064) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 918828892922937388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 774706003098042398) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1130504672546062372) (lf 1810643) (lf 1810643)) (node (lf 1711436585663037532) (lf 8560036925811680657422) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 810742502000967812) (lf 918844288233209928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926090784102505085681668) (lf 7822239238048180518958) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 1130522266879852612) (lf 1876131) (lf 1876131)) (node (lf 3457321) (lf 1107967979624726550) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4765048839) (lf 3342703) (lf 8707908129171172032550) (lf 4765048839)) (node (lf 1071961176664227982) (lf 7822284257551779889168) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 1130504670667014152) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091627) (lf 7231799291609604079624) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 87420906365067) (lf 13087801408) (lf 8707836089169320017990) (lf 87420906365067)) (node (lf 93696104730989123407855654) (lf 12214452278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 1071941932995690510) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566579) (lf 1153051256106614792) (lf 8389566579) (lf 8389566579))) (node (node (lf 10256777044238822162438) (lf 900815593925050414) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499757) (lf 900806792127774750) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 1130537657895387172) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686273) (lf 9076770939857856561166) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8486322024707295297670) (lf 1080976068271767619) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1008901980485697582) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1130533262130511942) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1153012775078117412) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3539279) (lf 9002902910864219226148) (lf 155659)) (node (lf 7046897673) (lf 1135023665269669972) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874311) (lf 1080963973643943990) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1130531064315183192) (lf 7449927719) (lf 7449927719))) (node (node (lf 109960357789828) (lf 3473791) (lf 9076689898154307928120) (lf 109960357789828)) (node (lf 7583834129) (lf 109961766567966) (lf 7583834129) (lf 7583834129)) (node (lf 100949364581849158054887438) (lf 698136016963354636) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211023) (lf 9076545756577952743432) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 16912449603) (lf 1108015258624950352) (lf 5435957263)) (node (lf 9076653869361651925142) (lf 138551887888456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 1130533258775068692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974903) (lf 1153030365653811212) (lf 974903) (lf 974903))) (node (node (lf 855771350710796430) (lf 107214464008244) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 819749695416352812) (lf 12953575607) (lf 12953575607)) (node (lf 778327) (lf 1130534359494672422) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 1153051256911921172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 8707908128071660404772) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 109960827043856) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 9298239987019668127816) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1071986464089030764) (lf 1908841) (lf 1908841))) (node (node (lf 3020038157) (lf 900827137522073616) (lf 9076897063737167347768) (lf 3020038157)) (node (lf 64325255864341) (lf 11543429164) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 1130522263121756172) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 8781532959386884407304) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731948684) (lf 954849988058832926) (lf 9076870068527682142312) (lf 9731948684)) (node (lf 12886417588) (lf 15033172054) (lf 12886417588) (lf 12886417588)) (node (lf 123709622493385) (lf 137998776270870) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852597305) (lf 6789140487533087719438) (lf 7852597305) (lf 7852597305))) (node (node (lf 303139) (lf 954868685058244672) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 1008900880974069804) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589652184) (lf 1062950677531951160) (lf 140752589652184) (lf 140752589652184)) (node (lf 3490079) (lf 7231952421693516349462) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 7305793449980110340134) (lf 11074183301)) (node (lf 61026049777679) (lf 7527046280379342618640) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 9298240000213807661152) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 6124949611188743929864) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 10940039198) (lf 9076843027138708570180) (lf 918828891447050372)) (node (lf 134702591025301) (lf 105565196386356) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1130494775464869902) (lf 1744981) (lf 1744981)) (node (lf 140753663541480) (lf 1107960283043332104) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182981059645083369476) (lf 954870334929666092) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466523) (lf 7084333437505344225310) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 1130512369127571492) (lf 1827027) (lf 1827027)) (node (lf 14020088509751603462204) (lf 7305793436785970806798) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 8412526040113556504708) (lf 109962102227016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 864786791201767470) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1130533261996294212) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 9076861016248450646038) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 8781713119864653971494) (lf 13355786375)) (node (lf 3154485265) (lf 900799096083251216) (lf 3154485265) (lf 3154485265)) (node (lf 130305886822541) (lf 1130512367248523272) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 6789140484234552836104) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938927759) (lf 639043) (lf 9076843028238220197958) (lf 96217938927759)) (node (lf 93696104730988573316399126) (lf 131953610063926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771093) (lf 140754333843470) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 9076437672385918910476) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 819742003734659206) (lf 95668451000366) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 9298167906335885885470) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 140754334023716) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569216) (lf 1153056754067488782) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 7046750245) (lf 1135019269370642508) (lf 7046750245) (lf 7046750245)) (node (lf 98530627489893313900199942) (lf 9298113871936450363438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709733) (lf 1130537660177088582) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 7969822192339821985828) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1044925280483409956) (lf 1204357)) (node (lf 11745468587) (lf 138546787303491) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 1080969471202082880) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118569510) (lf 1130537661385048152) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1006739467) (lf 10939924496) (lf 1071957873766563896) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 10603905054) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523156041) (lf 738675560435449868) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449731119) (lf 828737103596027912) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 878296495940796446) (lf 140753461166160) (lf 44531361882121)) (node (lf 1515577) (lf 123158993305676) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 1130537656821645332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577872102) (lf 140746884251660) (lf 16577872102) (lf 16577872102))) (node (node (lf 8191210140077751713934) (lf 1135014320561684532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 8855301941074556616748) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 1130538757541249062) (lf 778271) (lf 778271)) (node (lf 3211535) (lf 6125057705276382412822) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 1153049058962374692) (lf 2483101701)) (node (lf 130304812884133) (lf 9664380944) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 1080976068271849548) (lf 128106595147913) (lf 128106595147913)) (node (lf 860233) (lf 1108015261108060268) (lf 860233) (lf 860233))) (node (node (lf 81000834017446539126980612) (lf 79170072240144) (lf 8560181070686570725444) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553901350691461298487368) (lf 1130533258238197772) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211025) (lf 891787498379329544) (lf 7584211025) (lf 7584211025))) (node (node (lf 1543675923) (lf 1080950779504255006) (lf 9076870070726705397868) (lf 1543675923)) (node (lf 417835) (lf 138553498501216) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1071941933532561430) (lf 778333) (lf 778333)) (node (lf 1693418338862825528) (lf 7969732108252646506510) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1400995) (lf 1008911880586788928) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 1080958476085805100) (lf 614467) (lf 614467)) (node (lf 827427) (lf 1098979474550980664) (lf 827427) (lf 827427)) (node (lf 3277089) (lf 9076626829067826954262) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 8560181054193896308774) (lf 1543577607)) (node (lf 131403384971407) (lf 7084333429808762830864) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 1130481580922486792) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 6051171642093026263048) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43432789811215) (lf 13087637548) (lf 972886377069412422) (lf 43432789811215)) (node (lf 9002857885867424759972) (lf 116560312827956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 1130511268139532302) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679251) (lf 8781623031379431981064) (lf 7852679251) (lf 7852679251))) (node (node (lf 116558232961156) (lf 1008913530458210348) (lf 116558232961156) (lf 116558232961156)) (node (lf 2056347) (lf 810734799580200990) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1130522264732368932) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 8560181040999756775438) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 56628540203047) (lf 1135017065582231619) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111478853765) (lf 7822320302841473335342) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1130538759554515012) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 7305658340891777351716) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 7305793459875714990136) (lf 11208417415)) (node (lf 925743) (lf 918813494592765968) (lf 925743) (lf 925743)) (node (lf 1062970472097464460) (lf 1130522262853320712) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 8560027915313891016712) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 711647915559436422) (lf 14228676692) (lf 1153051260267364422) (lf 711647915559436422)) (node (lf 105015777091751) (lf 12885540928) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 747682760227078164) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 7305649320498383061004) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100066162565254) (lf 95663283527726) (lf 100066162565254) (lf 100066162565254)) (node (lf 16980091053) (lf 7527055302971760164908) (lf 16980091053) (lf 16980091053)) (node (lf 1024093) (lf 1130511269750145062) (lf 1024093) (lf 1024093)) (node (lf 3187075) (lf 738671708118220820) (lf 3187075) (lf 3187075))) (node (node (lf 3825524745) (lf 123156241842254) (lf 3825524745) (lf 3825524745)) (node (lf 127007083520135) (lf 7822239241346715402292) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 127553751547984) (lf 16443613413) (lf 16443613413)) (node (lf 3211591) (lf 9002839860469435924516) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1107975676206120996) (lf 1204359)) (node (lf 15772016811) (lf 1135039055815114819) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 8855355999663247949896) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 774708755769425936) (lf 9002983986652628320312) (lf 11476770955)) (node (lf 12282388627) (lf 95669054717996) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 828747552983023628) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957436268774) (lf 8781478916191355863048) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 139273) (lf 819741998096760862) (lf 9076843038133824847960) (lf 139273)) (node (lf 4362543157) (lf 704590) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 747682760361295894) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577773750) (lf 9076870017950147264524) (lf 16577773750) (lf 16577773750))) (node (node (lf 4362330129) (lf 900825483422752832) (lf 4362330129) (lf 4362330129)) (node (lf 532541) (lf 8855337969871575646252) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 1130511270958104632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195157) (lf 738672807629848598) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 9076897052742051069988) (lf 4630814725)) (node (lf 1062944631225090188) (lf 6346391609265000529936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906121) (lf 131948912230478) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033582820) (lf 1130537662861443182) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95117487743109) (lf 79170609111056) (lf 972885277557784644) (lf 95117487743109)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461164236816) (lf 1130537656284774412) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584161873) (lf 9002902895471056437256) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 1153056760375722092) (lf 12013707411)) (node (lf 1548459) (lf 6715389548831227346974) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 140754333909014) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 9002749776382260445198) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044026257412) (lf 1135012667535679552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 810743595673223214) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 891820488761327684) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 7969885235038023893014) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3211631) (lf 140748629082150) (lf 2617368583)) (node (lf 855780147877691534) (lf 7822230214356251344912) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947140) (lf 1130493675550572552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792429645) (lf 8559928836122088685576) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 81604190059559036492267526) (lf 12215148598) (lf 1098987168514834502) (lf 81604190059559036492267526)) (node (lf 9002857885867424645268) (lf 138550545711156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 137998239399950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880275) (lf 9076842994153359736840) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 810743601377476654) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 8855256897381701435422) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 1130533259848810532) (lf 1663131) (lf 1663131)) (node (lf 210014640521278) (lf 1071934784022380558) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 819750800901554310) (lf 112163272900684) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7822338331541218279556) (lf 7822338317239982850094) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1130522267014070342) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 8707610890496253411364) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3441021) (lf 8781532985775163473976) (lf 1122313)) (node (lf 532525) (lf 1080943082922950672) (lf 532525) (lf 532525)) (node (lf 61028331806795) (lf 1130533257969762312) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127393965) (lf 1153011673687425032) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 15033172003) (lf 1062968266563715152) (lf 783713206178758790)) (node (lf 135802102669463) (lf 131954281152576) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 882790749048438804) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513849524) (lf 8560036924712169029644) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269899) (lf 1135002771931029550) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 8264925065921484406828) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 137999850012710) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 9002839851673342902292) (lf 3449251) (lf 3449251))) (node (node (lf 303113) (lf 131954482479182) (lf 303113) (lf 303113)) (node (lf 1035937878814244998) (lf 1135006070466002996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 130852286480464) (lf 16443547813) (lf 16443547813)) (node (lf 3342663) (lf 7969876235535350530084) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 8560181053094384680996) (lf 90117)) (node (lf 466953) (lf 116561319477332) (lf 466953) (lf 466953)) (node (lf 57729259987013) (lf 8265042165009354391606) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 138005219033168) (lf 7047274535) (lf 7047274535))) (node (node (lf 79174032212100) (lf 3383707) (lf 8707755016679445807160) (lf 79174032212100)) (node (lf 532497) (lf 98966650126366) (lf 532497) (lf 532497)) (node (lf 61028197523471) (lf 1130538755527983112) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 8560036922513145774088) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140973577) (lf 16107044931) (lf 140753058463824) (lf 1140973577)) (node (lf 135801968320663) (lf 13422477384) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 1044920335634071572) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896983) (lf 9076626823570268815372) (lf 7986896983) (lf 7986896983))) (node (node (lf 2080563215) (lf 954862087988478004) (lf 2080563215) (lf 2080563215)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 6510338127) (lf 1062940781927301158) (lf 6510338127) (lf 6510338127)) (node (lf 3211529) (lf 140747421122580) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3424599) (lf 9002983975657512042532) (lf 1597579)) (node (lf 7315234853) (lf 98965710602256) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874249) (lf 8855392028460266979400) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1108013062084804712) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 864780748316999696) (lf 1153049060304551992) (lf 1155085)) (node (lf 29140480991253) (lf 112161729380396) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434513) (lf 85221547048972) (lf 62127843434513) (lf 62127843434513)) (node (lf 131407344877742) (lf 7969876220142187741192) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724123619464) (lf 918841536971112478) (lf 8781713156148537688168) (lf 79724123619464)) (node (lf 105565532897460) (lf 123159530176596) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973385289) (lf 891797948437413910) (lf 5973385289) (lf 5973385289)) (node (lf 7986815033) (lf 7969669057857863204878) (lf 7986815033) (lf 7986815033))) (node (node (lf 794689) (lf 105564055650368) (lf 794689) (lf 794689)) (node (lf 1153027620231151800) (lf 9298077842039919706156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 1130522266074546232) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 9002749780780306956310) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 8560118003799113007142) (lf 10000375941)) (node (lf 3154436111) (lf 6420241635954756255760) (lf 3154436111) (lf 3154436111)) (node (lf 1044953874296242312) (lf 9298239993616737894484) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1925227) (lf 140754334679156) (lf 1925227) (lf 1925227))) (node (node (lf 918813498284261508) (lf 1134996725959720976) (lf 1107993268392165444) (lf 918813498284261508)) (node (lf 134702859493557) (lf 131953073193006) (lf 134702859493557) (lf 134702859493557)) (node (lf 14295916691) (lf 738675560569667598) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 1062924286098538504) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 918841537910636588) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 8264916051025648255006) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 882795697320525860) (lf 1810635) (lf 1810635)) (node (lf 1711436585663037500) (lf 1153012773601722382) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1026919682631049378) (lf 109964249645128) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 819750795464851502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1044942876092203076) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 8560262110191096102934) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 8781695105466144456742) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 8265006115321614434320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 882790748243132424) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 7969669054559328321544) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96216999387275) (lf 13422362691) (lf 8781623065464292442182) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 116560447045686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237781) (lf 1130534357884059662) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566549) (lf 1153056753664835592) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777044239291965446) (lf 900827139535339566) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107757) (lf 86867190595614) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 1107975678689460260) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 9076861011850404134926) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 319525) (lf 1080976073842098252) (lf 319525) (lf 319525)) (node (lf 47834058006599) (lf 1080959575597367342) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 1071965573368102982) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 7231952429390097743908) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 9076689887159191650340) (lf 77978150488493595035746308)) (node (lf 10920940896786177097736) (lf 1135023662652096579) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535120453641) (lf 105558888267840) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1062968269717995608) (lf 7986798663) (lf 7986798663))) (node (node (lf 109960827576454) (lf 3506559) (lf 1153030368606601272) (lf 109960827576454)) (node (lf 11216124835161132335120) (lf 112160789856286) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 100949364644900102929465358) (lf 1130481581190922252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 1153012773199069192) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 16913031292) (lf 140753326932048) (lf 5435957263)) (node (lf 9076626847213796245654) (lf 13690847308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 1071941933398343700) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 1044912086343876620) (lf 7986798679) (lf 7986798679))) (node (node (lf 999886538786652302) (lf 1008905283517022260) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 8264961094718503436332) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 1098969578946330662) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 1153052356423565332) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3359067) (lf 8781695104366632828964) (lf 1089541)) (node (lf 130303739125925) (lf 112159850332176) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 1080976068271784012) (lf 110514274869385) (lf 110514274869385)) (node (lf 860263) (lf 1130534364192292972) (lf 860263) (lf 860263))) (node (node (lf 5167521805) (lf 918813493921603600) (lf 1153056756886061112) (lf 5167521805)) (node (lf 64324987297813) (lf 123156845821996) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 1044920335097200652) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211053) (lf 9002893888271801679880) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731948680) (lf 86867190505502) (lf 1153052362060709992) (lf 9731948680)) (node (lf 516157) (lf 16107044950) (lf 516157) (lf 516157)) (node (lf 15034163412) (lf 972862741730230294) (lf 15034163412) (lf 15034163412)) (node (lf 7852466233) (lf 7231862345302922264590) (lf 7852466233) (lf 7852466233))) (node (node (lf 319523) (lf 954868679756505152) (lf 319523) (lf 319523)) (node (lf 140750441906360) (lf 1080958476085739564) (lf 140750441906360) (lf 140750441906360)) (node (lf 843877) (lf 1130533261190987832) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 7305739397988488773654) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 8560172046994641551398) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 774698305979777040) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980235) (lf 698134917183275016) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 630578719991365640) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401540) (lf 10603749406) (lf 1153049061109858372) (lf 918828891648401540)) (node (lf 134702859460757) (lf 109963242962996) (lf 134702859460757) (lf 134702859460757)) (node (lf 46734814781461) (lf 828747553117241358) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663525096) (lf 140746615816200) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 117110136283283) (lf 94563771899948) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056371) (lf 7379481342685233922078) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 90170356006948) (lf 1827019) (lf 1827019)) (node (lf 141304224719085) (lf 8560172033800502018062) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368103) (lf 109956934729795) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 864786791738638382) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1071964473856475204) (lf 1990891) (lf 1990891)) (node (lf 3260721) (lf 1153056754604359702) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10134610055) (lf 3424633) (lf 9076861025044543668262) (lf 10134610055)) (node (lf 7583686701) (lf 8855337954478412857360) (lf 7583686701) (lf 7583686701)) (node (lf 1062970472097464516) (lf 85221278613512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091621) (lf 7305649318299359805448) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96217938911371) (lf 1597518) (lf 1153049061244076102) (lf 96217938911371)) (node (lf 101717107957927) (lf 138550679928886) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 698140415546802196) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 1153002877862707212) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86871553228934) (lf 95662746656814) (lf 86871553228934) (lf 86871553228934)) (node (lf 16980123837) (lf 9298239963929923944478) (lf 16980123837) (lf 16980123837)) (node (lf 761941) (lf 828753601303609382) (lf 761941) (lf 761941)) (node (lf 141304157438144) (lf 1153003977911222292) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 466983) (lf 116553870327875) (lf 466983) (lf 466983)) (node (lf 98531217785703672605851654) (lf 1080959575597432878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 1130538759688732742) (lf 16443580645) (lf 16443580645)) (node (lf 3293509) (lf 8560118002699601379364) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1062939679261327396) (lf 1335429)) (node (lf 11611234443) (lf 1080987066810892384) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 1135012667535835200) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 1130538760896692312) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 13087408144) (lf 1107986671322398776) (lf 2885787659)) (node (lf 12282405043) (lf 123155906297886) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 1130493675819008012) (lf 53331750412365) (lf 53331750412365)) (node (lf 110620845065368920025317422) (lf 7969822176946659196936) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 139277) (lf 783713201077731358) (lf 140753863868496) (lf 139277)) (node (lf 3825655861) (lf 131955086458956) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 140754333892628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805928259766) (lf 9003074034455920082956) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 253969) (lf 100066497577014) (lf 253969) (lf 253969)) (node (lf 12819226783) (lf 7527172396562072010796) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 140748629696550) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 6789140491931134230550) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 9003074047650059616292) (lf 4630585349)) (node (lf 130303739076749) (lf 123154966773776) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 116554004594766) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 1130538762238869612) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95117487743115) (lf 107212048023568) (lf 8707755023276515573828) (lf 95117487743115)) (node (lf 93091568007182266614972436) (lf 100067235512366) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 101553901283135817486237712) (lf 1071941932861472780) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722695761) (lf 7969885227341442498568) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570207763) (lf 1134993975838007326) (lf 1153052362329145452) (lf 5570207763)) (node (lf 1414164371881738282) (lf 138554572243056) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 761939) (lf 1130534358420930582) (lf 761939) (lf 761939)) (node (lf 1693418338862694456) (lf 8560027918612425900046) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1466531) (lf 1080969474624847936) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 8855446056262632734764) (lf 680003) (lf 680003)) (node (lf 876647) (lf 1130537659237564472) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 7305793441184017317910) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 1153030367398641702) (lf 2617319431)) (node (lf 105015105872015) (lf 7379481334988652527632) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 698139315229851656) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 6124958618387998687240) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863553039) (lf 11678277678) (lf 1044943972181082182) (lf 43433863553039)) (node (lf 9002857885867424759956) (lf 12080300084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 891797947900542990) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 9076770936559321677832) (lf 16577896691) (lf 16577896691))) (node (node (lf 116560313360530) (lf 1080971124496269356) (lf 116560313360530) (lf 116560313360530)) (node (lf 9224227824150015983770) (lf 8264952079822667284510) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 9076689875064563744782) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88859811120685952352403462) (lf 1135017070347386952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 900815588757667886) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 140754334285892) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 747687703466000420) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 882806687403638840) (lf 13355901063)) (node (lf 4362461201) (lf 8855355968876922372112) (lf 4362461201) (lf 4362461201)) (node (lf 8707854107422429315212) (lf 1044920334828765192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 8707601867903835865096) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 783705509597364358) (lf 1335382) (lf 1153055658313941062) (lf 783705509597364358)) (node (lf 105015777091735) (lf 116561118134336) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 1130494775867523092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 738667310071709708) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 819742003734659206) (lf 1008901984982138926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1135012671898681516) (lf 783720898397323308) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101305045) (lf 891803996086911014) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 8560027921910960783380) (lf 3195139) (lf 3195139))) (node (node (lf 7046897703) (lf 131948912164899) (lf 7046897703) (lf 7046897703)) (node (lf 126457260597442) (lf 7822284277342989189172) (lf 126457260597442) (lf 126457260597442)) (node (lf 15906676933) (lf 138004279394384) (lf 15906676933) (lf 15906676933)) (node (lf 3227975) (lf 9076626836764408348708) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 140748494864420) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1135039060579942512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 109956934778952) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 878296495001272336) (lf 9076770962947600744504) (lf 13624254603)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434569) (lf 1130504670935449612) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796782) (lf 9076626821371245559816) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957257) (lf 864780749256523806) (lf 1153049062452035672) (lf 5435957257)) (node (lf 4362543157) (lf 15033172046) (lf 4362543157) (lf 4362543157)) (node (lf 5973401685) (lf 1130494776001740822) (lf 5973401685) (lf 5973401685)) (node (lf 7986913385) (lf 6051198666989325418510) (lf 7986913385) (lf 7986913385))) (node (node (lf 6509813777) (lf 900827140743299136) (lf 6509813777) (lf 6509813777)) (node (lf 532537) (lf 918828887218683948) (lf 532537) (lf 532537)) (node (lf 141302345490649) (lf 891813891691561016) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162391) (lf 7969732112650693017622) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 1153055656032239652) (lf 9463472261)) (node (lf 1062952877763674252) (lf 6420178585559972954128) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296258756) (lf 1080987063388209230) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1080992019110461640) (lf 1130538762373087342) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112709673787525) (lf 107212048089104) (lf 1044942872669454404) (lf 112709673787525)) (node (lf 134702591025331) (lf 11677581358) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 1130538755796418572) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 9076689871766028861448) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 864785697394393132) (lf 1153055660998295662) (lf 14161191059)) (node (lf 1548443) (lf 7084324430306089467934) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 747687708499165220) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 9076536752677232869390) (lf 2056435) (lf 2056435))) (node (node (lf 99517413499013) (lf 918844280247222307) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 810743596210094126) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 8560181045397803286550) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 8560262118987189125158) (lf 4764852231)) (node (lf 1071961176664260774) (lf 9297969740255699828752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344237589254090412032012) (lf 747682759421771784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429613) (lf 8559955857719852957704) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81605370651179753903570950) (lf 12885426211) (lf 1107994367903793222) (lf 81605370651179753903570950)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1044920335231418382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 1153049057083326472) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 819750800632234030) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 9297978755151535980574) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 1071946881670430756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 210014103650366) (lf 140747018469390) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1035927981531652258) (lf 954875276826345539) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412634141899923931268) (lf 8855355985369596788782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 8781397866791225835556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899086345) (lf 3473789) (lf 9076680890955053170744) (lf 4899086345)) (node (lf 368657) (lf 9298113855443775946768) (lf 368657) (lf 368657)) (node (lf 61028331806791) (lf 1071941932593037320) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007368016167116) (lf 6789149491433807593480) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1187857) (lf 15033720928) (lf 1108004263508508752) (lf 1187857)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 891797948303196180) (lf 48934106587159) (lf 48934106587159)) (node (lf 1103514964915290292) (lf 7231952416195958210572) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 172045) (lf 1135014320159031342) (lf 172045) (lf 172045)) (node (lf 532543) (lf 7084360466799689891884) (lf 532543) (lf 532543)) (node (lf 16980353237) (lf 972868789379727398) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 1153029266679037972) (lf 3482023) (lf 3482023))) (node (node (lf 860197) (lf 138549404860494) (lf 860197) (lf 860197)) (node (lf 126457193447558) (lf 8265096207105371308084) (lf 126457193447558) (lf 126457193447558)) (node (lf 15369543845) (lf 138004682096720) (lf 15369543845) (lf 15369543845)) (node (lf 3375437) (lf 8560172045895129923620) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 8707755005684329529380) (lf 155653)) (node (lf 860217) (lf 1008922877850550356) (lf 860217) (lf 860217)) (node (lf 40136939708425) (lf 1080963973643878454) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 17181925456) (lf 7986864231) (lf 7986864231))) (node (node (lf 900799099506311300) (lf 3408255) (lf 8781541992974418231352) (lf 900799099506311300)) (node (lf 925761) (lf 100066161770526) (lf 925761) (lf 925761)) (node (lf 100949364644900102929465414) (lf 140747891343368) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007367613317292) (lf 8781397851398063046664) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1140973577) (lf 16107724912) (lf 1071986461069115472) (lf 1140973577)) (node (lf 7010591510958326464662) (lf 123158724870216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 1130531059751780372) (lf 65426781003799) (lf 65426781003799)) (node (lf 974951) (lf 1153029266142167052) (lf 974951) (lf 974951))) (node (node (lf 10551960982613777367054) (lf 954870335466537012) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 516143) (lf 7084369473998944649260) (lf 516143) (lf 516143)) (node (lf 794719) (lf 1130533259983028262) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 9003074038853966594068) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3473751) (lf 9076770951952484466724) (lf 1335443)) (node (lf 7315234829) (lf 100065222246416) (lf 7315234829) (lf 7315234829)) (node (lf 57730333745161) (lf 1008916274136924232) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 1130538761970434152) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020005387) (lf 864770297789153296) (lf 9076861034940148318264) (lf 3020005387)) (node (lf 31339638464533) (lf 11543363628) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 137998105182220) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 8560172030501967134728) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 86866653634590) (lf 9003074085033454960744) (lf 79724123619464)) (node (lf 12416630964) (lf 131955623329876) (lf 12416630964) (lf 12416630964)) (node (lf 6510288969) (lf 1130512368188047382) (lf 6510288969) (lf 6510288969)) (node (lf 7986683961) (lf 9076473702282449567758) (lf 7986683961) (lf 7986683961))) (node (node (lf 6510092305) (lf 105558351306816) (lf 6510092305) (lf 6510092305)) (node (lf 1153027620231151800) (lf 954857684640317484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 1044936279022436408) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359007) (lf 9076536757075279380502) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 8707691956389057855526) (lf 11074117765)) (node (lf 7449468967) (lf 7084324422609508073488) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 1135030259721961558) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 140754334695542) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046280383705464964) (lf 1134986279256612880) (lf 140750642348100) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 138550143057966) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 1130493675953225742) (lf 16309182611) (lf 16309182611)) (node (lf 132507124990184) (lf 1071931485487497224) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704425491) (lf 94568939372588) (lf 5704425491) (lf 5704425491)) (node (lf 2056383) (lf 8855211861385427648542) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1130511269615927332) (lf 2056413) (lf 2056413)) (node (lf 1711436585662906428) (lf 828740402130911246) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1026915284114751620) (lf 954873077803057219) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 8264961095818015064110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1130531062973005892) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 9076770944255903072278) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 9076843010646034153510) (lf 10134560903)) (node (lf 385069) (lf 8855301925681393827856) (lf 385069) (lf 385069)) (node (lf 130306960629957) (lf 1130511267736879112) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 8559964864919107715080) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365063) (lf 13423370312) (lf 9076770970644182138950) (lf 87420906365063)) (node (lf 93696104703966975552176150) (lf 12214517814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 1130537656418992142) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566517) (lf 639588118269378572) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985488019) (lf 918829992434565166) (lf 100615985488019) (lf 100615985488019)) (node (lf 1024061) (lf 1080950779504345118) (lf 1024061) (lf 1024061)) (node (lf 794717) (lf 1130538757407031332) (lf 794717) (lf 794717)) (node (lf 141303419248833) (lf 9076870019049658892302) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 3825524773) (lf 1135019267223158860) (lf 3825524773) (lf 3825524773)) (node (lf 56630687948871) (lf 1135002771931119662) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 1130534361642156102) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 7305739405685070168100) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1153030367264423972) (lf 1106053)) (node (lf 1400875) (lf 1135023667417153620) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 1080969471202017344) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 1130533263338471512) (lf 7986798631) (lf 7986798631))) (node (node (lf 109960827576452) (lf 3539327) (lf 1044936275599687736) (lf 109960827576452)) (node (lf 1466419) (lf 10603839518) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 698139315498287116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 7231952413996934955016) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1140957193) (lf 774708756708950046) (lf 1099009158747635792) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 116561923440716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 1130534358286712852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1062926485121794060) (lf 7986667575) (lf 7986667575))) (node (node (lf 999903581552459926) (lf 1080962877555081268) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 864785691690139692) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 1130537658029604902) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 1153055654958497812) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3391835) (lf 9003056033251550101540) (lf 872488965)) (node (lf 130303739125901) (lf 9664315408) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906183) (lf 8265096220299510841420) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161865) (lf 1099008061853302892) (lf 7584161865) (lf 7584161865))) (node (node (lf 42334217707533) (lf 918841536031588368) (lf 891820483728162884) (lf 42334217707533)) (node (lf 93089501971846011145191444) (lf 131952938975276) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843418129) (lf 1130531059214909452) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 9076680864566774104072) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731932296) (lf 1008895937332641822) (lf 9076897090125446414440) (lf 9731932296)) (node (lf 516147) (lf 16912449622) (lf 516147) (lf 516147)) (node (lf 14564360392) (lf 1044920335768289302) (lf 14564360392) (lf 14564360392)) (node (lf 7047159865) (lf 7305649321597894688782) (lf 7047159865) (lf 7047159865))) (node (node (lf 1351843) (lf 105564055715904) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1135001672419491884) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1071957876786708536) (lf 876645) (lf 876645)) (node (lf 3178785) (lf 828744800177422358) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221798021) (lf 3178861) (lf 9076680881059448520742) (lf 13221798021)) (node (lf 96218744414351) (lf 8855211853688846254096) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 1130480481410842632) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 8559919828922833928200) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 13087522846) (lf 9076861041537218084932) (lf 1171471)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 1130504671069667342) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 8560262102494514708488) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 107213927137324) (lf 117110136283269) (lf 117110136283269)) (node (lf 1400987) (lf 783713201815928862) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 137999715794980) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 891790796914212878) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691372583) (lf 109964249710664) (lf 3691372583) (lf 3691372583)) (node (lf 112713432342661) (lf 8855301942174068244526) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1130534361507938372) (lf 1925315) (lf 1925315)) (node (lf 3309873) (lf 6789149506826970382372) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 1153052357631524902) (lf 11208351879)) (node (lf 532527) (lf 918813494055895056) (lf 532527) (lf 532527)) (node (lf 990904631520952460) (lf 137997836746760) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823949) (lf 738665111048454152) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911367) (lf 14228414548) (lf 8781713137456840015942) (lf 96217938911367)) (node (lf 101717107957911) (lf 109964048269376) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 738675560972320788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706483601589) (lf 6789140486433576091660) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100066162565266) (lf 107214061289518) (lf 100066162565266) (lf 100066162565266)) (node (lf 12685058221) (lf 7084333445201925619756) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1130504672680280102) (lf 8389369933) (lf 8389369933)) (node (lf 141303352131776) (lf 6125057704176870785044) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 319497) (lf 116561319460942) (lf 319497) (lf 319497)) (node (lf 98531217821732469624815622) (lf 1135002771931185198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 140754334302278) (lf 15638241477) (lf 15638241477)) (node (lf 3342661) (lf 8707691955289546227748) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1071946878650286116) (lf 1597573)) (node (lf 15772000427) (lf 1135030262339436640) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 918844280381472840) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 140754334449752) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 734173610343907344) (lf 140749837041720) (lf 5033271307)) (node (lf 12148170899) (lf 131951999451166) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 747682759690207244) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090799) (lf 8560117987306438590472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957261) (lf 810734798842003486) (lf 140753998102608) (lf 5435957261)) (node (lf 4362543159) (lf 138552156323916) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 738675561106538518) (lf 1777753) (lf 1777753)) (node (lf 16577872054) (lf 9076861010750892507148) (lf 16577872054) (lf 16577872054))) (node (node (lf 532511) (lf 107214598225974) (lf 532511) (lf 532511)) (node (lf 1581121) (lf 900814488709169196) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 140754334040102) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 7231862349700968775702) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 9076861023945032040484) (lf 4630618117)) (node (lf 846771849111306380) (lf 131951059927056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502109321) (lf 1080980466318344270) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388489) (lf 140754334613612) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112709673787531) (lf 954842291477438480) (lf 9002902928456405270596) (lf 112709673787531)) (node (lf 93091568025198314593222676) (lf 105564793733166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553901350691461298487312) (lf 1130534357749841932) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584194665) (lf 8560181037701221892104) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422740499) (lf 783720904101576748) (lf 9076897092324469669996) (lf 3422740499)) (node (lf 1564861) (lf 6420241643651337650206) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 1098963531296833558) (lf 761931) (lf 761931)) (node (lf 1693418338057388088) (lf 8707601871202370748430) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1351717) (lf 1080969471201927232) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 9298239971626505338924) (lf 1614019) (lf 1614019)) (node (lf 843811) (lf 1130538758749208632) (lf 843811) (lf 843811)) (node (lf 3326245) (lf 8560172038198548529174) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 972868784883367974) (lf 4764803079)) (node (lf 131404458746023) (lf 783705505234534416) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 698140414741495816) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 6789041405042750504968) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43432789794827) (lf 13087653934) (lf 1062958370958999622) (lf 43432789794827)) (node (lf 9002839869819446395028) (lf 123157382692916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1130512367651176462) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 8707908112678497615880) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087049461892) (lf 1135001675037114412) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548349) (lf 9297969747952281223198) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1130531060825522212) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 972855590743834638) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059360903) (lf 112161125417036) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 9298059828740921819182) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 108862053679174) (lf 1597603) (lf 1597603)) (node (lf 3424565) (lf 7969741127546529169444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 8560172056890246201400) (lf 13356032135)) (node (lf 7583834159) (lf 9298077826646756917264) (lf 7583834159) (lf 7583834159)) (node (lf 1062970472097415308) (lf 1130531058946473992) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057627309) (lf 8781388844198808289288) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 783713206245908618) (lf 704579) (lf 1153056757825585222) (lf 783713206245908618)) (node (lf 101717107859607) (lf 12885606464) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 828747553519894548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 8560027917512914272268) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1302683) (lf 1080959579020197934) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 7822203208151649861676) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1130512369261789222) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 8707601874500905631764) (lf 3219847) (lf 3219847))) (node (node (lf 7046750217) (lf 131952334995534) (lf 7046750217) (lf 7046750217)) (node (lf 109964519030918) (lf 9298023803242437673012) (lf 109964519030918) (lf 109964519030918)) (node (lf 15906676901) (lf 129752774836304) (lf 15906676901) (lf 15906676901)) (node (lf 3260743) (lf 7305793448880598712356) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 8560262117887677497380) (lf 1597575)) (node (lf 1417261) (lf 86871082516496) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1008916274136858696) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1130534363923857512) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 783715955024183312) (lf 8781695115361749106744) (lf 11476787339)) (node (lf 16308920467) (lf 100067101294636) (lf 16308920467) (lf 16308920467)) (node (lf 44535523123217) (lf 882790748511567884) (lf 44535523123217) (lf 44535523123217)) (node (lf 1080995317913796782) (lf 1153022668803866632) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957257) (lf 864777994370547742) (lf 9076861052532334362712) (lf 5435957257)) (node (lf 466997) (lf 16107044942) (lf 466997) (lf 466997)) (node (lf 6510288983) (lf 1130504671606538262) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 6051207674188580175886) (lf 7986913369) (lf 7986913369))) (node (node (lf 6510092319) (lf 918839888039215168) (lf 6510092319) (lf 6510092319)) (node (lf 141300197744825) (lf 7822338316140471222316) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345474265) (lf 1130512370469748792) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277079) (lf 8560027923010472411158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 1153056755543883812) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 7084261372214724771856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972888033719779464) (lf 1080980466318360660) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 128108541542600) (lf 140754334629998) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552868493) (lf 1008895936393117712) (lf 1062957271447371844) (lf 112711552868493)) (node (lf 134702322573461) (lf 116559910174766) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 140754333827084) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 1153030365385375752) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 900814488306475052) (lf 1153056760509939822) (lf 12013723795)) (node (lf 2056381) (lf 7527046288075924013086) (lf 2056381) (lf 2056381)) (node (lf 1558297154291384394) (lf 1130494776941264932) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 2056427) (lf 1153011674090078222) (lf 2056427) (lf 2056427))) (node (node (lf 125906229502117) (lf 918844286085726280) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 7084369475098456277038) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 107762542051396) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 972859988790345750) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 8781623047872106397734) (lf 2617434119)) (node (lf 1071952929991475342) (lf 819734302253563920) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 1130494775062216712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 8707529810309797806088) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81605370723237347941498886) (lf 12886237248) (lf 140750776565830) (lf 81605370723237347941498886)) (node (lf 65424767508503) (lf 109963377180726) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 1130531059349127182) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056519836713138) (lf 9003074032256896827400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256632915856606773254) (lf 864786796906020910) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499765) (lf 864777995108745246) (lf 499765) (lf 499765)) (node (lf 1810525) (lf 1130534359360454692) (lf 1810525) (lf 1810525)) (node (lf 1720439936224313406) (lf 8560262105793049591822) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1035923583015338118) (lf 954875284275494988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670170696942895236) (lf 954858784151945262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1130531063107223622) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 9002758795676143108132) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 1153029269094957112) (lf 9740205138888510980100)) (node (lf 925741) (lf 9298239956233342550032) (lf 925741) (lf 925741)) (node (lf 44535523106831) (lf 1130534357481406472) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167084) (lf 7231871349203642138632) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9346855575561) (lf 15033172035) (lf 1062977062656868432) (lf 9346855575561)) (node (lf 135801968418983) (lf 112163608428616) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 1130512368053829652) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041811574325428) (lf 7305739392490930634764) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 4093812749) (lf 864790095440904244) (lf 4093812749) (lf 4093812749)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1130522264866586662) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 1153030366190682132) (lf 3514795) (lf 3514795))) (node (node (lf 3825508361) (lf 138546787237955) (lf 3825508361) (lf 3825508361)) (node (lf 1646665) (lf 1008905279020646452) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 134150821412944) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 1153029267752779812) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 8781541981979301953572) (lf 90119)) (node (lf 860169) (lf 1080980466318344259) (lf 860169) (lf 860169)) (node (lf 48933703852103) (lf 1008906378532274230) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 1044953871208480856) (lf 7449927751) (lf 7449927751))) (node (node (lf 900799099506311300) (lf 3441023) (lf 9002902921859335503928) (lf 900799099506311300)) (node (lf 925713) (lf 105563719991326) (lf 925713) (lf 925713)) (node (lf 100948774286038799349235726) (lf 140754333794312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999))) (node (node (lf 139279) (lf 16912769148) (lf 1099008059235991632) (lf 139279)) (node (lf 9076653869361651925158) (lf 131954818023496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1062934734143586324) (lf 65426780905495) (lf 65426780905495)) (node (lf 974935) (lf 8707754992490189996044) (lf 974935) (lf 974935))) (node (node (lf 105014031999119) (lf 98966985949236) (lf 105014031999119) (lf 105014031999119)) (node (lf 516127) (lf 7527091331768779194412) (lf 516127) (lf 516127)) (node (lf 6376054863) (lf 1071947981182058534) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 9076861015148939018260) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3490135) (lf 1153040262869221412) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 105562780467216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502125765) (lf 1080973869248593992) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266164902) (lf 140754334580840) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489035) (lf 878307490117713936) (lf 9003083065844430651448) (lf 5167489035)) (node (lf 64325255864357) (lf 116559775957036) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 972862741059141644) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 8707745983091911983112) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 107212987547678) (lf 9076861061328427384936) (lf 79724123619464)) (node (lf 12886417590) (lf 138552693194836) (lf 12886417590) (lf 12886417590)) (node (lf 12691792317210438565960) (lf 85222218137622) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7852597337) (lf 6125057700878335901710) (lf 7852597337) (lf 7852597337))) (node (node (lf 1297089473536049168) (lf 107215269249088) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 140750441922748) (lf 94563771990060) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589668568) (lf 1130531062167699512) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408159) (lf 8560036930209727168534) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 9076626837863919976486) (lf 13221601413)) (node (lf 7449468943) (lf 7379472327789397770256) (lf 7449468943) (lf 7449468943)) (node (lf 5302231115) (lf 1135039055815114838) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 5239505895649074839560) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401546) (lf 1135014318145765392) (lf 8560262135479863541828) (lf 918828891648401546)) (node (lf 134702591025317) (lf 100067638165556) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089987672217763986) (lf 747682759824424974) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 140753663541484) (lf 1098953083654373384) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5704687637) (lf 107213927071788) (lf 5704687637) (lf 5704687637)) (node (lf 1466539) (lf 9297933719155262193694) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 891802896575283236) (lf 1810587) (lf 1810587)) (node (lf 1711436585126035516) (lf 1153022669206519822) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1026919682161262724) (lf 954873085252239432) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 7379562416274619760686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1062957274601717828) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 9076843001849941131286) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 1153049059096592422) (lf 11208302727)) (node (lf 4362461229) (lf 900799095546380304) (lf 4362461229) (lf 4362461229)) (node (lf 121509793800333) (lf 891797947497889800) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 6125057697579801018376) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96216999387271) (lf 13691805772) (lf 8707908146763358076998) (lf 96216999387271)) (node (lf 93696104730989123407757334) (lf 123157516910646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 1130538755930636302) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 8781289767206029213708) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488007) (lf 918841538044854318) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 1008893184392740894) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 140748495478820) (lf 6241820749) (lf 6241820749)) (node (lf 141304157569248) (lf 1153052356020912142) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 2617548809) (lf 1135019264605519939) (lf 2617548809) (lf 2617548809)) (node (lf 98531217821735768226848834) (lf 954858784286212142) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 1098987171132375110) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 828752496758816804) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 972867685371740196) (lf 1138821)) (node (lf 3154485291) (lf 131948912230467) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 9298113881832055013440) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1130534362850115672) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 116561319460899) (lf 1062950674377605176) (lf 1138699)) (node (lf 3691421747) (lf 116558836432926) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 1130484879725854732) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 7305739390291907379208) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140957193) (lf 774706001822973982) (lf 1108016358136594512) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 13690912844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 1098963531162615828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 1107962482066587660) (lf 7986667575) (lf 7986667575))) (node (node (lf 999903581552459918) (lf 1135006073083625524) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 864785692227010604) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 1107976778201088038) (lf 6375989279) (lf 6375989279)) (node (lf 3162383) (lf 1153056754470141972) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 9076843009546522525732) (lf 1409359877)) (node (lf 103915460010125) (lf 116557896908816) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125705) (lf 8855392030659290234956) (lf 119310502125705) (lf 119310502125705)) (node (lf 925801) (lf 1130537662727225452) (lf 925801) (lf 925801))) (node (node (lf 5167751181) (lf 89619861979152) (lf 7969885260326791331908) (lf 5167751181)) (node (lf 93091568025198314593337380) (lf 138550008840236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192721) (lf 1062934733606715404) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211049) (lf 1153029265873731592) (lf 7584211049) (lf 7584211049))) (node (node (lf 1204243) (lf 1080953531370700830) (lf 1153056760107286632) (lf 1204243)) (node (lf 516139) (lf 131956428636256) (lf 516139) (lf 516139)) (node (lf 15034163400) (lf 1062934734277804054) (lf 15034163400) (lf 15034163400)) (node (lf 1693418338862825560) (lf 738668409583337486) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1368227) (lf 105558888177728) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 1008900880974135340) (lf 581699) (lf 581699)) (node (lf 942181) (lf 1130534360702631992) (lf 942181) (lf 942181)) (node (lf 3211553) (lf 8560117995003019984918) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3195245) (lf 7969885243834116915238) (lf 1105927)) (node (lf 131403384971431) (lf 9297933711458680799248) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 698136016694919176) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 8707493781512778776584) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 11544059948) (lf 1153051260133146692) (lf 25840603766799)) (node (lf 6936804533563976614036) (lf 12080234548) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 882790748645785614) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 8707836055084459556872) (lf 7986913395) (lf 7986913395))) (node (node (lf 98966046916740) (lf 1008900885470511148) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056363) (lf 8855220868584682405918) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 972867689868099620) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 7969885230639977381902) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6912663591) (lf 1080973874818842696) (lf 6912663591) (lf 6912663591)) (node (lf 125908377215173) (lf 900815588220796974) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1130537660042870852) (lf 1925283) (lf 1925283)) (node (lf 3326257) (lf 7231871364596804927524) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 1153056755678101542) (lf 13355835527)) (node (lf 385041) (lf 7822338300747308433424) (lf 385041) (lf 385041)) (node (lf 1062962225558880396) (lf 972862740790706184) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823917) (lf 7969732104954111623176) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6420178585566483398790) (lf 14227767363) (lf 9076861042636729712710) (lf 6420178585566483398790)) (node (lf 135802102669491) (lf 112163071557696) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 1130493676355878932) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461493) (lf 7231862344203410636812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100065692762246) (lf 954858784151855150) (lf 100065692762246) (lf 100065692762246)) (node (lf 16980091061) (lf 7379481350381815316524) (lf 16980091061) (lf 16980091061)) (node (lf 761933) (lf 882796796832153638) (lf 761933) (lf 761933)) (node (lf 3162371) (lf 7305649324896429572116) (lf 3162371) (lf 3162371))) (node (node (lf 860199) (lf 5772001347) (lf 860199) (lf 860199)) (node (lf 98531217821735768159698950) (lf 8855446057362144362542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241445) (lf 138003205521488) (lf 15638241445) (lf 15638241445)) (node (lf 3162439) (lf 8781478931584518651940) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1098968476817162276) (lf 1138823)) (node (lf 11745452171) (lf 1135039058432458864) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 7822338331533634011208) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 1062977065811017832) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 878288798419763216) (lf 8560262128882793775160) (lf 9597722763)) (node (lf 16308936883) (lf 138549069316126) (lf 16308936883) (lf 16308936883)) (node (lf 44535523155985) (lf 1130494775330652172) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192058031) (lf 8707691939896383438856) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957261) (lf 878300893987373086) (lf 9003056061838852423768) (lf 5435957261)) (node (lf 466999) (lf 14227767374) (lf 466999) (lf 466999)) (node (lf 53332287348821) (lf 1130493676490096662) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805928259766) (lf 1153051256375050252) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 794655) (lf 1080963977066709046) (lf 794655) (lf 794655)) (node (lf 532543) (lf 900814489246040108) (lf 532543) (lf 532543)) (node (lf 6510288977) (lf 882806692436803640) (lf 6510288977) (lf 6510288977)) (node (lf 3326223) (lf 7305649325995941199894) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 9076870031144286797860) (lf 4630683653)) (node (lf 1062952877763674276) (lf 138548129792016) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 123151745466446) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 1099009161364930670) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835723) (lf 954870333050617872) (lf 9076689904751377694788) (lf 112711552835723)) (node (lf 101716973740197) (lf 109962840309806) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298454544) (lf 1098963530625744908) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194641) (lf 8707754990291166740488) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659219) (lf 810742501865848876) (lf 1153055660864077932) (lf 10134659219)) (node (lf 1548467) (lf 6641602572536254922782) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 1107970730551590934) (lf 778323) (lf 778323)) (node (lf 1693417238545760312) (lf 8781388847497343172622) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 3557138469) (lf 1135012670153392192) (lf 3557138469) (lf 3557138469)) (node (lf 1630403) (lf 7379508373079091216430) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 140754334187576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 891795194960723990) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1044926379995037734) (lf 1543626759)) (node (lf 131403384938639) (lf 8855220860888101011472) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 738675560167014408) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 639585919246123016) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863667727) (lf 12080930868) (lf 1071965570347958342) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 131953475846196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 85221681266702) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 8781695088973470040072) (lf 16443662515) (lf 16443662515))) (node (node (lf 116560313360516) (lf 1135014320024813612) (lf 116560313360516) (lf 116560313360516)) (node (lf 532541) (lf 819741999371829278) (lf 532541) (lf 532541)) (node (lf 2056395) (lf 1062939682415673380) (lf 2056395) (lf 2056395)) (node (lf 210014640652382) (lf 1044913185855504398) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 127005875364007) (lf 112155421147203) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 918829986730311726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 138001997496390) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473717) (lf 8560036937906308562980) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 8707746009480191049784) (lf 7305658333200028598407)) (node (lf 7583686673) (lf 79170609201168) (lf 7583686673) (lf 7583686673)) (node (lf 44535523139655) (lf 1062934733338279944) (lf 44535523139655) (lf 44535523139655)) (node (lf 130307497500845) (lf 9002749773083725561864) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206245908614) (lf 1597526) (lf 1044953867785797712) (lf 783713206245908614)) (node (lf 135802102669479) (lf 123158187999296) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 1130504671472320532) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980596) (lf 7231871351402665394188) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269907) (lf 1135002774548742190) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 783720898934194220) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 91269867634726) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 8707691946493453205524) (lf 3350935) (lf 3350935))) (node (node (lf 466981) (lf 131948912164931) (lf 466981) (lf 466981)) (node (lf 1035937878814244998) (lf 7527172400960118521908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 138004547862608) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 882795692287361060) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 8707836070477622345764) (lf 1204363)) (node (lf 3020251173) (lf 94567664025616) (lf 3020251173) (lf 3020251173)) (node (lf 57730333810761) (lf 1080973869248528456) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 1099005862830047336) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 810737552788455440) (lf 9003056044246666379320) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 105564659515436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192783) (lf 1130511268005314572) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957436268718) (lf 7305793433487435923464) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 663569) (lf 900806791725080606) (lf 9076897081329353392216) (lf 663569)) (node (lf 532537) (lf 16912449614) (lf 532537) (lf 532537)) (node (lf 5973401673) (lf 882790749182656534) (lf 5973401673) (lf 5973401673)) (node (lf 7986913337) (lf 6789077437138304417806) (lf 7986913337) (lf 7986913337))) (node (node (lf 532497) (lf 918839882200670272) (lf 532497) (lf 532497)) (node (lf 141300197728441) (lf 918828887755554860) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942040) (lf 101165472284728) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391773) (lf 8707601875600417259542) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 7231952430489609371686) (lf 11074084997)) (node (lf 1062952877763625100) (lf 711647911196475408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044945627757707400) (lf 8855446078252865290324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131957033582792) (lf 1130538762775740532) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112711552835717) (lf 1080953530431176720) (lf 1071964470836330564) (lf 112711552835717)) (node (lf 103916265447589) (lf 11677646894) (lf 103916265447589) (lf 103916265447589)) (node (lf 102158438002440724053245970) (lf 698140415144149006) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419363565) (lf 972852292208951304) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161207443) (lf 918828887084204067) (lf 14161207443) (lf 14161207443)) (node (lf 1564851) (lf 774706002561171486) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 828752501791981604) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 7969741115451901263886) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 918844280247222339) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943860034904130) (lf 819750794927980590) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 138001863278660) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 1044917583902015510) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3309935) (lf 9076770953051996094502) (lf 4764917767)) (node (lf 1071961176664260750) (lf 864770298527350800) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 828747552714588168) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 6789077433839769534472) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81605370723245044590043142) (lf 12885450816) (lf 8560262136579375169606) (lf 81605370723245044590043142)) (node (lf 65424633159703) (lf 112162400469046) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 1062934733740933134) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 9076861008551869251592) (lf 2007157) (lf 2007157))) (node (node (lf 10256777031044682629126) (lf 864786790463569966) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107765) (lf 8855301933377975222302) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 1098968479434702884) (lf 6510321749) (lf 6510321749)) (node (lf 141304224686305) (lf 8781623034677966864398) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1035927981061849222) (lf 112163272966220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 95663283617838) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 1062958374113345606) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 9076545771971115532324) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110510650499207) (lf 3539325) (lf 891813886658396216) (lf 110510650499207)) (node (lf 7583834157) (lf 94568603549726) (lf 7583834157) (lf 7583834157)) (node (lf 61028331806735) (lf 1130537656016338952) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 747672310303211528) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140973581) (lf 15033983072) (lf 1071984262045827152) (lf 1140973581)) (node (lf 105015642742935) (lf 13422411848) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 85222083919892) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 8560117989505461846028) (lf 2023543) (lf 2023543))) (node (node (lf 1279072875734794252) (lf 918833290969448500) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228309023) (lf 810742496161595436) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1044926383417786406) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 1044916484390387732) (lf 3383707) (lf 3383707))) (node (node (lf 7046897701) (lf 138551552344142) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453701) (lf 9298167918430513791028) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 138005084799056) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 891802891542118436) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p34313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb2941c06501110fe6310830d80d20fe2185c30b067e0c32062c03b02420312940c5eb0c7949fe4338792a4fb00340b5527b876e0fca93cc85d0f39468621c808a85b301bc1fb42d585b20cdc16a417180ea46820b6c171003205b218cc31924e949de0d68045038149d618f8ac88dfb15cc37cc5290b411a1637e85bd0df11a0634285bb0d0149ce2bb875f0b4949c643d87c390ca1f0a607c6e50dce303a937d26f163a125c589526f895a128c585526d8ed2169a935c5fb039149a604b80c0a4cf1a8c362418f86760cd42c9818ea4cb15dc3b441e187220e4c0f05263871e0c12930c5d30051497e09b816aa4bb17cc2348684a4b71ff443b8804a4b317cc8c85257823e041c0898ee4818b025c06252558e721daa38cc6d30df51c5638a85c50e31494e31181e0a4a3064c54a524d871646d2446c0f30426025c11e45a9834249322d3c5a90a7e169a3efc88d06661f8c3ef42e385c6493e44387d990da1f62926c1931525492e2dc869a8ea706843a952498b261682923c19f03262a1a922c0970185490e0bc80c28983130436e5241812e03c291fc2b9029d48f60d88213005137f638d8dfca477184c34c523987160e8291bc01b0bad447e30783eb875e0faa854d0a90e521c9c84d50a9a1521cb488f5235875e01841f6523385260d4a918c11b021a3c2a84bc71f0e3a425a917c04b02a148b60d7861f0bad48ae09f84c6a45310dc31b52278252022a912c61f00ce0772911c0892443022c53dc0630251296e1218a5494b329ec52d86e314b129ee37286e714f5487e26e9204a43b21c43c147c990ce1f2290dd1fd101548663f7886f0f0122064408883102d3a260f782071d11485e00c801f01e148566ff92138e36380a908c423081231a2907c21104b148366d982a51a21482e0a386e31a21482626b920790f2206e436881aa40b0ed421a91ed80820f7236cc5d70e761b642ad422d8be21afc3a5867b045a11a48f6867ca407184c31c47b383521ecc0dc5201819a092a435c8790e661de63bc886aa3ff0eb41e143e7875e0f9a8fec86f0fdd47ee2a3855908d947e60cf8af8a3ef019404251f5943a0654513514f84b21a7226fca31144a056c50e422da3ee1afc2f8874b0cfa19ec3b3859d045a156423680bd0466461c37a85290c7e022c26f8dc31be247e463944dfa3fa07ec6a5422d8e961afc3b3859d0b361da41b485f1045a11b42ab80f7230e453c8b9821123e908b61b485f1017a08cc231822d0daa1bd437b84df0ab60d148fd83a08dab1cec36a51fb85760d4c39d86f50a52022c31f91fb23fa07ec6a651fd8d72047c3188a6aa3f737cc63a8dc523f3047c20b8a28a3ef1afc2f8874b0cfa19ec3b4876706d215d48f685a1045a15342a780f7230e453c8b991f58dee0aec1a951f3875a177420a83c2a3e3133c59151ef84220d4a8f6c76906d203dc8c3914f22e6084437b82c704691b5636a855aa3d71bc43a840cb826e0542063c0c7001e032a8f4c579079211b28f3c7070ead47961b1865d0e8d06360ba818c8ea7067c57b43ab8afa1d4a0abc7390ea21d4c36985f10bad054e0a9801102ad0ea60d6803f0bf20b1c0e3408d87560cd41d4408b811a0034045477580161dd43b951e380e646c28f0d14510710f5e2f683d6a3bf06bc17a81dea3bb18640ef51db8c421b4c17c8716a3b30a6c1a951d7803e05aa8eac13702dd474e1da81ad009a00a28e8c2110469215e437885699c3338c670855aa39f17ec02683daa39b20dc3f551cb8da61c5a8e4c61723891ed609c83528eef1ddc3da40a182f202828e3c3b707e947161db83f6a3871874312825aa37b0edc8de5155849a0d4a403d155100d47063238698a37f200c43951bd8c4a0fda8ddc1af03c146e609e8168a36f172c37b51b58422097a8d9c57909dd46c631083fb876e0fea8d7c3b70c4a0fea8d6c1af0c4a07828d5c67508dd1e363f488670f1946a61b583a69007220c401485190ce21428d3c57508d9469639c8752a34721c43f351a18c4a077a40fc883103d1dee3bd8806a33f21d441d519d903e220c43948279082209a8cdc77910451ece3f588370f6546662be8472a32f0da48b7519582ea05e407851938dca0d7c3a251918c8e19f28c7c7d510da21e28c6c61b0d311f4e44088830fa5462e108825aa313185431b46418bd61bdc2e286368c7f18fc2dc8640a30f17142e58698a30b16e42dd8698a30716348a851818c361c4a8bfc6130c7d218e3bd8862a2bb0d848ae517d8eb245ee8a28872a2f322148bbc87522d145d62c686890ead45ce1b483a0a2d30d748b45171836206cc1a9516f842208ea8b6c44b0ab545ae39c83710cf21d528b4c5710dca1d123cfc8770f3d459e076818ea2cb0ee41dd855aa2c7146c25e84daa2c312f4286515f80e60fda8aec5710caa1d1a8adc29322b308441b68352a2af067c51447b7851e0b8a350c5710e891a7e43787b681ef1a7c2e186a081eb03d400b80f690871a242c687090ead1dc63b888430b6d455643288888f8b21943e251538b221d6a8a8c6890eb5453e1c58768a29b04dc014514b82ea063a43ac87710e9452603180f08f4b220c3d2514791161ea642087a8a28b220c440477f910222243bf877b10e6201c3a385350915450e1b383a08f430db411b477d8efa1e828a0c44908d544fe326834d0ab5) (ReplayFast.packedGroup 6 0x57e303848307d503563c0886f0f361e1c3f087f90f0621c43b983af07da057c1f485b501aa002a293cfe7040639b227bc03d0109029e05380fb0e3239b4041803b02263bca053c7191cda404405383f7876e185c21883f689e706bc0b843dd835e4772165c03d01050ace279854109ed05261cd827d15ea45cc554413583063cba053d0110e3239b41658fff0e3e10e421b900f1fee05240538083002228c427e929302dd029e80787191cda3ffc1d78f9900be13fc09a81ab0c1e0fb43f888710fce1dcc041802b007a00ec7b88ef30262133c00580a70781052680887191cda3ffc165871f086e3fdc21c900f02920acc9588fd30c1e01847798035075e149c19283dd05924b1480b83ed253e4a42293c06105f24a7480c8245254a40543f888710fce4a4480b901b0bd61b0490142b3a0221c647368fff05961c7c21b8ff702923bcc01a80810872403c1d78f9900be13fc09a860f07da1fc43fa887110ba1f9c3ce9291202e05ec7b882c9064a0b6c105c161025e053a09acfff201e3e6427f805f20221c6418883af1fa606bc30c81df05b60bdc80c92850fea082c38e885d0f82405c3ce886502c21f5c09a813105663dc41648ad282933ffc165871f086e3fdc21c900f02423cbc02d92cf1fa6183c12193011f321ef494e8325054205248ea8f708293016c1d78037099e4a4480b92a307da1fc43f787f310e221bc433879910521e4c0a485270012065c06c52a389fa406430a91caa53b183c0d582db05f2074c80c87bf253a4a923dec60f03563cbc02d87eb0fca20dc43787bd0fde074c95292a2a603016c1d784ff03060fb494487f30012219c3c980d8a59f3cbc8078fff1a9606bc30c91df03be3e6417884ff03060624548471fa5fe022401e83dda59e3dc21e1c3b507b90b2e7f382cb0bb20f0c21c8437201e3fdc2f0871f20254bce1f592cd81ba49fc3f9471f8e4a406c80c86c324810f0e31e861906010b2e7f382cb1f320f0c38f9300a483185431c471f8872403c0d78619259a077a1e1d301035e18640ef863d060617ac80c871f202d0b2e16583019fa607ac7f342fd868e0962165cfff00be49047798fe7075e06bc30c92f703be07747fb82db078610e480784ff25e63dc401e80831ffe0ebc97b8ff705b6017c21c900f09fe4bcc7b8803d1de600d409483af05b6017c27f92f31ee235346a5824d04ae4054303830107da0bf43f887f510e221743f3879d078a4a440b084c9202e04bc16581548f9b18e42eb82190d2a097a1e1d2f71fee00d430c81af03ba09041d7863f0c7a1a942f4901308ae0f0c3f588370f9a08941cd828aa4833f9c920930183d63f4a920cfe7035e18640ef92ff0872403c9208f99259b0c0c96652419ffe4bfc21c900f0c3206bc0ee824103be0e3c16d92f71fee3f9c1d7805f09fe4bcc7b8930109fe017c1d7872b202e406c2f586390d4a1b0c3609013202a181c32283ed0fee1fd441b885d10be1e74349816309060604920530182b23f9c6a581211e5e06241cd8183150e0c7439583a115060b2c80b52ff8076022297ec33904b14bee21c92f98c7a16f438852f78c324bd621b92dca5e700dc2678131078a05843f292f190de1e6a38cc1190e314b961da804725c94bbe16484e90df54bb6322865ea5d70b240a9430186024062974c5c70b9200a2973c2ed06a54a6694c87f6a5cb11a41ed446788ce11842ad52d989aa405a38cd0110e324b4c2ec81af0c32077c31c863d05b64b6480c82031fce477c7cc92e51fee178495dd2bb20254b962198429201e4af47ff52d98c324b62970c05525490c063928fe685fb0bf41808352a59f05ec77947198e32404295ec60b259d1c6638c92bd25af186496952d190e221142db529b835e077a38cd2d325a24b5c38c901925be3fdc8078617202606bc0ef92cd05b63f9c8ef8f990a024a6a38cd2df1fee00cc80792e11fa6014c0f88fe725b61c62971c78300f94b8630b92d9835e4b640ef52df8c2e10a496ec5ed0c794a6e02883ad006601f43c1878110e221bc3f3879b25220f0c1e28161202e115c26484cf025e3bcc7b8804325354b6617b92d8a5b7487403e52d984063f9a96bd2b525a14b563fb8693106e217a968cfff04063f9c96892d383da3f4a967c055075e13fc96783eca5a301541d781af0c32477c0ef8f9905b60bdc80c92850a0e4b3e3f787f510de21743c0879d00fa00140b052bd8bd24af2966c72520314b2e1228692a5930bdc0ef52c7875a00cc1e252c589fe47547cc52c38d7a184c34e52c18d7a4702955c3b525554afe35e869ca57b18e495dc6c320351c661d68033078a4a442678719202e0b247b852b984320d4a90ed21d0fcd1c6601983c52522132480b85eb0e314ade30b83faa56b185c1db842d07ed4ace3698710a557012c95552b18c32477a957c3030e294ab60158033005e3dc47fb84e7076a17b4955c43307b94aa680a86c120354a9e3608638a54b0ebc30584fd07d94a8e16d871520314a86006801d0bee13941ee529fa3461fc294ec7e10ff14a6e1648154a53320dc3de52978a9611aa94ac5cb0d354a4e17c9018a5230eb42f284cd078949069208f2ea3db0edc21591eca51f01d48de528d8da617dc2eb5287875a017c2018507250a4a1c0b0528b8bee13949025289875e0fb40af9287a4f21fd2942c60b0a0e)) (q (ReplayFast.packedGroup 6 0x21743d8480f90ce203a3c5c8710f150a464378290801721bc0054611909618422dbc8490b6d20be42385b68a7b20d429e482d905e14f2415c8310a792056415853c8fa320cc29e476f905a14f225fc815097d0a463e8829080171dbc005516b8b9619f288fc60f00c211f41f550198c3a49ea0afc05b02bd405e20792e085b30edc16c41e1835e0782807c1ad24d53ffe0d7922489831cec2604ff7877648aa7f3c061223d0eae39c83aa9fa70e2c8b943d7876a0f5a0a0c17702811b7639d86dc843706c410d41dd835e07720edc1af03b507260d681c8838f06b40e341c3835a070a0e2c1ad038907660d781d887b30ed41ec43df876a0f7a326c73d0c991d4639c87508e9f1ce43a7474d8e721d3214fc1b3053d131e1dd84c6838306b40e0418b82ea062a0c8c175032106260ba81888eab1ce43aa46a186ca1a821edc3b507b53cbe31087929a9b01c49584d4b80ea46b23f5c3b5239d0c0e2be916a847f016c0308f26826b0d1c1a08306814f029c7ff813500c23f4c0d7805b1e5e1fac11f80651a96353418192931fce0bd40ec80e904a609348dc83531f330c941b383269ee300a42e381dc87eb06bc0b680e903b10c0e0538fff026a01847e987eb047e0194041801102de0bd41818fe6814f1fac11f8065076e029c807842f07e93bce0c080de9cdb16b434940a7847e029c39687210e4e3f9c80c91db202d08fe3f58f7100ce3e6411f805f1ffe18948e280a71de63f9c3f58f99047e017c7ff842f254508fe7798e6c847308e419c823e9de73fdc3f58ef3201e3dc40338f9900be4aec7ff4ff78fd63bcc7fb900ea577189421791c49de71fac7b8884f1de51e763ce885d0f294ad621591c48fbb01a41fd43338a7a0ccc3ee8832a55b10bc943c069238d39b69438e6ca557007c06052878fd63fde09a80a7250e3fda954c61d23894a1e217806923790fe61db83f886070c0c053515b8be64b9280ac38f22b51f7642087dc83bf019c0d792250c3e093c12a81de826b1fac0538135201e1cb43908fe72032213c7fbc1ef1fa5213e0338858826b04d47b847bf8fc21efa09ac7eb026a00f47ff80a700ce40547cc884f1fce21643b99019086a1c6c7fb901709d20b24192815505b604bc9435015814e40547f383038e4640643118302a53b112c23841df83be4a261758352826b04d47b8cf711fa5457e30d87109ee307bc05347bd808210d49414135a53a029c3f5806710b240648af87eb00ce3ffc053813507fa100c3de41358fd64a740338859203206bc7b880a71ffe18046a68d4b0e36405c9458ff7202a3e64098850725124a1c16d81d9064a0c9c1b382bb07160d4c1268134a02b029c3f5806710b2406438d9017035e3ffc6a68d4b05ea07640ef8325064e187c1b382bb071640541a9824d1e5e120c3848ae0a5471cb4807529f8106003c079529d9fce4a4e10280a6a4a706bc0f08188a3bb0bdc19351cb835e0bdc31181daa2bf1c848074859835e216240cc877103139b6736900e8dab1b54915855aa03701d48d743c5875a0f12808c36f06a50c0e1819010a02701c40d7830324a54046053872920213bce77980a6a023472c80b4e6d9cda029a0b8c1af02e13bce39090189cdb1cb47f3486189ce14b2411c53d104621b4417417185ea05c242dc06f07f5216631192c88fd71fac736484f814e1ca439190172032211636988298c461c423f7c04b01951fae10380a68fcf04c40b047c180e64ad2270c4e10ab51e4e1db915e87e716dc42c887110890c362bc84f08573185c1db830c814f029c80882b90c2e0edc1fe83f285730ae40278fff075e40443c98e6d00ca019c0318f991fa63cbc0d5860f0fce184c30a901520320924241850705be1f023f3c7931cda40440538fff25ea3fdc200900f234203ec1fe863d0bd2404c31f82b900c63cbc0338fd300ca3e6402792a90fb7090c30781ab075e120c3ed885b10c2219c3f087f30f761e5c1f781d302b6037a3edc4830c8a1aac3494793a0224b5c3c98ffe8faf21c442747c183a64a641f742b985723ffa3decff70f730104044478f90de1e3a3ccc86710b50ae61d780a707fa40443cc863f0ee602243528f71008200ec7fb8ef3057217fc30c86130c2a3f4c80a901903560914030870903a61ee4438884f25761e6e11285e108ae4bb215cc0a707fa404431f86a50c7a17642f49013044a115c15c87eb106e214c32f864525511e668088e6d25ae39b43c9d011014e0ff420292dd1fed1dce01e80888a4f17b429342b98bda3fdc2ec82b9006e0f1a004c00902b91c7e1fe863c8a4f139c95540d591061f6c19940a7814e03540348e6d00ea4b4a06ac0a720223ffc06a80671fa6018c79782430c1e01947cc81070a4e4c0480745279e5e3e640c182431a9610e4180ca890a4e2ada06ad011014e03547e981ed1cd90ae62f685eb25b23fda06ace6d00e23e643b9900f00da3cbc18086191ffe013c00d810309fe35346a5871f01aa000c7b88793064a0c9c0ed82b905820e2c1208353049e405424192cd02bd1e4e16d82f7257a40623b9c301255a01b479780711f3218647ff804f0036040c38fc3af1a9a352c03e87870fc21fe4942815f2032405417b8325064e076c1b3838b049e0d4c14b87168a4f0e4c0c440d5805e04c406a807c8603149c03383008e3317a432386bd0cfd) (ReplayFast.packedGroup 6 0x3e447ef8fdd00ae060c1fc80df048e3f6a09bc301014e183421c84312616400412181371f2e4a340c1900710c24cfc2d3818b200a1b0435b8a94826f0c0430684390862029c21b810900ca3fd480080a726160ff48f59007267e401422886b70bc212e440691a3077e146c2678b29026e3dba8f5c0a726164b647fa9001014e4c2c7b784cf16362c5c2b986fd0a9213ba430ca93265e2b023ddd18524051836180860d259e10bc99e460d80b2029c084830107fa14543069315087621842cb81ef25ca090c06f87950f1e1ec440581a7050a12da306d319259e0164053810906020ff4430859703de090c306816d064e0e348a585931635183605382db05f240bc306871d03a640b481887bb101e12dc8f5822d247d21b60c0886d03a54cfe30992c0a67b07bc80e533b8306037a912d2251e754ce6264803707894cde26485950a553e8e7d18fa490c301a4430532d9fae4cb47ea530da61a400a8f9c45123e54cd696484b2a6673f442178fd4a44f4ccc2179226a66740042158ff890c311fc43083fb0e42188430e9036a65b1cb47e653158a2a0c04053842b20063e5c39087270306402c80483f9200e4cb2981c4cf07814be62648150a5b304dc58d52d38bd218e2951c4ff14ed4a4e40784b8a51b14540538f9703064cb27d1cfa107f23e8a92fc06524bd0bb6176816ea4a711fc1fd861d20410b2616484eca45718741fd5227886a3fd28edc51d14613e467c88fd50e421c9c7ef91db1fb948961fc8f38a43715d4235502988fe0fec30e8fda90c311fc1fd861d20550c0643083009027486c25946d382960502301c03524550fe6369915e86030fe496c80a710260ae41808f2d0c06220c78e8b030c26141c97c8f3a8c070fe457f430186020fe430180a69deb17941e2430190260ae47e892d907f23e5c6a381830601204e4098f2710ef07bc7994813814e0fe494392cf0c0711f457f430195120c040c481cd07222b721fcc0a70c060fe47938067237a1ee496943f9a5b2180c78e8813014e01741fc82b91e5a4b4c30785ed10de113404580fb10ba14bc31f92f51e76165435286130a0e220c1f7921b09690fe69498f33251a0fe49458f3b0e363ce2301c60310c3019c91380888fb70cd41874603811603ec301928710264b64053852f0b2a062c3ed8861014e11f43cb486f8082219e2f683da90c3016c23e863f0d4a4c547c880410bda4bd430783db10ba184c2268fa51f4212d4124880b0d3e47f40e9870f07dd1f6e40986030a5e4b640c59287014e3e5c3cb9007239e40323cbc18315191c5e35b87968c074a1c05392d9102621dc95193030c0611f431890028db7152c2d246038306022c07d8ef50c06015c912928b0e2e21bc8ad92cf048607bc06f902924fe1f6c3f987bb20560fbc0e9850705b61b6c8174717a44a21840bd88668db7186c7cc832510c21c5c36d82d68c07180c30790029deb3f442048fd690df3bd42048ef09027029c437881324a63cc415c84071e5921be437933180824c26033808890bb185431e4813814e4b64943885d011603ec43780410bda0f6c22693090252456c99884071faa407c3ed881320414cc60c18057014e3f44985900504861adc3cb90071027184c31e479781be12d43cb8812a65f0e4c0c4532da6162c6c0c58a8ca65706241c8839303b14ca61c68188a64f141c81253259f3613f47d2409b8136030a991c61525f14c865ef815b177d4c7e0338086a63b1854959531b8532050298cc8771fd607bc7e64c1789aa305a98bc5ab23fd4c567cb83ff1f2930762a8846c96c330740c58b60a62715d423693118a961682987c4ff0a02402a964c80f0fd121be437806923924b247fc84152039062e2c9818aa61b1cb47f2530b8b2e4002803c47f08fa401a8dcd1b91fe61c847f553099f36101c7cb530788960282982cd471a92156a981cf9d08123e5a972c1831f394b860c18f90a5bb060c7c952d9a506489e01d9226a5af47fc2d583eaa5a73cb41ff8f2aa59f400c0f78fd0a44b489480184151fe94b2620f84131ff54ac635292b0a58b147458152bda4d63f9a95dc60107d54ac640784b6a5473fac2048fe4a5273ccc2048f2ca51b3ccc20a8f2aa50b180435c83eb24d7486c25b52539e62107c799523f8d721ac4815522b88a647ca912c40907fe3fea8dcc725237147ae35c86b72051479e8b9863ea39f1b0431f51b98e5a40ba8d6d18722bd45ce3b2808c826f04dc92f816f22cf0e4489fc5932295425e30991c0910711f423d8f3690bb21748008409203921de10281eb1fad21c630f81dc90df21bc80083ff1ff121be20984071fe921b616d816c90cf3dcc2048f6e90cb2bdc0ca8a9290bb107c20390028dab459436a43f580e20fd2425c06323891f6e02c87da909305d4929422d8c8e08b2423c73d227d1e6e355879a90830ed4946483f875e4a1218cc395063120de09c923e906b1c6c84b48338e7247aa418c58923cd06e60d481b8877f0eb41df43c1875a0f021e3c3ad078d074e0d581d287db0ebc1f647e38726459a1f4c3af07d10fbe1d783ee8f571f8c3d547a38fc61e8a3e8c8410fa12006420883e8fc3210440047cf8fc21f3a3cbc7e10f2d1e1e3f087868fef20dc3fb461190ca18423ffc8650ffd1f5643687d48edf21dc3b747fd90ee1ff240ac883102912fe42e84be8f63))) (q (q (ReplayFast.packedGroup 6 0x3cec283871b1e723cf416181df1027220c58c479d800a0c0421c82051e651e5600287f91e5a036c0338301014e4abc79d87951e6210e4799879d0c3e4a6c17a87231e511e760028301014e036c3fc8f2d0f2a3cc421c8f33086a3cac2ee92af1e76019c1fe8f3711061ab43918f2905ea475478d80371ed91e569578f3b07fa1e547998d4d0e4a3ca23cad2af1e7613f42cb860b00ce1e5430f929b05ea081479447959e6e220c356926b07cd1c5e27f8f928e1709047ff43a387120e8a321c03508a612de259880d1016468c8fe92d687d3016c0af8247259905c628e8b1882c7188c0ee40df8432175a002c0db000a213c0b8805b014e11f418083fd02c610e46a680df0fe60fac1f4870b264a13fc81240df80ce18640ee82411a9a042493f880f096e3e4406f4163814e036c002884f02e2016c23e806706020ff40b184350c86187c7ff929b04820bd438b83eb07d21804385902e8e2f042402d847d0fe21fcc8d1927f10da03747ce8f9500064a142ee93370789190e053810900b611f4430903702be091c3f9927f0c8621b47d2464385ea07640b682411de5058e0538109000a05c402d847d01b60c041fe8163203a18041f587f324fe12dc12082471ffe408225bc86d01be3e6c0c082f502d9058e053810901b60014427817100b611f418083fd0b2e4a146aa8d53205e211438e81df205a0b0c818412f8306141c5b14005814e05c423e80db00ce0c041fe8109000a10e430c843703ba4a6c120838f05b6190c37f92af265604bc343933f02c63fe47cd901f10da114435b878f101612ca0b1c10900b611f42cb81631fc63fb496e84510e2d058e02d872b1f46060c27f886d0f3a058a097c241014e11f412f8339074204bc7f48f9b0736060c5ae412f821211f42cb84b7025e17a43f992b10c71190e18083fd01b605c40028439086e1864053810900b611f4321933f0f2a3fe4812901f0c16114435b881307d51e5699f85970f2a3fcc7f18fed254a114435b92930fe51e563958725207240f42f592a68c870c0406d8171000a10e40338619253607741c780a70212016c23e825f06720e843218fe9204a0e6c3838c0a8c870ff42cb86431fe63fbc95286b124d5190e1cd8af0896f042423e8597025e1fcc93f880f10da12dc7d086a91f3d04be02d815f07d213fc7d04005814e04240b8805b08fa036c033830107fa190c21a88491ff63cd48178623255e077494d8f9d25ca090416d80df0f221e5493f91a324f21fcc0ae83eb025e001409885ab1ee60f1401e92f89e6b029c0b8886188fa2102424c30101b6019c0b880a707fa212423e805b0c020fac3f9927f0212188c95781dd0482037c10292dc909311f41028ff310831c1c58c4643814e042423e83fd0c8646e42cb8623255e077412088411fd60e6c42448418c021cb49808f928c87016c053847d07c206bc1fe843b1fd2407439187290c021ae4812902307d6188c42083f90fe6190c8108799048e1a4a424cf9d25ca21b40d387b10f29211623e902b247e49ac0af47978b8619ea0b8c0db00ce0c0479a922710c205c46a38d49108a213c805871b201240343cb929b05ea3e5c4248f6f03be0b0e161839f06513dbe0c180a7200e1c1c5b147979e6a0c04913886102e2036c05383fd0bba2114427900b0e3640241de862908761ae408580670b8a16e430f92ef200e3dbc01b8f6d1f2e4cac3cb4f6d80ce0bd40ec816f02da0c9c1c5801f0022452c92680830b2604a429580c90992113499a83c4908b3f943918729201621148044171814e1ae408580db00ce0c041fe842f0c4a494c7b68fe902e2213c7cd84f303ba409417882410e3621b481190270f1e202c259844d08a2407c11685f10e96097c10c82110d053db63918729204a4acc8114f3581b63db43fc90031e6a3f3c7f24f358c32019c6a6884f1e693f3e395872520124c748054f6d81b618a43fc930d0e42213c8054f359f2e21240c1930f152121de9878f9690db015c99d486190c2400c21c900090c310bc218901c8ff3036c09bc067235d036e053811f01b63c9c18081371e6210e443b43bf8a3a2caa09bc0a706020ff406d8f27026e3cb43fc860f047e165c95e888310c23ccc21b8f2b267e3cd422885e10972203440591a323fa0efc28d83ec90c31c8439392248ff31ae435b86b11e663cd499f8f36826f10c443b40db826e016c053847d06020ff408487f901b63f5c21c84371faa3f3c2cb8861096e203440591a323fa0fac0af83e90b563f6c28d933f077e11447ec4861814e1adc3588fd9267e3f6a06dc05b08fa0ff430086b907d61fc43f991a324fe203c25b85950b2e3f5421a8fcf0bba14ac26483c5000600dc06d8f6d0302497c97047f9814e042409b805b08fa0c041fe860f223e1fcc3fc927f0f7e21b421c824301be21847e881831f353f4602d911f0ff21efc307824308fa1fcc93f886101be203c7c8cf910b2e12da7c8c6b70d623e440c1933f1f3d3e460c18fa090db0c041fe8137014e447c3fc87bf0fe649fc307810900b611f412180df10c207bc972486190da037a3c6d2c90c0518362f08091006a0894058878d23fd0166121810b00b2024401a845301ba1e443c7878b101602c413e84b2826f0c041fe80a7021204dc7e893330b2e10bc218806920523f5c35c84b710161e3c99687210e4e) (ReplayFast.packedGroup 6 0x3e1e36b829e9ee717bc9014cc58bf601346624f6f80e2477a7b6c019029d3d8e02485f9059a071a79ecb1d09262cba79dc8210a110f6602383d89e7317ec02683de9e6f00bc23a91270d8244e279ac04d07853cb622e87ff10553cae2f78f29858a071a78dc5e723fd3c56224864c9de70a4c1844e338bda1e26219863c8603185c2149280805f44c40048edf005e11d4893878906023c540228058860311d4893802b001a002476f81ed040607e4087906b214a40d46a6804d00923f248668f8700a201f43c191a32212002476f81b9060243ba718c617085a18f2180d1c9221210b4229830122391e263c490350bde0ff40048edf03da41ac422c6190c791e2600481f91dbd11d600482071dbd0b0631281dc8373181c02a802d08f604440afc00b07d500be0048edf005e01660fc903480af0a840dc402f80123b7c02b90a5005e07b483540578012080c76f402fa26244240048edf1c6638c408e8207224e17bc77981c7009e01d403682c521de3d8c7c3840b005e057c005d21900f900267198e3100122114852800b0076015c21c912703f607bc81a906b045e077c02c422f857e08ba02cc00900ae10bc877800b007610e489381ef20d6019c04181211ec6442423e86b90d8a2c7202bc00b00760224034806700c643bc8358f632212090c0f181ef08fa40d489385ef0c7a0714309822904ba2aea005d1090012002c02084352445002e78a811705823f2486683ad006a114c23a8f1b1ec6024402b800b00d2019c877906b07fe11f402c400b85823f2478a877301123e1c01f8131206a06a4110800b0f1202c278dc063011200fc796903488eb00241fe842f087243bc893805f0d7207bc25b847520d50b0678a8845214a002403287bd219a3c6c1fe842f087243bc8849127022e114c30186b90fd2203c0f784b320d611ec23e82f522620b047b14f1b9e2a01943b98f1a908b21147198e3103ee07ac81a8f2920d5212601f8086908b0814893463b80c613ce090808489c710e401f928288eb019c23d847d2262082c7b140d98bf2071a004ce331c6244740049035007e0364034863b224e138c83584f308ea18940ee9015109111d631d9127001240d401f911d08ea071a271c63b09c6449a3fcc61d0d891e761b6916e8c770fdc06c44e1817a11ba06cc0d921de44747958e311c66002481a8f2920d600fc2f781c709c218ec7b18121108a3c5400487f9206918ee8848e311c66002481a8f2920d617bc3ce90ef09c203ec88e847d0b2e4af435286b10c76184c8984f29807e019c7794b618bde07123cec79d221121260e284758bf211d23fcc2c51e351e76877879d09c201fc0049035007e38cc718843b1de617bc83581c70ff221160f590a48ff31e7486684e107fa002481a911d07520b1489a8f870bca00dc78e87e523fa447c7b181211e511e7621b80d9a24e002481a911d0e4e44d439683a92149002600480d9086e1e7206cd11d09c221148848009024206d411c8f150442212406c87f89093018c21592a92392442489886b1224e1b1420f8b98908b21143fcc7f91f9121167b1800909c203ec88e80572212165c79a8849224e3cdc5b0840710892d862cb818302b22d8279bc47d1089212627080fb00123d8c02b9109223a165c79a818302b2107c5cb90ef00d22d8423f88489e6b0ff4215843721de449c5cbc47d2509036688e90ef09fe101c5cb40098ff23f2486681e320d6019c0fd91270c324a6c16d81dd048207dc85280390bce138488480091ec604847964009a23a104c27080fb030600243f28f1d078a4a447c384c925d644d2004c0570f1e4bc400480d89e6315242d04f2da19a06d478a823908de204e11084531545138640984e09e57101c8844f2982f63c5278ec4cf0789204e3fc9035007e21b23fcc1fb03c607dc893906b1a9a42923cec1fb224d13862708f1500761e7487780690ff2204c893422f845e07023fcc79d21de01a427187f896c7124c516479d96c644747e48f630f3a44225b1c4e11e2a00ec523c0630105138688e8b631ec613845234a71807e08e2523c0630146021c020803f219a40d411c822114e2044c5234a7188264422270cb631ec6018c051811309c243bc2158431219a449c884846f0d72114c53986c503de082c83544e1a23a3f2408984ff14e213848934a71814610dc866910908de114c53844e1840a07ec2704f1b82f63e1a779c6190bde331694d81dd038e40540e24b63811603fc7e4911d16c643bc27f8a30981717ec0e34b63814610ac866910908de114c5154b5d86d20e841a0823a90e317ec0e2486d80ca020a430c03f038121269549130908b0ae487748138862021a1fbc06907ed1fe68d7906a8f3b042423e92a28f2b010421b808689c744740f481f309c340d485283a908eb1c9c89a446f88de150c23a4301806e4c0a161c6750d890b0612b861f2375082e12b887082934c9427f932681b7138c2704005800a047c0534005800a036c18083fd014e1fe479687951e3a017c1618f3109fe05244278f3b107e1fd493c8813198a330c033861f03be4a6c16d87e71e3600f4160820a829300143fc8f2d0f2a3c741618f3109fe029c06d88131e52019c30f81dd04aa0814799879d02922caa3cec6c11e790b0e053830101b600143fc8f2d0f2a3c746628cc308723ccc3ce8f29109e)) (q (ReplayFast.packedGroup 6 0x4e8465993a982f6342a9d3cd871c364e9630c81dca743151c2ac817902ee474c23983db007e0cec1a6823b2742312c0f68c9503ba18641038caaa74308949d093a388ae2dc65b8869117354e8663181ed1ade077430c82071b854e7e2118dbc9ee306bc7b8538da73e4e34657539f844208946ab539da73a091c1218d86a73b15642a785470aaa331c1228ce0a73705e40ba80f8a72305dc0bc939a87b74e4419d834d047605dc0bc83db044608949cd8c9087b74e4419d834d047615642a383db08e64e3c9cc539b838a06b42df8028a73305dc0bc8941128600a29c7d38f08aa114464e538f9946115c6de43db86760d3411d938f02ee05e48e983db272f4e4c21b9395a72a078c0fc8c5aa72b34ec0f68c56a7274e4c0fd81ef1a754e4e6a981e31afd0f6e0bc8177076a00a42e085590a8e0f6a9c8c33b069a08ec9c7817702f2360c9c88029035a4e4a1edc47107b54e4619d834d04764e3c6c193912727078c6ab53918b7e07129c7c55902ee151c0bc81af00520ed42df8473271e32bc9c881c51aad4e461da8dc70442250c2298df4a71f151c2ac83b508e64e3c2a38559076a11cc1118943272232742288ca2a7230ed49c8538f8b7e0ed49c7822512864e4622b84551b794e3e0e28c90a71b088c64848338af60dbc419538b8c4a01d466241c3858e070a9c4c69723894e1e331866d0bad4e162f985f109d94e0e2c285650edd4e061da83b908d54dfe2b09344a6fb1bac37785d6a56f110c95b843c904b1dec412537b8722059c0c453798342065c51e5377a1763b0420290d2a6eb149428f8b28a69f23240ce88faa3730ffc20b8e8ea197105c20a8eda9d5f4314757842321952c0658091b8a31f15b47d28748856b0e1c9a74261a31e0ad212ec261068209728f2c561244e47929b9c67108d54cbe2c5932ea6e312f440a536f8dfe0c1a9b6c13504b54dae3839342a6d3208443a90cca6cf1c1c25e84470ace40b43ac53538aee4d4a9b2c5f903894d8e2b1919285631ba4158536186d646929afc36b0ec60e9a9a8c591070e1c3c9a851bd80da0762895c62f22553cbe79791bd060d4d069a08878a2a70e1c8a9487f86c23fe437487a310fe1d229a9c763234948fe2b687468fbf1c2414787df0eb12c069a98a89160248fc550935f1612457443991450b1e2bfa9afc36b0ec6408c1358ab6a6a72c1c544923f22e60c443b285a70a2a4d4c1b5836715962c0c584935d8dca4d6e383935990d61a829abc733206e1d629a9ca8920460e9c1c4935315b94d56927875ca6a716441c38aff16062adc38480d70d224d460ad875d269f451c0c2534d8bea070a151c2a302fd4d2e0e185f90bea1d523a4c65d0ada1d229a4d14523054d1e2b691e4843f0cc410f82aea68b111c22e5343897a146c28653419036136a99dc66f0ccb19942eb533786f64b762c492dca66b0dec3ac4b0196022a22999c58520112c06580819515d9220625e851b0e0e136c4408758a65f0e1c96e517d8b160e1c383917d219949ae1b8926aa65715d42d0515181724caa2c7c58f070e4542996c68b0eb54cae0598028a64f02f433c9294a64b152c23853158be60f0a987c591201111663f08458a61b493c3ac530b817a04b2981c62f0e694b361af92cca4d715dc935530180da097a97cd2d10fe14bbe3848759206e1cc2975c4c302814b960ea80e704b120763d1881ca4d71d7c93552e18ebe169a96ec7070eb14b662c780d703094b5e11a92cf8bea071a966c2b10faa4af643c8744a5630d942b8864f0e8d4aa61b4902285c307341704c018e0e1c2460052a7888e122a94ad31108e14a4e2b6865325230d943a352858c5e1cc2929c06d00512c0691f9253160e0da41c38591032628a4580902304e22ada580d2850ec62c241b285710eb6221443a91690d421d1c56586e30c9e194c5808afd0ae602f42388129025a1e74225928d80c603e2942c68915fd494e929923ea4d719cc8d2525386d21d941d3838915ba1c240b687151606056c7e552258dc6489291fc1971609489e43e88010b31489638490392011488e094812d046a018c7e852198cea47ae05e823aa3bf15a48c951b995da065454450258e1e0a3c8124ff386d6408a404c3931fe51eae310927a8a0b035c2c7869109162014404877b0ede1eac44481850a0a1d728a6c8070909450e2c68447224d44e6327845ca26b1a443ad4f8d828e3e32898c88510ea464a893c75b100e122a88fc2d7223b0d1c11b5109814605fa877c5690dc61d12866c6e30d414296403875ca0d745ec3a250398e6640de3bc8886a06b12f43ae902d8fa2222a814c81b09ad40963ef875ca0470e2c1d350218a3e439280fc38b04bd40463878758a01b1634804c3810e121d62803c54909d93fe61ad8567015e3fd60a3817e9fe703a489f4fef81d2097a7efc61903b53f663bc88789fa300fc0444827904e222a3f0c7e110f93f3e2fc81c29f9321e43bc87369ebb3d740c18fc29f4b21ec3ff845c9f470e2419091429f430e1c0c2875902b21bfc1844f9f8bde070a7cdcbab015e30aa7cbc073238d3e565168a2101ae28727c9c5ef1f2300fc0e24f3780d6453279ac6fb0dea0a4c8084f2b80de4aa277ac5ef0c713b7e26a8ef4841701b410544758b8a4a5202cc5fb1e6900be0248f2a801311d48938f3700123b7c0178f7300b1) (q (ReplayFast.packedGroup 6 0x82c23d8dac80a300b49da802b273e025405285e90ab205dc2a38179043a088402887830f021e148d191fd101e080c02991d308da1c640bc817723a64e4402481610d6212cc23d8d9b1b7233ec0e18edf1bcd05866e581451b5a3b7c0e18e3680a715642a785470aaa4c1469f8055272a353442c8d15107e358a028d39f012a02940b0805500a601446b98d231a9a05f61018d9a82c300b49da807c828b356c6d6802f1a1502962ac81770a8e05e46558c731be2376c01693b508160ebc02a816102fa08846a981ad23a611b421f8dc31376270405280290092340c97191a30eea05141e0417d995631cc6f88ddb276a058402a840b005a15640bb854702f207e46a981ad23a611b421f8dc31726270401480490376340c5fb814700fa48741e0416182ee05e42298dc323a605760fc8d52812b46bc537409380a204c403e87830f021e148d1878b25e21f248ff83c1016205840ae828b0b5e16c426984cb028e0254049817d0b160de41488332a78f314c31c4c6f846a1a02629c6c3190929be5378c5b18d6312c9e3802b0bd215641a681770686151c2aa817903d64e5462f91d3005e38c42368c6318a613bc6378453099e4cfc12d8c7b048a2f62537c02b278e17a42ac81770a8e15540bc93b503da080c9ca8c951aee35ac8e9802f1c6211b46b784ef19e235ec22984cf025a29ba9e4cd771ade34ec229822117254f1e9cf93c598e607b46bf4da5840636929e1c25b27354f06016803319394efe30c8638a77b0cec1a183a0a36f46dc33e53b1806200b4648539fa76205dc0bc93bd23a64efc20e939ea77f31ac20a8c62a77b081c9d653b1840e4ec29ddc43f16014ee60578aaca76b04740878ca2a7634ed463d86af2762318c6258c6b0c06114c08b87e9101e12cc23f8c4f276f04b48ca43e9812203fc24183e8a76b00ac3238c850d7e07bc62d861f0d314ece02d92f2a76305dc0bc91d3275b07ec62b53a98c8e48b29d3c175274723340ca88e0859305dc2a3855502a20b240a753a185ee1c4a9c7c1bb046949860bb81790ba24982974c17702f24ba29c6c34d068605e40ba86130c32096c07c53898b861a0a6c5c02b19f317a431e43db82ee05d40b543018bf2070a015c3db005632bc180884718ed24fe08b84531491211e01e817b1a0d0c06015833b069a08ec1ed8013002a0c043e6c2071c2d0c060fc8d570bde15641a6834303da080c6c18da90c32077418085d70c9a082c3e647cf83f231da306c09101fe02c2015c33b069a08ec1ed802b0c1a1f3c11285590a8e24fc2388c6b08aa045c4234cb787fe319a49fc7cf008200f449f8c8d82f633e249fc5470ab20104239803d007e089422b817b19da33fc35b8117174229240408b9303c60ffc6788cfb0c3e4e240ee47cf8ab2151c6258041007e00f4239938d192207ec65586130f9e4e3c49f8439250124fe6468c9d0a8e155465384ef099e2e723e7cc8d1922327419d85470692155465b82d709ea4e9a306c60d00562dc41038cab0c2632ac1ed8013002a0cec1a6823b068607b40fc8203192a32443e781dd0bde24fa5b8c17902ea03e412b81ed192918363068b7108aa081c6f84b718ab2151c238810f044a01e419d834d0476211e0968a488c1b07e43068079272a08941ed833b069a08ec2ac81770a8e15540bc91d3009217bc2398203108e070c27a81ed1ade33c46c5845709aa2e72423c1ed1ad51836101802b0c26043c11283db0026005419d834d04760d0c10581dd108e17bc306893f8b961f32423c20b00f20cec1a6823b0ab2151c2388127014e1154524460d8416184c00a817702f2474c2f7922d0602332c6cb84570e3e1832180c3490aaa21649d1402b87b6004c00a833b069a08ec2ac854f0686151c1a48555108e2dc412d93a103f2081c10187cf0056356c70d83011b591f3e1a48555192232ac64c83018bde186442c93a88057151c2ac83db0a9e1554423834d06862dc412d93a103f2081c101830108e600ac0098015067608ec087893f271e089452487cf235e36e23e7c22502ea2cf4355879b10aa1f3c9d653af82f6340a49fc93f1b8617843cd8457080a2e7e42991cd23fd24fe30383af044a191430c8b9f1a7e365c2f785e10f36115c2eb884d127e1b343b84b9f8c320d242aa8d4d10b22e7c2f793a98bae4e8e0e186dc973f350c68a8d6308ae141c5cf4301802600541a48555009a32446a98d3f0c3217b442c85d70dba4a0418083fd1a8e06e405353a1869a0d0c5b8825b0a8e153c2ac8555108e0f6c0098015067608ec1a493a32752312c11293af077a4e840fd81f718e6317c30c85ed1a9a21642eb8c5519021b741808c6718d6141c23d8ba6a75f4ea4625822506760d3411d83db06862dc412f93a30d5615642a3817902ea11cc631879b08ae215459e87cf01e24eb612080fb032a0a2a9d4c33b069a08ec1ed85590a8e010401f8473271a4e3c55153a789aa0aac5c053a3996631ec01e93a8a7434e84026804118ad4e86631803f1a852dc69d08b712746315c9ca820703ba18646a953a396e24e849ca81f903f6077430c8c7296e34e845b88c9103f6078c65593a519292dc62a3855907b60104239833b069a08ec9d093a7271a01045b893a31a852dc602081fb03c62dc422b8dc3274a35ba9d3cd5b03f6078c9d353ab81f233829d0c3db0092) (ReplayFast.packedGroup 6 0x6bc1bc802b02ee05e40ba80930bea00fc0e392e900524a6c1db8fa303860ccc229805307810cce1db817506660f064938195134d070e2ac854708da05d449181951341024e0058051047e024c2ac8547035e0de4236802b069a0cec11a81c309a618941e085ab127e02048e244d38ab2151c23684d3173616ac22983c08b57370c0fd8d4289a7014c1998453127e02045c983ff082a376a199cdb908f6372a0e1c17702f200a49cc85bf0b9a1a0c33f89470d92124c3af8950812708740a280930665051601f9390812706bc1bc81450126105465582211aa5024e0d781c3235e024a0e1c379028a070c1e0cc9103f632aa0e1c1170442114c6a98d5b0f1a070a199cca30442029a0a2c145193908fe1a6834300a2186400581dd04be00ac0d7817702f205d4078823f010200a419993a6800f114c00343338bd20cec1a183a705231b0c31c423f80a218646c5405186660142049c5590a9e151c2aa8ca104424c12028c34d012600ac1a1825900a24e749c980a58c8e4b0a028c0a506860d3412c80510676024c11a800b047e172449a8221015e351c4b292b523f508fe028809300160de414883fd272615642a785470aaa472411f437982ee05e41da804100510a46052834d00a20cec0498235001615642a785470aaa11b49c98291086208fe11f8d7285234e4c2ac854f0a8e15548e493c9047f078c98240a581260a42028c09305220d0c1a6833304b21564052833b012608d4028800b0056151c1e084d308da0de422985ab047e08845c98081127d08fe08b8d3b047e330c307847d0122090c97945ab82ee05e401493990b562752269c343069a09641e0817702f2010497480290b9e134c351939c8b57088423e8cc289a74e5c4b043c182ee05e41ff837900824ba401485cf07824afc9ce893512d2088444143799a86333c6b7822108fa090c5b9433381260ccc1bc939289970ffc6e143c186760d241fe8409080e4c546a98e0709ca139c1108e1f1a060b5c155893686f300ac19d834d012608d400585e9271a1c6435e922923f50cce1a6834327850a4664a81e319210296052833b069a024c11a802b0ab2151c1da846d06864e6c148825a828b08846a140a586760d340498235005615642a383b508da01441a18259014a05149ce82918e324e4a0a2c96712da114c23e8cce814b3254644809588fa090c4b6409380a205e40bb91d30ab2151c23681ad001600fc0148095005605d40498c9d192a0ffc58080a5087207bc65540a58a9e151c65385a10b2e23fa049c17902ee06b401f802923a617d40498d6f007e02940e382c5191902c621c863c814b07ac6cb4095876e32846dc809388a6239a028cd77194607bc0f181eb1be2029c6cf802f02f633fa005c34d068605e40ba8095001631ac6ea93b500a237e4049825b1aee03e4122812719ae120c52a4093a73e0254052861900a20d341a181dd276e097a028c02b273e025499f80a4801702c4199800b273e0254052802b028a024c14884531942014402942919b7211ec23e8dcb199e191c35e86130d3a095c0f68d6e8127002c0588333028a11349cf8095014a00ac2ac834d02ee0cec2a785470aaa05e48e982350e32024c23d829080a7014c650433382ee05e49d891d3278105160588095028a328420593b500564e7c05283330bfe181c9608cb2866701540af4145a73e0254052800b08a605141bc80b11b72102c9da802b07821af419943c180564e7c04a80a50bd229e4093938d0c710de601586a50d62425c6e541458162002c226939f012a0294015834d02ee0cec0bc91d3046a1c640a28f9b0d620a460fc8d5a828b05e40bb91d30ab2153c2a3855501261b0c0bc817723a6102c0a282211acd05160bc817723a60ed42a78547128a2e54014843307a2167c5d281f9175214846a740b1801611349cf8095014a00ac1a68177067605e46258c6708a6318c8e9823518ae1c641108c7b0d6211ec6298baa801700ac9cf8095014a05dc0bc800b1896051462b91d318c64cfc148400787fe00d42598643101a001c3c580b08523319c1ff8035022e05e40ba8c7b0d6211ec30383e90386313c406880b01f2468c42b82411cda47fa0a2c00b18960254633939f014a00ac1a6833b036a088411a81f7272a317c6a6885918aa3204283933f174e11ec63d400b812a15640bb854f0a8e15540bc800b0816105c6dc91d3012707e4982400ba76a00ac9cf8095014a17a40bb81790016328402a81ed03f2325464891d3277e4f0464e86a50d7a12dc029c47b1965014623e8b711911002e0fc802d276a4e7c04a80a50ab2153c2a3855500a24c1402a82030016014a028c051276a00ac9cf8095014a17a40a2817902ee474c6dc802d03da080c6b98d9b0c32077494d8d4d005e4efc12082db1a4633ec3528092828b00b49da8055001605120b0cdcb02c2333a0a2c051276a4e7c04a80a50056080c0a24161841635ba0a2c05502f205dc8e9802d02c20a440a283791fce0fac98b8d6e86f311ec23e933f0ab20d342a783430a8e15540bc817504b64eaa0a2c05502f205dc8e9802d0bd218640ee929b1a9a4efc12082db0d4a1af4199864308f605140498d30866706e46e5429180aa4b6a0b0c05502f205dc8e9802d1b2e07b46b5816125c5070e358847b096505868d1878b23fe18342d58ccb07d6))))) (q (q (q (ReplayFast.packedGroup 6 0x17d43e681c4908f35dc0f78df08f9f10dc43786750c7d1f36119800b00c60d0c1a6806704b2014c3e7933f0f9a4e7403f8a208f9f002c0318343069a019c12c805302ea16c43e7807f1f291f3e910800a8f9b0d3419d922301151c662aa854709de35ec6b98d6f19e213fc2678b20805700ac6fa43c1869a0cec0bc80c3018e011411b4095880a0faa015c7cd0e3202546ab817500562c0421b81fb1c2d00ae1e08cdf0056377c23e87cd0e3202546ab833b069205d420484071c2e382c94585271c5a0b5c68382ab16a226040c1837900ca34ba015c719005632bc02387cd085601a452f47cd878202540158caf069a0cec11b812b04791e260bb8179035e01d40144719812a355c0158caf0ab2151c23587cf069a0cec0bc803b046e03221e0c0951aae00ac657834d067608dc11e81210f9d08f62ac854702f2031c060804708d502560158caf0ab205dc2a38179008a08f46c183c123a611ac92180950242211a04ac02b195e05e40228177078206b401483b71bbe08f46c1834d0686337c12c809487830f044a28d2e87831e246ef83c1047a360c1a6834302b21c6466f847d04b2042c3e68a5a8e33018c38c4945847a360c03288468f9b0d341a180cd08fa090c03b825900fe2f3a3c4c0690e3331dc11e8a6287830f0463b840b084610846ef8e171c1617bc71843c187820ff40158caf008a01a46ef840907fe101c70b8dc71c162d8443780bd23410f060158caf008a06b40bb817923a600a41db8dc707fe377a11ec02b195e011411e806d00ce01d40388cdf18ee377c23e83c10bde071c30c87190f12080c6d447898bde34bc6ef85470aaa00bc16387891a0e38b42788e0b09fe13446194719805632bc2ac80450a8e11ac095924287831f3463b423d847a05e40bb81ad005632bc0228029076e05d46ef8cdf08fa249c2df92e9038e4a6c0ca8fa3134d08f60158caf02f201140bb81ad00520edc6ef85bf25d205d410581c71c524a6c23d8fa3078100ae051802b19be1c6411e884783da31da38ccd8300da002a11ec02b19be028c4d0402b82ee05e451d8c770056360c11e847f08fa38a46ef83b70c3a01a48e284311c2e1c6401481ad13751c6601f89ba847b28ec63b81010ab2151c0518471069a0cec423806900ca377c69789451b8e275438c823d0fd610d49518e0a93ab01a46ef817500fe2c0443784091c2d251622983ff14da01fc60a4847947631dc2ac8547014611c40bb8179128a371c22989d5108d2516051834d02ee0cec0bc837923a6275411e80af128900ae51d8c770146019c015484793b2211c0144a3b820203342ac8547014611c41a6833b00f2298c005823b024e01d451d8dde94c707b46c14a5fa5d24712525c17514832bc451fc195151928ee23e8718937707a46ab49a180c600aa4b4c00d01f1248e96491fe8b5701b407c44d38b56134c49149658ae24a424b0c1ed1b2525460ad870f1a6d24fe0f68d8692470d341a1800b00da096c0318175116704b407a48838c021e3623f847d1bc51e0e0bb817902ea2c04040802902ea1e069a788dc858301d41604719949602bc53646018ab2153c2a3855519ae338423d8cd28b57134c1a683430016014c12f85ab00ce049c3008a210ab2153c2a3855502ea09b451e80d70d223382300ca5504da297a2d5c34d09a60d0c12f805302524e7451044d389a604a42d545b199b607bc66345af88122e5a2d5c6bf00a6153c2a385a500a305d402881a3032a2902028c17500a1134e35e800b00da018c049833383da081c6bf423f840635aa049c00b001a024c627806d09a60cec1a68333047608fa199c4d30016024c627806f00da01ac2f48c5b069a0d0c99f8c7b04b609141998615278d134e0058093189e01b41f4cc5b03de31ca199cc5518b6319c1a1834919020c3c28382df178508fe5b093948127002c0498c6700e6315403a8c5b04860d0c066834d04b208fa049c00b012601c462a80cd00a605d4635812708fa060c51f423f819a014c0ba8123030628ea049c0cd069a0d0c62d82590486014c0918a2080a7002c08c8113020e312c0318c8880a34de4531400b8056014c049800b267e37c2005c00b00a2024c11f82051b3e21641d48dfd1c0108fe0e18093801601440d78379047e0fa40498161881210546dc409387d208fc02880530c3e07741208093022e1a1c00581af06f2072c1998db902c2180402d809108fa4bca199c17902ee01440d783330052014c1058093022e15642a3800b06f211b4229812911590cce1f4823f0d7200ac028800b035e0de4029933f0416024c08b803f0666114c30187e9101e12cc0fd8cc308fa351a1f4c23f00a2002c0d7809302ee05e41db8029007e00f40fd817b19d90cce01f85aa847f00ac02885590a8e002c0d7837908da014c99f820b0126045c0bb81791b86114c11f83b7005200f49d7423f99b60de46e1817702f2376c1ff847d13b2305453680810051024e029802b01264cfc655409380a2014c1058c890216002c0d7817702f2024c01f8029076e328423e81291165024e0fd8c9080a708fc0058051035e05dc0bc80531be2024c1db8029007e070e0fd80a6812708fc0298df11bf2002c02881af06f236f4651817702f205d46ea840307d2335c0788b0101024ba4014929b02ee05ec67f814f1f464e9a029c00b00a2) (ReplayFast.packedGroup 6 0x1940b74d1f8fb20b920b1c06702c5346612f82590c3e3456033929a9a1716243c14a6d87264562337c66f14d9341e0ac818c9a071c245c54cff8cea08e21d5c671075533ee33a823699e3163489a4ced8c621cd264cc1b3193133ae29f932499c31a1c3624cdf80c6021a66dc4112119335e24e83e3090d334e0bb829522b132860768ca097574d1c3f08baa999f06ec9224ccba296025c62b4cc78612330e03881dc997f15e46254cb3879211ba5d5c56d0cba2eaa657c44b18ad32ae1e587dc994f0d1c19c834d01bd328e594815b152532860758028993b0a5c36e4c99852a00a264ac36d22b245c414b85d6992315e41e48b9709d9323612d8c7704bd3226224844b043532162a38559047a11c206fd17101be0d4a640c04516c131ee036885898ef01b494d4c67852e0d4a62dc3b5076e10ea619c36d1865315e0c6914b00d603ca62ac04707bd314e00f816e8fbb110c3ee843a989f019c0ec4c4b879211aa619c23717ef0adc1a94bab815a2e9e24b9344974b085478a4b9b87220d4a5cbc55108d52dc6329923e969b21c40e2803f088529be1e585fc94db0db40de8211046d1a5634a86970bad298e1c092ee8c870ffc32145af821616ba10fc35b043d297e2bb93268f070e1499641618b021e0a052c16101492606036898094b7124c9bf41b9881606e2525c0371e390bb609e82ec8a4b149496244bf876612fa3e7c5910f9d1e461c08790947700e478d49d5806e3b7a3a4c3630e9126ee2f781c6845f0114117483f80be20fa4b0c38d227d251624186ab0c0e091c32286928fc742a438d87230e42426215ec1750fc504e615e81388f130edc3c44871809a21c249fc36b26a521be21b886e9167013480747cf870e1d623c8c58920211e362ba859e8f171d848d447858b261d942d247838a2e458229ec4470ace14f23bad14b16011c7e12d825f012e494a332c35921dd183633a823a8b6b13f479145038cf20eaa232c5030edd0b9e22f84650ab50b96173832d05c907860f0818c827304e47c344d380ca4752265c4cb040e07b47a044cb9ca607bc72c409382ee05e404943db80d603e21a4c0630f9d08fe05e867a82c305846ea84031b7905f633a80c282bb120c6ea4145803a48da098c131080a105c6ea41319b72102c6de4095828e288a049c1ad008a00a2048c02b00eb01dc0488333012608b40058075005b01dc0488093045a002c0af833300da01c41a68343040e376c6968cdb012a00b40a2825f1c36388c1238944812b376c23e8df08127081c0ae409180ee01440498c73045a4eb2016c64700ee0d242aa83330c3e057c7b7820703f2376c66d8d2d1aa60ebc02a81050bea08b40058cab003a00340168091245a071c0e282c5058e087468186dd0262472c12080dd0f2249fc3c587750fe61e1430685b5012a01f42268dc307fa1faa0afc2071b4901de99f83db045a014404984cb00ee080c6d6407780a20f6c11680930996002c11f807502fa01dc332806d09a6120c0af46658c2a17a438f44d38406332a0afc60700a20f6c11680930996134c016800b009e014c0af44d384063262265c0770bd20f6c116800b001a071c92084d306421c5203bc07700a20f6c1168093001601c4039806b267e24fc33284cb03da35ca332c1ed198d132e005806b068601c41a6825900a6120c9ce812314a901de1ed822d001601441a6834302ea132c30b86190c2601dc12d88b2847f07b411f44cb87b608b4005800d16c217a40e3801d00a2024c1a1834909960c2433286390d862582332c34d068601b40ed933f04bd132e0d685e90692155416386dd0cca18e2116c04504590f6e02893950c320f6c1488c8487b701449ca81f90c32359c148c5e9052105161a6834323964c0442c412f828a04bc63942338c622c020a2c1451afe079c6a9414583ea080469d412f98b607a462b40a5899637c2028c343028a018c1a6806704b201a4006812f06760e845258051011604a411693930466029444142339aee07ac6cf422d8bea08cc0e24051868604bc19d83a10a9e05140348063149605d49238067001a05dc2a3834900fe01442d285a10a5210e40a89393108e16c42fa81c70f1a08b4169414587b60d0c097833b0742153c2a38349001600ec0a292e924c2022404183fd0f06168421c93932536268638883088f074e9c3c143db80ca0f6a1bcc3791a9d26068ca87cf8242002a3e6c24909060b269908b4c825f0d341a185470aaa04bc164806300ce01a403282591a3232fc69181ef03c6090c6968d15267e3e4c01783a91a621f3c6758d3509ea120c68f871989aa2f72164c12f02ee05d4005803b01124ba40a28719086e10e4164816b0aaa151c277854f0b42349c68f8d2b19d6165c8f84719a7263dbc68a81fb1a59051611981448997132c6ed412f825e003401d800a8863491c8fa43799c0e07a46bd412f8f9a056419d834306920de4097806300ce01a49c985e90e3210e442e863f061e1b0c1d38326825f0de43e680890106002c090812f272610c421c871985921c640f18004825f4ba41a68177068605e40d7885903ba00a412f83b7000a07ec99f81751be2376c66d8e2308fa04ba1bcc7cd130202241bc81af272d26062f9834d0686018c033806904b24e5c9c9933f10ba00140f1939d1aee331c6b98d8f0f1a25162838bde8f9b)) (q (ReplayFast.packedGroup 6 0x4f0e0db80a69e2b185c93d46678cce3c529e0c76d0a054d068ef86e9268106161c38184a5b71c1c288450d8b1614322d7c05b0b5d33c61bf92da986f161461b44c5870a33c214ec29d09894ede1a680910c9e0cec11d40318062029a7d0c5911f411c7e6fe871e910316244405025870240923efc3810fbd14161c38504896f0ffc25b4f2f80e63cba9dac3d10da600a25dec38117794ec60fd81e320ad48a60bb9228a75f065c4664f3f9d4610547664b4996923cfc1228f5ea75b0d8c3a253ab840a080c0fb8e70a73f005c00680c8a73b139c6c54e4b89ca0b4a07fc10501fe042c7254e47823a045c723539b802e003406053998c4a175a5fbc46917ed4e5e10081e720ad4dfe9bf8ecd03de3a029a6d34d09e94e4e32e8f0ca723078c0fc8e7e8ddb06b43764ccf86da08dc667823a9eff10fc1da83cb0bad3c2e7bf817b1e151b4e26186d289830a5c260538d883a42e25cdc175173534d669a8203040e369a376c1b1046d0df61be82830dd94e262fa8682a6ff07b4103905aa61b17b41e142e987024c341745379832e16542d48a1ca6ab1de439a535386de4df43aa52b9823e4ae26b3cd6726a607bc1028e7aa6a7359c74181eb1d294d3e2be846a9cdf4d3c74081e31cdd4d3e0fc81ed1fa928e61628a38a69b1fac16a5349817600a251cc7eb14711b4e14a86d2a65b17d47c853278b724e22990ca9f04ca2ad251cc2c709e91bb651c827906f9130637684c0a62f053404142cd90e213bc16684eca62b0b54169836d03894c0686890f708223afa88fc36d223d31560cb81a3150d2fde2f98c54966b0cfc19a82d6947b00f416b4521966a28f215fc335059d0826034884883ff14742908b2083fb0afc5fb41f383fa07cc98081e9040207fa0f9c1fd041207cc0ff53019cd207d47e641fda6024c540f281fd03fd4c5682181e71d294c067f58fd703e239c280ed01d260207a41008e80a60339bc0fa8fd4a03b407476681e720b54bce2ca81a30ea6289a2fbc5f70de94bc61a3833905ad417637193589a9f17bc42e4a4580d601b46a74a43948629125b6c069025529165228b6d04f629425a4c24704864172521c28314852cee2e285b90de928f65a4826516750df659d827b14790b861be82e0a5df148457952e38a3a2aa259ac26d04f22cd2521c26d04f2290a629c01718a5463e32e8363231d2916137826514894b6e2c5815b03094b162e885bf0df54b0e438934d24ee11ba3c1c78322f62dc2960d17b0e8d328e1a982eb04b131066518ae697ff17e437b4bfb97f631045ff4bfb8dca2fea077c06301de021295fc06b02d522ce45981c90bea11aa95cc1190226392a6dec00f1b794ad67cd8d22a4ff00fc041524f8b1a034c93f4c3b87021c3c61d924f05c13fd61ae8ff4a4b7496c5f74ff58ad63fd2951d14510612ece3a985a924422eca81bd0370e6947c610791f0a53f07a47604bfb8dc62fea948c3590e8d1b6631086d8995f152c657527f8d222fba925d1910c8e492a281c3710a0549c61b88352a4c717d433d5261803e006407952538fc22e9a923c5790ab6118427a4c418dce310236bc6d70ded490e14782aea4830e3c8c544c5898a1b7291fc38126aa0ba291bc3930b92173c34c8dfca4531cec14e8352a44717242e78698986f16242c68c369bcf1d9c9544c3b8b12379a2ddc5bb0d452fbe223849709152f8661d8bef0d122f8261dc68b187533863148ce0a4430e3490ec369074d1d36338874ca3970a3c8e58b28a3f7185c2eb51f5871a1e2a8f8c37d0d16162481251d386720e828e5c3810e1e0b8c3c851b78be246da8d9c5f522ed46be0ea8258a3530bec12c519585320d4a8bbc03f038d45868b49135a2f64b72893c5eb0c72171437b50a9a2ee1e9a158c147056131de30c8c76a13316e437b50978ae244c4987429f827a0a7a808c04d1815403e2f586f69f37004400c80829f0f011406c4f238042004c0614f1d9b2e1db278dc04500860b3a603c709180d3b7e1c5878a9cdb0dec8c14e37801a0542718c2d300920b42716c715215538a601180150181388e1b786f10af61d5270fc04108dd367e6cf803f059d386e1fe8a3a9c2f171431c4e0b86ce48e2703c06707b938061e491b29bfb06c40d7825a9b3f0b3c6cf81c49beb49c41134df18bea19f26f3c70f0eb9378e39e92b89bbf09349314ddb8b8619f26eac16702ca00a26e5cdc700e20962633c73b18cd2ece13d82871765371e12f82591b87187c94d4dbd801a03ca6dcc6e10ee136b641385089b5345ec6954da590e643ba6cfc2cf0bf20b4a5cdc2931735322664483529b3700f40a84d978afa19c43aa4d6b9ad60b426c9c04724d1363e1c6914a9b1715e4235450d8e1a12f428d815b0a1907fe73d8e6703fe3a0a6c3c5530a8a13ba6c1c6330d8935fe2c691269af7018c03382589aef0c7c57b4d4786da0adc6a34d738b8e173434c4d6f862e2b9a6b5c33f0749359e101820703da410a227c44f09ad358e76d81fb1cf1317e7b78c770311301e3838c0682bf057c639820518bd356e1c093489aaf100c7584d539d1607bc76d4d4f85260c126a3c22b06a505f60be82349a870634035914a9a7721cc8a287909a6f00ec0414d3598c2081463a4d318dea0b5a697c6150e2503be00780ee9a5b131c2ad4d2b870a4b7261dc6911875349e031929e9a47) (q (ReplayFast.packedGroup 6 0x1fde6df92cb1b9a11ec9658dcd0c0e25146cc8dc50bde36fc69482c90e7a1cec0d68cd11ba2115442f8c9f0fee0fac027805518ca5066090927ea59725143278d991b8a17bc39e834f0e760cf40d686130bae00540e2823b1b3237142f781ad0e761cf430985d7002a071c0e2820b1ae234a41a781ed18ca04846674dd19b3237142f78d2905921cf439d81ad19a237442ff86130c3237346b886452595374639e873b0e72175c0a289ff13f219446e986c11b9a181c3498241048a4e946b84cd1985630544ec86330bad25166cc8dc51b7e0b24668847d1ba225143f94dd180b61cec1f585ff0c161c446e849458e7a1e644a28dcd0c261a643608dd29b33081410381ef1b3231946b8806710b2506295dc05b08fa4aeaa0ccdcf1ba1505639e873b0e7206b411685f5195a175c319867aa7eb1cf439c93f50cf5115e01a8456a7eb1b0c70253f38d8632f2684c45108a634241168c8e9b671c9c6d953ef840e31e26d9c72d1b654fa627e8d908903120440a469f8d3e37129d0c73b0c464e8234fc9d50fca1a7c8fe93f30bfe188c30d8d811c3a01847f3871505b61a440e947238bf21c8a794c0491e514f7638d87231c2136e6713871b1c85361e6dc87e48e471cec39c8f630e4533060f68d948e47361c37a42c987fa0b2466087eb0e464846908840b080a36fa908cc6d07fe3192391c2c907fa33043f587231a3731a49f78dba9983346c164872307fa0d3c19e854d068a34a443893d50c32184c31f860d2432096c66580f5198248446ba4cc1869e0d1412d93dd18da31f462e8c51048a33029eec40b03da35e2908c1ed18d134a62ab854508da08b4235460d8aae1514306887108d918361a7833d0c19346e68d82c90e464fd463a4d2182f6341268dc72305920b7251cd3e918d2100c63245a98b524de451943058ea64bcc51942dda42231b42088dd685931c8c01f82c91376404416e93df1bb90b761649011007e26ec39193df28310b26a0e80630e460194033801d07fa1cf41a7873b068a0d2c0d682591a364f7c1648dd719aa35d46928ddd048617bc42e85d7061e37ac30982df27ba3792164d41d1a3a1c8c68d93df1b8201940338063003a0ff439e873b0a8a154c0d694191f2617bc2eb82c90a5a28e42dc93df068a0d3c12c854d03220ff41a58305282a0ffc6e28d2110ba184c16e4d1d87fa022a68dd41d0e460ff443893d50fd60b240454cc188fa042c52a42c9868a0d3c031806704b2019419e921901ee0b246eb8cd51aea379423f942085930d141a7825901ee34741648d1b1a523304699847d28431ac41218be285930d141a7825901ee0b246bc8cc91b1211f4358824717c50b262a680f7068a06441648cd919c61ac4122847b17c50b2607b83450696090ca0f8e1d1bf6185423e830f0591507e12184831575347620481ef1af12f0e1a2834b061e15340c882dd1a3607ac68e42dd85ba33240f58ccc85bb507c6b68d911b12141c16e82471785507e3e681eb1b5d507601f83fd0111506e6ee94199b8a0ffc6f954159b4207ac6bc4dc19b8250546ec83ff1bdd505620984011bad37066dd8dbf080e37029fbc34f067a07040e385f504751c8e1fe87231fa25052391d3f723f61c8c6e29401a3f606b42fd9399167707b46c04723a7ee108ca0093d528321c8c38d8b3b17fe37faa0cc54d076e06b42a2873d0aae0d442fd86d91c05500639d8dcf280237426e7c7230e3636645ff8dcea82f38ec38d8e388d4f1914353865ea82b06b49fb8c650bf615341db85450e7a155c1a886d9190647ec63a8c6d07fa016420f8c7128271394a08c71b18fd4fde9fb841d07fa10549438c6ca81f07bc62e47bfa80a320a2dbc1ab0d9e0b7c2db87bf03a54fde8fd93f718ea0ff47e8c0691fa147ee0d685ef23f55036947830ea8172c2457e865d15414e6639e873b076e4e62a04c61f0e7a11f4351825718a1501e39d8828a80b1ceca0054038d7231b2a00c6210e214ffe6e787271b814ff638d8008a7f737a438d8dea97ff1cec39c82c717fd4fe630e8ddca7ef105c6f953f59bba102c6f953f38e761c429f8c7071c894fbe20b8dd6856b164415a51fb8e7a1cec1db91faa7db1cf42ab83510a9a15146e88dbb076e1b629f5c7291bfd4f662fd873b0e724faa59dc7390e364f646d984e51675392e725805888af115c8ff53eb89ca1bd29f4c411083a36ea9f3c70717854f966e98405190d26563838994a7c70cf41a2873907421da2697c73b1a5d13a627486f490cb315443253e19b6a29f29efd3df081210546dd53df9bae100c6df4da39c061c8c6d04a7d94fa368a9eec47f177d4f6e2d09254a7b31c8c3908da2a7af16e438853d58e7a1cec0d683b50bf6175a6dac72d0e4236d253ec7231c2529d66ee8dc5080a31d2491c4510bc2248c25c475186d61d42424c0671091078617a81e094e729d453e865d14e529d632b865514e900061ff84510bc20fac00091fe983b15e460e84f4a3530d1c8d453d38cea1b1a9e8c18d160148d62c9838d03190f1e2f383c69f0f0b1c7c3503b889211c2813c60f24692e7e22b8035173e1e6a7fecffd2076133481353cf910a4f3643a8964a7971a2458f53b9a7722c4a3d9c57909d90f1e3d983c69c6f006471b53c9817a08e26b5c3671ad51d463b18750a33f15c42cc919f0d414f1e1b587610755) (ReplayFast.packedGroup 6 0x15341db81ad0a8a1cf42ab83510db2176c034800308a21a9c42991cd0c0647cc65d80370e424f74647842f0ee512ce00186a90c9e37142288dc50d0e34a416485450aa61b1460c842f1c1212cc2fc8e2109da133461744b3859234a460c8687068a06b49cc8b4d1b02462c1228bda84c717fc30986150c3237946f58d750c8a1b3c0d58770849300fc34382c9069e15341a2884919be021c6ba8cd504c601941248bcf14a606440688b4a88af090412282c118b9051642783a927f503766e793ec800700046eb91fb1be6000c0008dd723f637cc1db873d0aae0d442a68545035a17e436c8bff1b45001e39e87392711000e6ff871b280a380a000c001000637cc0038dff040e08140f78c6d1b4235e44279212800f081c1028c6d07523682001c0011a5217bc9fa85ef00021fdc69482c90e7a0d3c39d83450a8a154c0d68df7000637ec3038645000e175c30a86191c0635e406e8ca504b609140f681eb18da368435683a9005e33646ff8d0109ea120c38c40dd835617841d784570fca47f43b88703204d001e00a8b61000237dc0018dfb0c8a181c3fb85e11a520ebc164834f067a151439c85530476001c6d0802f1f0e340427a8dff09aa2754506888f1b0d001e00e834f068a080c0f58c6d1af21ab412f93a48007000400186c11c09000e39e923a80031fdc69482c90e7a1cec0d68007000617bc30985d7002a2d8406e8699002a0d3c19e86a50d8208ec0a28451000233a41058cc10b5a321a0a2c6c11c69037639e87390d7a19ea001c7f70006114422980dd1c3208b465640dd800e1fdc001845108a603740a2822d0d7e32f20a2c7f7000611449f7820503de36ac6c2884f0752002438d8e2e81bb34a40278e190d3e00d2001c0070fee34a41f082c90006013c06e8e19006a033435b8c19087e018c93f8121028a32b206ecd290006013c00383e105920d3c19e80350d3e028c11d80dd007e46140e240dda7de10fc3598c18806b1cf41a783450d3203dc30f82588007001c16486a5006a000c1168cad0c861a7c6454003806a1a9400387f705921e6470c8cad000233741058d8103da1e1c63a40018bc2016c23e810b096612dc406880b00061f5c8d191fd0f1e000406e85b304ca197a3ccc007006a1a94164869f0c8601f4103820518a2333442783a919ce1c6c672469f84161a7c0f7820718ba1e1e03194188d3f07bc64b464388fa4aec3f9880f021212ca080c61f0d4500d601a87f70d4a040405180071a520b2408b86cb028a081c301820503de1fa440784b30972165492a86430416187ca048ccd1a2a00fc19093f68c87028c1a7833d047636141128aa2828b1cec70c8cdd0bc2115c10587e51b0247f4813870722be389201ac0070d7e34a42fa8007006a36540f68d9503de31d416481ef03d6369c1d48f291c4236e4682869f1c49040602d847d0202190a03eccdd03de332201ac73b04164ea44ec847d19d1001e3fb8d290e7a1ce40d68035028a1a9403e8e2b045a17d43418cb5043a114c08b800708fa338c3c38c7d0f32387410281ef1b5e36241d4884f282d1e663618e3c8f0f1cec103820303da38746d78d891a9a186463d8d33267638ec28389de80fb00d43fb82c90bc211443cc8c7d00aa00cc8ff87ed0f0e047403e47998fee11443278145006a34a436286a505921cf41a7873b067a06b42f78f9319a211f4671823b0d5b00fc2d6c1212489051601a87f71a521cf439d81ad009e38ac22881451c3a17bc35b89e30bae185471d8707186105163fb80351a52013c715845107c20b2431486b31856306423e843f19c600fc0a285b9038a018c1a7833d283208ea0a2c62907c20b246948c19087e08140f78daf1b123dbc4278d331c76141c61840358fee34a423d8145006a37440278e190d5a30ac69487f707c2051423d8035059237440278e190d5a307c21f8453196216b42dc834f068a366403381dd04be17760908d368b5b1fdc2298d29009e32c42a28553040a36ac7948f8709ea342471784d51869013e39e873924c500d669487f707c2051423d82c90e7a1cec2a287390aa606b435285ad045a17d4341821d0f3200d499d89c313b210fc229820519363ca41d484f51a1232e426a89ec806b1fdc23d822d1a521cf439c85f50d0608743cc85c7006a114c102820703de326c6268c970752188c65c871b197500d63fb847b045a34a439e87390bea1a0c10e87990bba0f841648c15087e00d48ff91a3009d1e666568117000d00d62fa822d006e00d464794151e52081464d404f88f6181c16487f1101a0fac259804f01f649fa2d6cd290fee1b140a2c47b0c0e0b2439e834f0e760d140d685ef128a175c0a289d908a2114c4fc86a510be4b2c0ee824104be16b41f38707280e00222d6c451002a071c164873b0e721fc43f991a30f321a4c2d692c71c5e3d8c37a93391a114b1e228845319621ce44ff82c913aa1b8c68492c713da31e40909316a5970d3c1a28d8504b609144b649f98d6227e24a2c5ef08f61cf439c8619128a19ec6e88d99869e0d1412d8d989ba311443548c2a9b333614358824517c5251630c85ef05921cf41a7873b068a06b4352863319a21144229885f1b0a096c1228bce90bf08b49f947f79a521cf439c8d991b8a17bc3fb8dc90cf61b0c6e947f79b3237146df873d0fee1a94354923b1b99)))) (q (q (ReplayFast.packedGroup 6 0x1f421b8e19045a32b40598f291a4102ce01b800100fa10dc21a8e0927aa369c0f58d810c461c94712407d80021fac01b807d10e201341a7833d068a0224045806300ce486412c80350c7e36046ee8cdd283e387203ec00108563f4201bc00100fa00dc059940100024f546ee86190965037617a91bc8167081c01bc001202200dc163807d18d231fc8fd80dd18e900de03e80010bf606b40598c6923f600da0dcd40f18e902ce03e8001016650041018d9c816718a469a407d800217ec059873d076a1cec03e922d27aa18640f880071c32387411681b9195907c610380b387c21cf400083b50e7617ec03e922d27aa188c30c800710e231e463a8c7d190608b435c847b189a045c05986750fd63ce4a098440816704b453c407d80024f5403e80b328061ac463a861318f902ce03e86b90d620fac000824927a901f6164800127aa01f405981f10493184c59d41f1800e07b46c28d89045a06e464b40b3869e0d1462e8c750c26096c63e847b048a2f3c3198be280fb081ca07403786a231d2003c00704c600dc63a940f04c6001c01b8c75000221c4327834f067a08ec9ea8623190634d47c39410806f098c00088710c9e0d3c19e823b27aa16cc0f8861f00fa00dc6ee407d83e20004438864f069e0cf411d845727aa187c13180b308fa01f2059c00127aa07c430d861f10e2193c1a7833d0476098c808804d076a15341a28739069606b422b80350d96092405e80b30fd63ce48a5807f276a1bf40b6876b06420c1a124c345069e09641a5886d061e047c1248a5514ee07343878d9084932efc1378a5c83e30004438864f069e0cf411d826303e21b1412484570b5a2c7222bc001009a115a124c00110e2193c1a7833d047616cc1248de48b670004438842b041202f43f5424984c6193c36281f1000221c41a7833d047617ec2a28553049210ac21a8ddd1bb216cc1028d9d07523ca46f48cfd09e2176e2688c348b670004124842b009a11fc66a845780c604840414249800221c43f580bd04120922131c00110e2193c1a7833d0476001c9ea85ff059215341a291fb0c26186435b825b04c610dc22b886e8b5b11f423d8ce284c731a463e8c5d0c8a11ec12292d51fcd01e62a6854527b5001e327800704c600049ea807923f61fe203cc00110e20d3c19e823b27aa0b2403c86130c3218cc3f580bd0b5a047453345ad87d611ec259c1ed1ae901e60008871069e0cf411d807927aa0b242a6834508821b143f5869708af02f4027c0b7009d098e00380790c9e00049ea820728021adc22b844104c5115e30986150c320fac0f68d751afa11ec9f48c3887d707b46c44263800217ec2ab85450aa61fac02c84711a6a3e1c794830c80ab3ca4278400780024f5402a861f000e10cc00141f18d661aa470e40558002001c213843300f2193c9ea85ff10e20b241a7833d04761b1435b820703da36043118d351f0e37747108e1d1c4a0ebc02a85df08f6191436783eb13e64be209bc7650a5d001e00085570c9e1fac438854508e202dc05e93d50592001c0f886190d8a04da0f8c34f0a9a0d1412d804e826f047435b8a6a809f315c58040078002155c32787eb10e2151423880bd27aa0b24309861b023629a438382071c490006000901b000e00048fd8003840e2cea000c0010006377410380068007001c0008dbb0066000c69482c9035a17bc0278de10bc211448ff87e910a204dc10e81f11bca115c352920283e31aa49764137800236ec001804f1bc211440038033059217848ff87e50bde0eb439e873b035a3e7c5b080150bae18641318d751bd207c41638d9c800f000c694800105921cf41a7873b067a06b400385ef23f636ec6348f93026e013c6f0823b08a2115c6f28cd10d5a051222bc73d0e76184c2eb89e30d8237b2027c00123f634a402786c31bd904de000800723f6000c69486a50d6e013c6f040078002001c63480011bba04dc01b414588fe335209bc0011bba04dc1028d9c826f00040a2403783de35d2003c1ad006e04dc0038c790bea0d469cc940e800f115c1db8d290e7606b439183510e4e1c847178e3f009e001c310933a86a30edc39e855706a215342a281ad1c1a38442fa871b0db2384a22bc03f059215341a2842f25064f4209bc037076e000c694873d069e1cec1a281ad1c32371411685f5195a4e642eb84531b02187470e825b048a2ae201bc3b7000634a4164873d0e7615142a981ad006e115c09b8dc51c3a114430e85d70bf238842598e0909da1334704854d0a8a16842cb8c2c896715341a285ac826f0b242a68345026e373425985ad885e3cac3ba44b3835a1cec39e83b70c3a175c2fc93fe826f04dc0018451076e34a4164873d0e7606b4259861d0bae17e40f78d8d0b5a1c9c6be45ad9b1a01a42a28553085e1dcc67984f5182d12ce0f78d8888af00dc1db873d0e7606b463a8c7d0c3a175c2fc8c7f01bb1c6c3df4037800600dc632845118ea1aa4343864f1a520d3c1a284570d8a2f6c2d9825b1a6a01bc42c8bff2822320a01bc0030d521a1c3278d29059200fc25985db0d8a03742288b9f183210bc2d985ad006e32a42fc8727197116ce343834f068a097c1608bdb048e01f206ec6a90d0e0d3c1a280dd0b5a097c16081ef1ae10376327834f067a08ec64f8455044a2e8201bc001035a037401f81c5043a) (ReplayFast.packedGroup 6 0x434a456c3e3090901f60fd807c915327fc25088c687770ed41dd888f8af213d2436c3210749217e24a84471f4921662b586e722c5214e0a784f48e9f0dc4339874e8b8715f42e14849892a4d1241fc57b0ec219cc9b0480f8ece0e9a406c76110650e8e19083a285a70d9c16947f7a0724cd23f9c76d17651fc638391790f9d1e8e7ee81ed1ced177e1dc83b50cf202f48cc41558dc6055208ac04f0bbe0452169c29306420b4a2efc5730af615e42a285470772036c2e685bf002a008c47385df02f61fb406486831e2e234432e890a8bcb124c8f245df91ce005401187ed0192177c7754115809e171c1db8027003a00542e881510bca3df43d187ed0aea04540b58f6b0e223e3c28388f6822b3e0c08a87ed076e3df42e685c7101223ac23d86a31f1504561da8f7b002a008c0618eeb08a6045445647ed8db223fc0d1922111c11e8e2f28027002a054401188f111a21b8c485857d11ce03240578eea8bcb1e8c2f284d511e117960bd8015076a008c78280c90afa179447847a391e21fb447081a30f4623fa3f6d2210db21e8e2bb85e58dc6242a2efc0af11a1013e027916502ea169436c41558dca2612027c04f0992009c00a83b51ba613540a88d12809f177c000833d0696009c00a804f02aa26140a882d6809f0ed46e980011ad217941db8ded067a0d2c2e38027003a17441dd84f50f460b443f683fd009e1c443f28e4523fa20fc69c8db902de0bd421c8d9503ce321a3f6c5c70ba21fb438893f113991fb61db8ded076a007400a808927c91e8e0138015029d05560008d69004e005415082ab02aa344a2efc3b51ba60eec2768e15099a38542ae85df14091e261dc83bb1c82390c2ad472d8342224a391d14522e91aa68f085988a7b1e8c29e45c387720ed49b9455d8e46169c3b293a30aba2024470826d11a915762e186a90f121aa42b989c70aee274c37183650aba1c8c2d387650e8a1cb45808873138620248a284c512c51c0e2bb873907720eec38147d78d12249c345819912da4aa44d347bf8326249a3ccc4a31eb11c8e391878f8b7e171c31c4787800235640fd8e188e0705d438147238f0e1c8c1db83b5087649b42bb86a90f13492458047878e461aa42d3875f18b6266c4e9872d1602492440485731386258c4e38751898a45ec332472d8d5222a40cf899a8e4f1c9c4f1865d12a51c9e329865512851c8e35485cd0b7e0edc2e883b50876169c3b1876513a6273c58092490ae615d44e386f5138219ec3718653220e1ae4892472183f6078c82d47198e721da2356c38b241d1aa639083fd0d5a1aa438c47218d5a104c20c840107fa171c2df83b70c7a434a38cc3b7076a1c64858841f21591c66206840721751c0e2c9855a8db34ebc47f46ad87fa171c2df83b70d5a1b6431e90de8db30edc35683b5215e105486846ad87fa171c2df863d076a1ab485c840321ed1ab620483ff218d1aa62e385bf0c790f1e01c83c687df4a641f746a78726452a34fc5752701197e20e8d568c97451426244598ae211644b2464387260632306c59d0b364592301c367074d17e637189dc8bc3147447b45df8a3a280a2edc8e7092623aa2e1c3b5076e10f400e8015010516ce2a88d8a85e30bc494444b38c8e192c12f44578b72170c33f43eb80ce1dca1f0c3630caa158c3a343c58d8a08e45cc43518fd602f443842c985920d441e2841f1f76060c7a843c59f72060c7a74351880e10247ae42c98592060c7ab8f55081a3d32164cfbf1f6e10347de42498ae616820f8c08d07420dac3b3407d83ee423202ac9f1125a035c4b9404f80720f1201bc5770ea1001e02680010f124e2a000c037000e37bc00093d5202201546d082c71bfe1c9c38e804e80ab1c94396804f9c0618546f94037806e001c0278df2806f00dc0009011067a0d2c21985271c95013e01b80071b424fac9ec8000806f001c00093d520220b1c01b8623242a00049ea80370c32001c6f94037800e00049ea887105920d3c19e854d068a00dc6f986130866096c3f5863f0c1a48640274037806e001c0008e0320220b1c38d8dfe806f00049ea8615000e35e40f78df2800f0004438804d006e001c21a87eb0112022c03180bd0251001e03e800127aa001c02a862304c5015603e80071b6a01f453e8007800e00dc00085fb0a8a154c1d48054816710ac9434007800217ec01b91ed240a4f54003862310e201f43148f390e7a0ed439d922d05861ae402680b303e230f41248e0f040a36bc1d48f291c7213446864249800217ec01b91ed240a4f54003862300fa02cc23d8dd90e4237aa0f8c20503e211ec23f8d9d1bb237ac66a85011a4a0bd41fa886c83e3379471d84fd1c1d02ce03e80010bf600dc9028f3927aa001c311873d076a1cec91686b910e218a41618c39186a404405981d7180a1c3c28d8e128167313c5f1826d1f463032003c00110e201f43148f39000e0b0c35c85fb006e47b490281ef04c635d46be8d8907523ca423d8d8d0bb633ca003c0010bf600dc902807d000e07bc6be4007800217ec03e800703e209247b18f291b65001e00085fb006e47b49ea861b1e7201f400388710e761ce437a80b283e300042fd807d0e761ce426886f503e1098e0f782051ad909260f78cf283e307bc6c640b38e4e38bc33a86b9187a07bc9f48d7480fb00dc00380010bf6)) (q (ReplayFast.packedGroup 6 0x5a40b983430ec21b0c00a80230192239c468889712150d0e0b480150b7e0714053802301923c4411088d082e702c42e685bf0d921b143b0868282d300740aec5db11fd02160008d511a8a13346b0404f9ede0e82013c0010446029a00ec0b10b9a16fc1db855d009e1d943b1859d0b36007433e869f0e4e00ac8b28de11c5637dc23d89f8803b009c1b480b10aba013c2cd859d0ec61d942e3802302ba193c0489165068a4f8c00e923518ae3dbc8c5401d803a00540b9808502d105ce2ae85290c0105a62e385bf076e0ed431b897b160105764ea869f078202948b2402786d21574027859b0b3a1d8c3b285cd0b7e275405e867b014a18340ba8343004e0e82052c34f134d009e027839d0eca1d8c2e685bf0aba16742cd89d5017a19ec05883b7076a009c4b6918b249a18349df8981014a4eea013c55d009e0074011859b073a1d943b185cd0b7e16744ea80bd0cf60da42e38027002a1744388816b120a05744ca83211ee2071c88e830e82bb171c2e88711003a008c05880f90b9a16fc33d800912ce23ac0ae868d1c764592027c027003a013c1b49221074e0e240b48788809f013c2bb85730b7e174437a80b1076e15d42e68015076a008c34180c90d8e1c9c4e090f11e2e44cc867913708f6114c2fc89fe809f0e944ca8027009e1c0c00e81730b8e17443888ff30e150e962ae804f006e0dac38185c7003a00541c483a506424b142948b01250202242e143bb8812108c74f415587124d7a027c04f0f0a157424180b1009e1e142e685bf004e007400a802301f24aa481186c7011a1a0c1b38311029e0eec1b3855d0a2a226c5068a0302aa4d6a300c89b11e1120e24180b1003a005409586c90b5b10e40444483919a064c4494145828a16b46fd848319b1051605883b71bca05146eb415d81620edc441860102ba37e2098c3b7076a04c46358cb718c513de9088d1a809f013c2e685bf004e007400a80230b4a164c0b584f70cf61e2406487271e2e05ec7c447898b8e1744388836925520e9c1c4878889ef241405885cd0b7e0ee41da869f08da19f405e88930f7e1f5c251911089d302f4236404f8b9a16fc027867d09d2171c01380150ba2053c38881c51ad60c844ca80090d3e1c9a027c55d004e007400a80232552013c91080f902a214a4044812a809f13a42ae85c70b7e009c00e801502a214a427b8637009e164c2e18b0089d315742df85d109d11e264ca870b803a171c8dd802301f202c41db913d21ea3f2c7b487cd20dd17569c880a68b870ed44cd41dfa2f64d1a0e4c3910319013e027878881631c2c0ef88ff016235cc2e1869f0d7e19d41da83b90aea11b471485c70b9a1a8c8118367004e00540a783bb0b7e07244ef86bd0aba17541db85d10a5a3dfc0908005129a22a40db894912ae45f448848a99322245c8be8984877716fc2e886f7077502c64738d7303be23fc38587650b9a171c4f180b0914307e40f181fb1d05226e47b890b22fa2332058c1df11fe22842b988a90e1617342df80150046032434180b11ae6077c47f87650aba16fc2e886cb23421bd495c88c7113622dc057865d0dc63c4a058cd7303be23fc3b2855d0b8e16fc09680b10d9522864548d7303be23fc38587650aba14542e685c70b7e005401187850d46408c954808d06ce032434183110d962284058812c9143007401180f124ae22ec463935d1141278e95486a2915335cc0ef88ff0e161d942e685c706d622a2385c8e10e164e8c4efc1df11fe17342e388090d45275600e800b22ca0cf41a78989800208d24b1cfcd03da39a2453c4390a591c2e0cf889283bf077c38588a6912f02bc9c9470b8b9a171c3518897071a077c3858d730b9a16fc76f89630d7e4874341496380460054061919712c5225e44b81df8e1617342e380150046068c47093af02ea0e3435189d501d21534094812b01920da40ef494d931206dc4a649d989d20b3a4e6d08d20e6100c83f446588ca12121d1c3670745249e0d188e09153408c35147e9a06207bc7f047c98b0a1d5a385cd731152007400a89d90d821c2c1fe8089124d1c2e6b989d90d8222a44e683b508de068c0d088a9089a16fc00a870b014e071405e88928e170ed438581fb21751c2e6b986a514761fa43e481fb21fa088c0fc81e305163b04385905693b322a41db90dd076a43144ec83fd080a3b2c4eec01d002a02224ecc8a91ae606840d189cd22160ed4862844d0b2a1a942df801513b2029c3f681c493b3088c0fc8a3b03c63b2c3f490590f923ffc120828a939b35cc2df80151399274e0e280a6939b19d435f86bd220607140e148a99ae60ee41da85c3139a11ac6c588a90a7e17342e381a3275e274c47046a781d21a9a4eac0e92295274e1c6914b01d21a8a454c8a90d0e068445b90cd10e6451441888ba939f4b048a949cd8342224c6b986bf275e068c2e685c7004e1a8c0748393031204ac470808d2046348c4e3c33905ea09624e1c0a3025127062e685bf0cfa15d488587278e4e286c4ab865713d1229e0d081a3114d26563848994934f000411b499b924e432c75741df8d5a077c7e9497b947229d24b6c001069e0cf411b4897832e225a4b3c9670ca625ea4b1c8931216239c4758bab11a125161ac8b70912f068444b4927876e0ed449393770806250e2088ea0924f0edc1da90ad0cbe) (q (ReplayFast.packedGroup 6 0x45148a98b3c810b15142ab846b00020d3c19e8237010a10540e14085800207ec053845117260894649820703de316469e806725fd017600a805f00021cf41a7873b067a15341a2805d035e18646a685d70c7e0a4494085ed0d8208dc04293d100da15142ab846b07e636fc6e484cf018a04dc22a8c9e899f48449478dba87e700542a2855708d61cec39e81af0bae17649d083f31bee37fc70186cf1bf6000405381a9075a19143028771109a1e6c65281f9018a31b21f9c3ff082e0fcc63c884b1bc10fce0368451026e4a3c6344137800215142a98773018a13d409b822302bb0894649413780020d2c19e82d70e722e745d1920b16f9021600a805d0c32017c31f834f0d820d1412f93a500ce4a3c000833d052208dc39d873d035e175c2f68085025604dc5214085868a15346e0877480bb017c39e834f068a0fcc02e86171e561b048a7405d8c2e017494092df05720d3c1a2825b099e057404284d51bde105c63844d58836104c636408589aa154c2a284ed000234f4042824517a10176a0287c10c2e00041a7833d25be0a44940863d046e17642ef8d5d1a7a35646b28d171a8a358412286090c8a01741d685b68bbf15142ab846b06960d1418781e31af236446c28d71044611443848b86899f35c40f68c6487e7017c000834f067a0fb408a84cf0c7e1a9436086c3046e17440d583450696078c6bc8d911b12361423d8223172a0ffc3848d7117121ef418741ab80020d3c19e8237068a096c1d787391aba029c69e8d591aca181c23d81ab048a19145b98be50d261c0432d83f28ba3000426a8d3d03da316226ac1e303f231720aec00102ba3572267c05f07da133c08a44d189a21a443448bea89a32f7c3458c38899f00041a7833d068a18fc36086c304b608dc2678d791afa36446c4840708f613f460d44cf899e00040f182651aa2029c6b284fd080e2f4a267c00103c635446ae8d6509fa09145bb41159aea00040f18d4880bf00046b484d11bda135471385d11a26017c6e985e70bbe38542008a4b0fca47f408a8d9500c24a941f68e44822b18342688ded09aa389c2ef8e150ba2344c0008d6900be374c2f3840114961f948fe8601190e133c2a9854509de35344278d39022a3082300c0011ad2079c80b8d95274239122efc4d51c4e017c2e880011ad215142a981e31b2a186494084f50a59017e26a8e27000235a402f8e330c32180202fc01509a237b426a8e270c1a17b442e8e450c16174468980011ad21cf439d8e1509fa177c02f89c90fea175c93c86191b2a079c0308c8700824a0c69c82df0fcd177e70a84d11bda00046b485df0c03078c6ca43ed8e76180202fd02707da365402f8d4d1a71135600081fb1ad113460008d6909a2389c0f4868289a3174468994051c8a00046b4833d068a15141a585530c2e4a0472182d7055613446e984f509aa1c7470a87c10e1250345f844d1802a344c0008d691c860aac1a5833d05ae1cf439d85450aa617b471985d71c2a13c426889828d074a3c6ca460d9b6e00040fb8d688c03185438845e180021cec19e8739069617ac4ec900e8bbf00540d7873d0e7610342008e271ba618642f685d68ba300046b481f903c6321c1f58d948b9b00541c78211052640546698179276e3c6c0148a45235d0b3e1a38339059d16fe02688710f3a302a2cec6810be611b22aec015016a4d2227bce8f1d2a10247484481a5de2bda1dcc0150bea4ea21dbc0150126002a1dac01124f90e960cb8a7e86870f8c86d41698e0e05162c484bd0abe166441c9145103e1d5c2408508803b1b8c2b48880802b005400e819f11c1005600a8892826303a41c991b4822b141c72240b187263fba027c0890259005602780150aba02c447289dd022a04c43064115876e0ed427b40b18aba005400e93a30b261694011c5730a5900560118015009e157421c80b10d9202c42ae81690c1a04540a288ea822b1d7c2ae859b0b3a10e405885cd0b7e0ee41da81210d8a27548d386828047013c011801d0ed2007408a4015809e007400a81158e064e8a00ac3b7076a10fc00a80238aba007408a93a2802b157400e8015004605a4306833d0ed21b0c09680a50d3e03220b4c01d274d05760fc8c7c822b02c42df83b70ba214a42c987030dea23ac08a913b21e611ec889404f91fe249c00ec15d003a23fc2c2804e82bb0e940b4801d0162493407486d8809f1c2c3008169074a013c00e88ff24420d0c44588010ece17842ef815d0b311c2e00e86d88d1b14742cc45c78712171a33dc38b231518de18b90468c0300742b288fe809f013c1d245f98d524cca027c01d11fe17e40b493af1216158c2c2804f0686222c400860102ba17842cc460187720ed405e91aa8bf305a400e87610fd9176e34488308b8f0c8477945c38b863fb41018e728b8707dc0fc8e96899b4c640fb81fb03c6410a241c51d233d114e8c9851d244d05a64688169074b007439688fe82d305a413e890482d305a400e88ff275e0ee41da93c712160d8c0278343228a21cc4b2864f1b1643bc478404f871a02c42e380e904be4ca412e8339009d0d0e47584c511a901f603e80a682e707dc05341698b7e00540b489d3068605cc0b480b1074a114c87f822312a61a244a34453874a05cc11186b512a50e961a185cd0b7e05cc33f816903f643f21a1c78f02e7) (ReplayFast.packedGroup 6 0x4e523c7c01300421e3c07d80c125711e3e1cf83670c9e06bc2e981ad099a403c0d681af0f4613342e485c10026008431e87d7025a032440987898f121e3a409c013004a15e41e4846b0aa2214a3c4c6e50f110a9e0489171054e204a3e6c5c10ba61bdc0d781ad0f471f343d1484b81d20962409c5d30b820d9c37b88cf06ce204c3cd81af035a06dc3d142a7812245c41b385c90b82004c01285d3054e0e7c42586f70c7a4bd421c814f1026233c159884f835a23b40db8ffc909702448b88367054e0e7c409884b119d213699e8fd4909706dc414c1af035a1fa2409c36711ad0aa67f682211e010a9e153808d0b9e17040d781ad099a0fcc7f681e320890a9e0d781ad099a02342e785c10ba60fcc8078013004a053c15381ad11ae0a941549032854f06b446b8f771f0a0a9c7ba47f58026006c01080c100151fb60d881b306d21bb403a83528fcf26343728a168fcb262c3728a148faf230c372889e8f9b07e40f18e8682fb0da400981b1035a00840be86ec8f83067c46e47bf8aea4a523dec5770f1a19c49924149829221dc80047b9832a064c45147b7926e1b944aa479b91ae1b94483479392021954483478f931e1b9c50447898dc6260a087c495254d03fe07f8e471cae043c772478794e629245268653149d12be3c384af093e28b23c3ca3509422c723bac5950eea3cf45894775893e12a458543c584be0f1412c477184be37f42db40a580020d3c05282350d7e1352396c38d26bd0dfe0ad83130e1a0dfc3db472787c6408238fc5930bf91c6e1c9913e8e17161c24e83e30919199e10c86668e070e4c07481888e03028c89c46d98dce22020b4c51702d111de23b847b0ede22143ab469f9a4600448fb4695a46a192c4b043b984220ee2341c211236a0ee612c916f077208d200ac593227e00540c6465b85ea313a118c22b04620d4a325c0970086005231dc871265a11ba080c61b234a191c080460d80de471a300c6470c3a03122fec5750b49005600a8f368bc300549da45df802a4d4a2ecc0151931175e00a8dd48b6f00546504553802a325206fc01501bd13ce00a8ca689ab005438f4093802a024a1e2c01527510d1600a933a85bb005434a4263802a4e1a0d5c01526f9055e00a9150822b005491e4101802a055a062c0150bad00a600a8028810b02147af847d21c5021623d847f1e9d017e3b38bb280bb017408a826309aa021402f8115035615341a293d10202019c0ee92830f7a00ec1a7833d000208d431485570a8a1ce423693270f0e031435a83c4810b045404282dc82031cf408042dd822a4a3c16e405f80be135608a862900ba34d202fc05f00ba045419e8345010a0e8492a808b10122c02042c629251e4cc404243ed897a0d2e2b4934085a311f49d942b98c9621ca0d5c1ab022a017439d882927c1070e8bd87ce83570174131811580ba045400081ab18c207dc62c41ab800207e41018d40822b070c02e805f00020cf41a2834b0742045416885e100f1045602f805d038613541a2833d074200041a781150e321b0c11b92830076031454d4115868a017c02e833d074206ac02092f70e321b041fb83ed069e0d1412d8089022a018c5e141ab80be0d1402e833d07421c6415c84f30c2a18640d544f380be01741a2833d07421c6415c873b069626846978d1503570d3c36086c300020cf411b86a5022a177c0d544d58e761ce4150900f09aa00f47b6877309ab000426a8d411ac20aa467744d5a41a0a9c1558cf6899f17a41f9c6c30cf9070e02e80011aaa07dc6d3415d96b219545ad4137874a2aaa042d3df2835017602e8085026e01040e193090002155c2a685450aa603740538d55083e10246a8815d2609070e09b854d068a070c03293d081bb07ec06e41c3810a1ee409b415da80a4a2c6b2871b1ac104de02e80ef81de04dc0fd80ef800235541038c58804f009c6fb40c5800203140ae8d58818b088c1108cb0810b017400080c51aaa0214077813783f231d2077c34f067a000411a8d55026e03760f18d80810b01740628dc51be600046aa808500be155c2a683450a8a1ce406e83ff082e377463a806903860fcc26784d50f2606340778121195a11b440944d58aae151439c932709e611b2267ce1d1be6337423f824715750fce35f924a83870d3c1a281c304be1afc26a83f283870d3c1a28f2b04b6189442540dd80ba00040628d550a9a0d140f181f91b0231d40458b010eea4f4435380dc818b000406281c287e700041a78557067a151439c85b6818b021406284cf07e516de2368c6e89ab135401a84f3807613ca26ac0630069133e20a8001069e155c19e854d068a151439c81fb03de34f4267846d046a2c049e8932705ea317a267c03b0a9a0d1431d877487e7081c00081fb18b10fae00081ef03f634f209bc01500760d2c2a981af07d6019c98f928302824542062c00103f63512042c05d000202146a281fb1b8902162a2855708d601740008787010a17f406281c3002a031435a80010e7a1cec2288415183207ec4de86c51ac2175c30d871b1ac9031600a8001069e0cf411b873d0e7635546f9822308a21adc5c98ba112820ffc36293f90bad021602e87870a8a155c23580850dbe00041a7833d046e0174188854d068a35546f9822308a21adc5c98ba107fe104c36287371bba1a1c79588692296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234c811838b014a1eda0bec7652441053e00d879302fa08fc0a7882912ea0a1c44e414f829e03720bec1af03620cd41b486f901b9053e91b819881bb25740d1854712e5006e3c980dd0036053c13889b280eb0dc403a819c829f09d43fa8547032a06740ba892e803709b43c98243035a006c0d980dd029e26c44ce89b702fa0db41bc89a3135a1b942c18493090505f6376864f02f9090e1b887cc836702f467f414f8f26037437d87930366169c935854701ba17242e085930b4a15cc3f3863d135226dc2e081af0ba606b421c86f50dc61e8a00dc1b30482173c2e481af0036008407986a3029d06ce06e81b304861af413981a3117a49ac2a346bd81ba06cc3e088a28487090442989b30f36228a0ccc1990f72151c48d41b381ba06c40d681b30f02090c9358547136e1f5c442887512ca45a432787a112f9090e12186ed047e193c048819c84870dc43b441b381ba05d41218769033b06c40d9819d109d090e06e824306e20db41bc876b0a8e26dc4d1839d857245a2121c0dd0dda1f34327876b0a8e26dc0bec96510e645143eb40dd86d21bb4327809102fa090c36181af036206cc0d680dd073a0d4a121c1ad03620da4376823502fa19cc33a8f230c9e0e9c48393cf0712090c6958992848706bc0d681cd0fce3f8435e81f9029e0484745417d86d21bb43278713047e05f44b28873228a09bc26288ae829f053c7b3824320d905f60be88c304ee285a429c27304ea22fa427c73924e120a60d7867b02fa488a3c9c02712761e4c1368899126a009c49d8247032a243211fc5cf0b8206c40d68235047e1bb23fac1a314251fb612386fb8df623723f3c1af10521a6e0f181fb20cd0cf619e88dc833b21dc389819d07220c9a0cec1af0b92170431c88770e26173c3fa838f0d361fb43f381fb20c61bec0ce47f58e260c9a3f6c5cf0b921a6c0d681e303de40ac0ce8245050a25d23f3c5cf0b921a6c0d781ad1fb63f5c0ce86af04da25d23f2c96303c607e473d47138b9217040d781ad0e2618e43f2839d873a13323f2c7390fda009a389c36b074e1f947f983890b9e172434d85c1035e174c0d687130c721f9c384903d20de07a489747e792b61a2c89547e59fe6173c2e4869b071225d44cb81cd035e41b434889f48faf13144d147cd8ce61bb23dbc38b0fd91e6e144827712b91e4e141827b12751e3e1b78b9a8db31c1c4d641a5871e0c3a0cec9b30d1625720cdc56b028e1b620ccc199123622540d2892c833306640ce819b114506664d8819911791e262bb924886f325f42a383788df70654464407580ea1bb237cd22304b516c62c9818c8a8f241c479837b036206b496e888510ea2594350864f032a067c3cd88c911221e8440488cf04ce234a1f9c57524910fae1248573200d0de60d1898a867b068c47d42a790ea4d8a123c1af03620e4c4254027804e0e2c4698265119d054634880d726a1053e12382451e85015626e8466804f17042e980550e72151419e8557029e1bdc0a882a7074e01741bc83eb0f120fcc2a38c4b13ca009c24989fa8a8f015439c833d074e173c26780dc87e701540a785c10ba61ce437b8151067a0e9c153876707d61b941bc856306c61e2402e85570a8a06b41f985470b6235622a3c6e50e721e2402e85570a8a151c2d8c65d189625fa2a3c1af03c636121f9c1af0362193c35f874704b621cc4ac91451a56261a1f5c7390b9e06b46b082231c5e133c0fd8e2086f317042e987390dee06b44c587e5036e3582153c055067a0e9c0a8814f0b82015439c85cf0eca017433e8379054e285c35b802686f317042e987390dee15342a28e2f0df21e22153c5c10ba61ce437b81ad0caa1f9c1118d6082a306b40a785c10ba6015439c86f70f6e35840d781e31b19053e02a833d0742053c19080550ba6172438985c10c7206bc0d681511b2a078c6b441518e72173c2e081af036206b436083f304b605446ae8d3d1aca0914384895a82a306bc0f18d911b0a1c241118938829f015406ec1af035a0fac06e8d5480ab06bc00981b1003606cc010814f06d60d4c048800b0fea193c064893f278e054471188530fae048412c80890036002c09080910c9e15640ba81af269e10d415381ff00aa16c2153c1af035a0de20a8c14f0026008400d81b103660dac1a9800b019206bc0d6939501220dac2a3864f0eaa17042e986fb0ab24d3c1e48013003602220a7c5c10ba60a9c3c787cd119e05441b3839f0dee053c2e485c10f2618f497a84391102213c46b47938c9e1b2c3c948818b92170431e92f508720aca409c1a1176505463c782a70c9e004c0d8801b036600841a985470ab2002c064846b02a217042e986f70f36204a0a8c5c10026006c01285d3036606b404483c902a234c20a7c013004a053a3e6c5c90b820e843e688830c720d9c49b89551102220e0d781ad099922060d781b1036602348b986c1129e45a412d88730b0a24d48a2838526661d649b789388f9b0e841b38355035e06c40d684cd011a21dc8b986c104b61f3413289768f9b1f3446b4877835a06bc26688538b92170431c47cd91f616140d781b30f36234c350820f070a21cc3ef914511b24dbc3ac478f854e1e3c42983670f9a06bc0d687b7044639e40f68fe090a71e3c1d34813835a357c11188ce8f1f0a9c0d881b30f1e0d4c3ebc1ad035e) (ReplayFast.packedGroup 6 0x1f3428f8b00905715bc22c83ad07660ec44e5892b0b2220ac3ff89ef0922116a42cc56f0a2a23d43e6c3b3075e0ec42c487cc909b14542b7923502b223d4285c5890a15140e3b18502905315dc3b185a28a47148c1bd882911e9142e1d983af0a15148e22c8523137e2c042c9932b0a2a224c4e547898de20c0a291c5230f1120a628f88768f1315bc1d883b30f121f44445837b032a22523c4c5911139148e2c9852311060922291c8590b26220c4148523140e1e24505856d033e22d4404896f13d60ecc1d888a48f1315dc440452390b2220c3c48523109a224c508452391461164291485990b2226c451c459138a147c50045238a46238a44dc4590a462c0242cc82910b20654498485990b206544944859909a220c42c48818ebe168a42cd2e1032a24ca299c5331e7520a60ca856f1136067c352844d072a22042b7880910b20ddc41488e891370dec492882987660ec4414485987660ec44b5837b1053163442c445991ea226c2c986fd08b220a4449488191621634440489386f621da441c51506f623d443bc3b3075e1c1c96e85891b591fb63b7889288b321dc44d872d08b21fb446285930dfa22d4451851b11711fb63f6858d0b1227ba3f6c87711361cb44b080cd0b261a9c3f685152656169c3b288a906ca220a454c3b111511fb644d859310ee1bf4353923502b21cb43f648a992f227f44f38a190d22227e1c28891892a35fa441c6fd113e0ecc1d88815110621cc44847ed913e0ecc1d887ed114625bc4f588a5898a163481647ed87660ebc1d887ec913f15c42b58a0a8a1714cc410850a91371c74465487788b2229438e891d0b261bf44d5880912be0ecc1d8856b10ee26e436c89b5135e16248168d0a90ef1c7448e85930dfa26ac2b583ad07661b8c86688791036135c28d89ae90a71b7c3a3864f19211fb6508858910460cf222cc8530fda24241b2889b0b26227c45485a726561d9443b85890b1a283c22c89d691531454451c571075a0ecc86686e32411227e44d85930dfa23ba44dc5710e3a0ecc1d8889b125243344398815113b1634492489b8e3a0ecc1d885290dfa169c2bf892b0eca24943e887071262222c8ba48998eca487244ad2dd12551fb642989b9134a16341d683b3076215c440a87fb0fda267c24b88988fdb15c438e891d0b2615d42d086fd0a2a1fb44d54459875a0ec4256845890a7214c44a89a4913302ac22d489590a60ebc1d8858d112a26d434484a3090a1dec44491750e0e26ba44ac71d0db22472429c71d0e5a214c935890f04d23b7c48948538e5a1c74492893109461cb438e8931127e193c3b188531242140c140890e90a7163444a471d8e3a0ebc1d8859110a61d8c3af8195136a26944d786890b1e221c444919b0ef6144c44bc183091d144e1d983af0e0e144a440c3af076222c445288c1110239b4344914c912b0ecc1d8856f01563cb2449c88525b920a647a851b11dd1c7641489090b220ecc1d88571102a1dbc43988850e3a1a82448c87716e2281a441c9db06ca21da440c8811106278425188aa9107125c24a88c09103275c4fb84ad116121de1d983b10ad220b640a8da48e3b1c743e74829905220b45084859a05a460a416c829032a20b42c883b3076226bc4f785710fa2222c2d3858f0eca283a429c82d0b4d11663298458909b0eb41d986e30ad2482433247f58fea14c23e6c76f0f9920b628a88f51053162c1d983af0e0e14243fad19b110e4cba3f6c3ad07660ec4371902910591f3641087cc8fcf1f9c06980cf16c91f9e5f180d1169d1c86390884c8faf08a4052453387620ecc3b745318a6614c43e6c7070a111f0618a831315911d562bb87548f7b164c3dcc5d703191ede2b1913126651e8e2e092828f4302f4675479b81d20972324c2f906490de62f886490189004e00983788c97004c325460180261802080c0130201005600980148d2b004c34a45cd802617322aec0130ab9178600985e08bbf004c2ef479380263dfa2ebc0130bad16de00985b6868b004c1a242dd80260b72131c01304c506ae00981aa82af004c0ab40c580260312014c01300511e0611881c48e9b01342e440dd888e0372389c57d0e991bee0fc8e8a8ddb07b473c402783062a4a009c6ed004e087400946f983d607dc73346ed802609e413d826511461fb44ae46d98b2649ca36bc6650d7b21cc8a293368d0741ac997465f9fee156a323c393109d0ace43880490565176636486470d950bfe0dd85d885f70bfc17d83528bf7011492242bb85761b5a2e9c5fb1e51173e2b186e510d6464a2e4c2c701b11706008800d02dd151e17a82eb028113ce808846e8907050c0bf4379871e084412c81d50e720dc41bc815702ee46521bcc3710e720e3c10893b723b21a0a19ec58925b508c6000823085631d7c3de429b828e2162123c17514d9090e20a865e847f0cfc8d441858b22061203ac34100e907f62f79176836319a45d241af871e328a0d6c35b23e106762c4902483330d94158414f8002351a06ec58719ad030e9ea8cc4814b00040fe4075869e13ca012c3890f15008614d86dc80370dc433c91ea80271e4c009824300e9004e00d8793029e004c1b480dd0df60cf43e082470a8e228a009c6ed0cea193c0d881ad046a004c01080c3004a037412387810a8e26dc48d89650db2070a012c013004a)) (q (ReplayFast.packedGroup 6 0x25f61c6821112f703a46e5870292f31c0c058879b06720bd491c497780fe049a4bacc6705b925ce38186a70a9a03a41c981750d5a46d444180710d2e4a6a4b8c1a1145525be8da815706e2461c1dc496b95e2289c5d58afa92cf2e144218b8c92c72eac546495f8b2a379a4aeca7f268e21ec3ff865d151a02bc52d495b871e48ca4acc1d70649249e34b892692af038c0738028855b0a341564955825204ac01d80c892a73f248c9494f8dca463a4a6d1690e122b341b383a106220eba4a5c873228a13145854949832e2a024a3cb1d163e0d943c149438ece48824a0c1a1144124f60d08a229277065c54149398342287a3a7c76106d61d3c339823b1f0e08da49bc4930bf124d60d08a368f9b4d1c32e80af0f9924ce54b8a8310fe2a3a299ca850a664332498c49315191aa62c286a90ead24be49786ca894b12942498afe925f4c9c069492d9f462ee2495d39f024524a63298657155d249e31986c8924b0e14540471d870a1c72171c38105c51e062fa878091cf1adc47347bd87221ef22eec0630bb923de7e9821107164edc1b488f688ef163423b41458a2e0512490c96d186517361b685cc923f2bbc2498af0923b21d4949455f8ac2157c586491b84ce2ab248ccac525262b0a48bc157025124565b891bf021d1d6e1c286910d521d6a489d2ef0b3124463848ada921f29e43458a54921b1a2c606490b862a2aca1e0c09107824eda484c7e3222d241e9d880a6920b081c0f690669207081c0fc903091db08440eb88ed05e124061e6843e91ff045411a48fda6662b82417c389105d0bae92686ad05d623f22fdc21106d217ea47ec38b0422213c47e86970ecd23f61c5821106d2378c1a986990d7e25b21e0c64f078123ee0ea86ac91ef029411a48f58d122aea479c53f252d23c6220843d0bda480a477c325074104167a281051d21238e020803d09dd17ee8cb85fb046d234e469820311c523b639d866912d923ae108836925ae465a3cbc5b90f2d23a647390fd0d5e4412473c6ab0d6a43fa3dac1770f6917662b185611629034e36485d90d45033e06780d31519239672681ef1c91238e0f58e7e91c339fc0f78ec091bf109420c8ea091bb15045cb48d9829638021e9c6f307a5235e1ea80bf08dd191e1088646812b025451748d5888210f42f683de91a73a440f69040809308ec11c8049022909ce139828915851f0646987c115b5234e3e0831b158d23466078bf50dc62fca467c689021d23365b18a2a91970a4c18746698cee19a406244db8dc6136a464d3770486250c85647b386f60e145de40fd9d963d6c07e8f1087a70f4c3d944ab89562c2a463c3411a860452170c31705c123169998709062640e2171c70905c64cca37dc6fb1fc1230e45e88510ec6214a460cb2b0d122c6245fc1ff165122f6518819f15e922ee16e86c6834b075c0d248b9879214a421e45198a32096245bc28d191122d69c2867e91631c2460445f98b0a17e2457cd1f110d22ae2de916a915345ec2c748a5879a11ba1d6c3ad25d9228e38493e690a32cb4518819f112920be39d91d8875b21441d6882e913b0eb4968489590a628c457a889511460a1c5954895912a2bd44298a31161e22741c5889916322eac554489d961e15b45188b2b0ca602ac4b2887b0ffe2e9c58c489595ea214c44e88949147148c44d489d94622afc0c98a91071a22641348aa8912b2254595489b83262a4244acabf04ee28c2449d2ab02d5220e1c5836904224b9c7e94771888a11c226bc39302ea19d41b682110cde1e74633896d017e0b746698770877b0ef426b48818cea32ca429c8531651121e243924e90ef160c58c485990ea4ac2429c1a1146120ae429874490471c245ab47f5819a056499441d9a37a076403893288fc30e443de8097227d1f363f08a5a8e3b1a4424991428bcb43bc299d17b2665148e2ba87848a3304f4038816e856707047e782b2875b23d41d685650a3a1f32289c6350d950eb61d688fc8a170c8470544d98766452a247c0cd091d121e3bd8889098911662c185e4876703940708028876303949bd43af839a0b921d6c513090e0eb41d988f50b1215ac1d888170e3a116428c850b075e136426b81590e1e050c0a386df246a2464169891488b3116447145138a46237a1d8c3b30762162440a43af87660ebc29944878a4611641d983af11ea162438384871332216428f85710a1226e48cd88870a26247436c89b522ea2692289c3af0a4611644cc851f0fe9121e28988f5090e0ebc440851f0f9a208c3fa89209047116447a851310ee20ac411488188b223d42898877090e26fc41589d090ef16241d983b10ae21f343b7851f110a21da415c51311ea11649e3882b11012136316872e905720ac28f88e290571c1c2c483b3075e14248cd8887120645d43fa8924904723d422c83af13a224cc28f87f50f99144e47a923502b2144c2b8872d1211121e2b78859104620ac44084870ade21644408a010ae62134924448788b2272c2b783b3075e0ec449585910ede27bc4028491090e121406680d70d0e49344b8488190b211641d983b10b121f34289876f0a3e0564442923510ef4cbc48f482b88b2252c415893c90b3148c22c8999135e20ae28f87cc904715bc42c882b0b2648d40ac851304922802289c3b3076216244118512905702bc2b784591056) (ReplayFast.packedGroup 6 0xae49a3468f84ce2aba345c2671549125e13c8496895b06545484497832a29fa13bc70915c909d655d8abd26ce2afa099c93314fd02b601380ad026609dc57782891626202413a8ab884ef009c0568277092e289c57c813315e2121c344858d156a1c6c0668bef0ef6222441888bc892f09dc01380ad0266202455a8af90d160e1457880f7092a266c066913f072224441f24277804e02b434784ad026609d424b839304ed125e1bd89ab0da21a2424b46d1a27e03348a184968d77067c511468f804e02b4099859310120a14561856f06f62c7434884c511121dec59586578b1a111c3f688ad164a1bf4583462b888e1a2444844bf833e28ba22ec58726e1113e0cf8a36826710c4099844f08ba2bbc4c78a8688bb113c1a2835916e221cc8a28e6d1481116e0ca8a82889f12fc5778afb15e2125454383870d12111c6bf80cd01ae2ad40098591230622243bd8485110e1de42b788850ede20643fe818306e2244422e864f22de1d5405186df08b618ac2278b008c571004426444f92222a1c2c88387089e2bd40b6871509f23f12227c5150a522bcc57a84bd089e0cc2253c4a70c5a1aea25fc28b068a09d430883710ade290422384950b1a1a241bd8d7f019a004c25f83150c56193c35a87550dbe298a315ce6d110a1ff422ec495088e270c22e4611832a2a0225fc19515090b8651a8aad17562c72056c027015a0b8213fc0af109102b60568af904fe12b60cf8a3484ff202410f8ac2815b09fc0568aef0513067c51540ad84fe0a2454f8a270cae02b42568269156912b6256871b15e20334223858d0d1215bc92d845c892f067c516427f84fe202410f8ab487cb1c54887427f901209fc10f8a98872f1a2c4e74345832a2a2a170c2e1026704cc54a43318ace1fb2170c2e105d709f454f42e1832a09fc53f428b832a2a5a10fc21f12362be210fc27504d62a7a0e7c447092a2722099c19515f1009e5888027072e04cc0ba838d039e2cc42b6821f06d248841d0828b146626d456082111636111c24b82e115ce403444287fd10ea464c56a88f70e022482170c21106d205d4175882f0bf61afc4bf834485170e341b483a1062215b40c08175072a23e407d8973034e2c6c56087af088e16341c28691098a2214443888910ea1dbc3ec87c52326259435086d115aa193c32c8651113a3e8c490870515ce08340e883af0fea092a10fc1cf16622c4455589b9072e04cc55581cf16622c4410f8ac1165230dc383934710e645144c887570d0e25e210fc39716362aac0e78b311622087c57381df2019087e7d18b2915aa1b946d48748839f0e5c09991f5004d04ce2d48a93072e009c3a7821f0b220874588856d01f60e5435288f90ffe2b9c384930f110a2224445879f10ea464c56a82e115820a2c47b87c70f96028c58d8365219a2594350817f088e196432886e10fa2227409984bf0c561a3c0e783e50c210b86573831715264c3c44487c5110e1f643848387039a0ebc17081830662213c12547ff95263e8c56a835f0dca1a0c594421f96220e5c55583630cba26dc56a86e50e9221e443d87d50f860c740db821f015e089a3a7c397004e2cc43b0878b011a0d043a78b3115560e5c0138edf04ca2b021cbc30516221ffc5988af7055a21941cb896f15ee09b45608211072625ea4e5c143221125be0ba856d12de2ca2456c587088e1244456496fa5ba221443a92912326193c56a896d202a25161368ac0909f1a4458d47ff804e0ab41828af710ca09b45608211072603a4058825900261a5c68a812a8a7b3fe425e853c8fe70d4c11f8c52855b2bdc13c8aaa804f009c59782871465009e3f9894506d22cbc588896f071608447e983110ade2c6c2238495004e2cc432983652526024443c887b0faa1ffc42480a302f6465c47b823515aa06d41568230804f3f4c1888b2f0b1a1a24427888711121f643bd848b019a1ab400981cb15ce25f4384802705c9272606b8d7e92df2cbc1388ac0928b2cbc5888aab0cae15bc0578b1b10921fec8a2884f8d1220c459447f38fe627244e5821115ee2cbc588886502ea0e4c074870304b22c6c038837b2306221443a894512de04f442749cb95ee2cbc13a8ac093932bdc597827f155516b6094895502564e7c00785ac938b1c1c55449c18e0e2afa4dfc707165916ee49789bf0d8e184c2dd863c937f4c9c67c49bd8ae613c24d3c9a724f51fb625e87ec937328cc5d58b1a936f3e8c57381df261d26d62438b1a8fbf0d743ef49b38a32213a3f9c7f3146526c63b18ff2851309fc1448a1e935f42ec87b841b1d810b668e282d916d926b6194895b064d269e30689a6935712542568a2c93532bcc0a38ac8934f1874947825c934b110c30b843c93470c7493a490b92162ad213bcab5033e2882139c277156a09cc510427784ea09dc513499f8156267a4d0c1cd1539267e0578a1e933b073456f48f58d1623d24cdc4471121266654281471f462a0a4cbca8112c22aec066858d119d227e223889e92d725ac5774991932a1e444c88ae6932b2ca44c9c809157d26464048ab2931f2bc42c7917b252526369e58b32928b2cbc598894515ed262e24f86890e0e1aa2436c36710d9262610b8028930f085c4aa498586da2e6a4c1c21712b5091e1b682111312091a4c0c7070b9d25fe0eb867a88cb111c344846522e9))) (q (q (ReplayFast.packedGroup 6 0x44543d590dc8687009c0e780ad0eca0cc409985a70a522c041c385bb2046269c1b3834315522cb458c8ad3015e111c248894e8687116c58f8aaf15b212441f18631036e0d0c8698d4f014d04ce3b285a70a5a04cc1b39023125e10e42d684fb025909fe590922515c904ce0998ad9165a2abc13f8b2686633b7c9af8389091e2c3c1988a8a891f4d7c1c48375127e198401b926b0eca02342d3848f101a0c921a1c7070685123e24a8edf011a14b419281ab0c661b24343848f088e141425d8aa704ca2af225dc5670975141655f8265155112ee3839034891f2a941328aba84ff0a6c40e8ff8846715dc3b185a4839f02b40138233039e06041c6859312c248d4404872d019a056413f8b1316562ccc58e8ac30ada0e1434884c5100e195a13fc49511ea09fc5878ab9162a20c42b88885110e21d43ec9193129a2b347d18ade84ff09fc1b2848e892b16242c68b18891f2dc43c188731006265a1accb1f165a2a5c562815115d50cc65858ab902a22b7a0e7c505039e2c4c5958a9516662c742c483870ada111c1b2917d25ba1a0c59288850dbe1b942b9879f10ea1dbc56b89650976193c0248358839f14141b481cf07163f4c1088331161e2a2c5858b150d120d942b889cf0d06193c3729197046e2b343eb850b02da1c544a88ade86630cc454b8a8d15224a4c383872310e50cc6198848f16590cc6198848f86ca194c2b68b71139e21cc3449145091d0cc61c38591131a26fc58f833122a6266c22384950ade221444480cd0ede1dec92688ad090a46b458484f90a5243ea0e7c1cf161e2a2c5858ab9162a05441b2857115be1a0c7d186e51599073e0e78a97151a2a041b2858d0f05073e47a8591070e454c44288751232073c4a3450593621d8c9af80f70712129c5958a95163a2b0c0a88ae8894f1c5447a913d04ef1c1c13b445d88ba1e448a38cf088bb45f4571423381f602b41ca8027046606044b0923510121cb40d380cd0d021eb48fe845d16262a8c1358ab888bb03dc22e8b2b155a2ccc561838503bd1176494845d155209ac4ca445d91ea162438388310012222480991e30ef6218c83490ed119e129c7f3427f91ea2c7c44f8ac4846702b4013823316262a8c5458b0b0b1e221443a826b157226c48ae8b14846714141198b2b152a11745994233925209fc53f8a97151a02bc119427f925209fc5548b2d11820d8c2b689ce84ff24a4997845d110a2c7c55787fd0ade09fa282c9b1127e00dc3b184570be219fc2e5871109b703dc26d8b2b152a4ee458e8ac30e0e1a4406b8f191eca13ee9cf809701f1136e47a913d138a09ac4e0448f951a4cbc58c4331963e2cb454b8b27088e16341c3833088bb0e1c99781df110a2474556413382660e1c1a2845ba26a0ae21a2caa9164221fc5694233a68e15b442f41d1897a136a056c027015a08cc0e883450862164c577926b15f615b445e8589144e2bc42238487156a0e4c38d818d019a0d940ac837715e61bf4576851f01bb0f8c06e882506790dde25e882c868b2a7c1a2896a85130f8c78441d18466009c0568aef05122bec07d8af506ee06040d387af08b6202455a8af5070a236c96e8707110a21d44b286a10c9e196432886e10d16227456d8715064e17fc0e881db0c6d116e4048ab515de0e1454f81df83be4b721bbcaf515de0a24543858b15f60d94577856f22fa0e1c34192dd15e61b7c37288850ae62b243cf8875268e259454f864f00922bc4223876f09760d661ac852909e101261b68143029605fc051812d14f601221acc4f50fd6447a144c6d924e64b84520857f15ea49ac54f84470db22a1c1c385150ebe15dc2b7870705122bcc2948aed07c612442828ab5134e436c1ac8687214a22b21acc6c70d9219ac42e4289815e111c2b784bd08ba14f43b787fb15922214410836f0eba14248d2847b227108ce056802704660a241ac8431117a0dec2b692dd110a21d49a391932522193c1bb845b0e36084466786ba88b7067c1368a2086ef067c50f4359889e0d1636c8430857315b49a39193153508ce056802704660d144048ab906ee164c15c8b0d0dfa09245878afd0a2a162438392dd110e22248cd877b16160f8c348833d0a12056429d848f03150ae636c8b1510122ae44a586648467009c05682b9046649ac22d84fb0b261bf41bd8359132a2c0c58c8491088e1a446bf80cd227e062c09583910f450d662c986fd049214541bd856d06b2202438392dd110a221c44488750ef21dec3a3864f0d1609b455d890b156e1cd467088ac8d17164c1c883b1227e063407081650bae055c538812c89f7164c37e8809158a2cb4584837725ba22243bd8b1f0d2222b222dc027015a0ae4119845b09f626545908751163113ee1bd880925ba221443a8665092f09b455e445b901249ac5628b2706ee2c7c59684470b0e0cc2119d26b051615b41ac837b04da184410884970ae612b438392dd0b122214443888b10ea1de43a391930c9e116c4b6836d063e28fc22384fb0a2a14a4119873489f716842a7895b135a1c540b6909b1f6213ec3e8449786f649ac14584970cca21cc8a292dd0959125e0ca8a8e857302b401384970db2202415c8a99158a19744b28873228a0dec96e89948573125c36c85930d161a3c15c8691098a221444488750ef625943328aa70dfa2aa4456940a8573) (ReplayFast.packedGroup 6 0x73413281d9243202f410685ada40204a227dd0cd15c507668778aa6809f0d9c1c683a106223e8c0ec8175009e099438a84fa8b47155c64444fb95522a844e28a9d134230ec65f8d91116d0b961c683670b2a203a027cfa3071a02f433a88d719d6013c27d4171834605c457891f504e22c720b8c1a305ca05c2252c79115b505c657883850b0a15941c68367163e2c2c58c836502e24b743838885110e222c7d183a110ea1de44008ae10e2a076418887470e6a16640e68451094a417c82684351d110b962c881a315e215941c68367163e0d947d183a111fa2b841888885110e179438481cd10ea1f6458b82e50e8e15e40ac864f26521b4c07283448b23068c2c885830aca16ec2d185830aca0684262888b10024bcc9e384af0b59168e2c185650b4616ee0d088cd098a222c40085ac8b47160c2b281a1098a22144458875100228dc51383650e8e0e3432790cd145e168c2d6d1db0b31168e24c8a2919660f244798cca8b230684516458d8a3a2afa2bdc51d126d15be38388b08adb03941d9855d1149013e00c8cb3009d159e2c088768a7b084c98344fb8766049c691819089e700ec93444bb86de1bc478e8832875b1dac71642a590ea20aa151c6450759089e05e867509e606ca0bfc17f054a089a06ac57106b602bc25d934710e621f406a877d05450e0e1c192d889b723940f682071df112ee32e80af1bea4d1a130d1df0dd2051c13041f583ea3c9a253c3910f710dde2b4837688bb123c22e4491866e1f6a247c48f11be26ba247c413083e108475243db80d6475c1ed44879d824c042068eb088bb3cfc75f43bd80e605aa1afcb43036e2d4a170c00f12d10a7e040807f005104ce1088175016203a43238703230e004c14f4025804a0dc41708673026602f49e3916f128a2bda170c2e106be04ca163c2c703e10d7e0128679017a08e41818b5d075204b2170c0252782009a012c2e102664f1c57b837b004a0dbc09982e11b2e1b7c3388e23164615ac59483598b12146c25e92dd0fda22142228819077a4d3a056c35b041e02b2187c4e511e50ab62bd82ac83bf4224849840b1d35066e1bd819a813b15ac04e829b097a028c40b8771102900961708025278e009a012caab15aa21940128d6f03be1c0c0ac830e855b19c41a2402585c2009415643458aba060217ec39107620bf40c442e185c22cba1a1d27710c2048a19fc7bb1a9a1e6a187d1cb15cd0bf60b2855d02510b8613e8aaa83bf2b045738b1b041e077a144cc5312a9077e2c687de839f08648c6418188de11c41ea844b005105f617e830e821f1c1c81c8d2a81bb0cfc1a382970789031e074812a815b1a440ce409d9fea207414d4027804e02b4099809c81572164442409d813a1d9405580dd14562c3c585810f0b2648d40be86fd1f2e031c5518afd01520a22087c1cf01bb027405585730f0a02741ca80dd112a1d940ef810f11324aa41c480f50301043e0ef809d072a037444a8765021e408c1b3845b070e258c53f41df813a0e5406e88950eca287451681df11324aa41c48a2102a228920efca1d070e0e5406e889503be287a06ec09d0eca02ac2b982e10b26258491a872d0dfa168c066815910a228dc58f8b090a2a0372170c09d0eca02ac2b982751dbe0dac93580f5018e267c0878a31145a3e5451087070d223ba40808ee68303033c38a87071ed1033e0678abb01a22a02055c09d015628ac5878b0d03262a2c91a817d0e5a05645518b1506c609a2055c09d072a02ac44a818102fa0b845178b1717562a9a170c365246a0564134c5890e0e4d0c8ce90ee830302740558395112a45cc18881810a360604383905c82ab0e1c49240ab813a02ac4288b2704ea48d40ac8567097a16244df934310421dbc2238b1e81573b7c935872d092a060408780ab1461043e0c98a8104d229fa055ca1d145a28841c384470d2212ea04ec15510a202ac5898a2b162a0d940c98a8b071a164c4b092351a8603342c48707161649bc344828122ea1dfc55188850c9e0da443a85fb111a45a462b8001159a02745cd8c52815705540878a35166615b40d38365015625841708b1d090e2b0c2fd864f24a61d1a087c155021e21441438707252621cc3918a2c821f21442c4827512c203344df8b1f131a45d4403810e86631a244e742b98dca0d7c341427f8b121c1c9b4934284eb28dc0c98a96839f28ac0c98a8a83032a3c0c98a2e82ab1cb40d3876303024aa407b8155094d069e9288a34830300dc49f85f10e5a1d8c1b584570cfe172c388902309b504ce05681cf004e1d9404683110d4a169c28a80fb072a04cc0c0838d246a05f440486d90f0a069c1d3892f0ae61ec41b386290a5a20441fe864904ea2c3c25c8707222909d624a8275068a0ae43838fd90e6909d658f8b2d155e2c9c29e8ad8826702b40e780270eca023418885a70a2a0cc40998b0f15162c54383815ba65e221444388750ef21cd431492b10d9504ce01380ad039e0cc424a8765011a0c442d3813311324aa41ba83890e2a0d642b6815b151a2a44223870706ca0ddc88a8a8f092214a4544415b8e2a05b428a82750a522c040ad8abf1632111c24886911391056e38391151f9612440ad8ae084eb0d6424a827504fe45f422e80d7162d04ce01380ad039e0cc43b285a7026614a45808343151a2a4424883e30e0e)) (q (ReplayFast.packedGroup 6 0x1ba437741618542013c25785331f461c0c07485c118a604ac691928312aa058428a875103fd0586150804f0a6612bc7d185850d4e152c28c91f50e0617041b3923901d2314c095928312aa0e2c0ba815909a60d84383897b0622408c0b08cbf058a1afc978825d0dbe072c23f8aeb0f5e2a7223fc8af0f21058638387150b0a165429590fb1ec205848cd888711fa11fc3e4416182c2144423e8b1686c32aa45728b2d06c240242f28885164221d49588cbe8a330a8402784af1f460e2c299897b04321c0c353853f0a9203a41b39023247205d42ca8661067e1d9c28c86f10e2a1d5438387b91ec2439458e8ae908fa17e2378c1ff0a4a388c27a88b48a3314642e08c530a5614bc3788e230f020b5c0a584d323aa1d3c49547b9a2321ae435786a88eab2aa413e8b2a895f0a840278595095e3b7c70583210622214c49c87070eaa14743dc893506c61ebc36f81a1144a28b42fc933309322214514879f10ea4ac412547b98b0a12844b885f923ca2baa3aac93903420d845128a2f0bca28da257cfa3095e06848ed44af895e17e40d08a248a670d9c150804f0f723b7c9bc923906223e8c0cb8a850b0a1c2480488870ef219240b6851d0a661cd4369863116021d543e3c0a10e9d14ce2998a968f730a84027836724720c447d18197152a2a1432487910e1e221c3bc851d26051ec68bd90cc83b31c243c8882703b11ebe43593ac8e671b8c341432187160c843d7886c8b4715642d14315862a1cca3d7ce0b0ed51eb60bc89828b6713942d94783840a080c760477f8a3a2a423aac7551a762a123b8ca8f0a2e2a423b7c38f03aa232a3aaca8b152e4d1c53f475189862362050c21701c6112c05a80a08e9f0a7c3a4c12b025a039c2ae47239af6022238ecd1902551a668a086988d37485c95f42c5a6ca0b120dfc69b0fd105360a681bf25e10bae14282ea8b6721c427382d489eb0f2421d42c58af20adc162878110e216cc27a470da386216a382c46902511c0620590de8ddf06240c6926919d51ba6675804711e51b862ee8e1e8da3240c6b146bb807e28f2347c9051aa51a2e1a383391c611a0638a87070ce519fe1c98175042219bc1b68975026119ce2ca852b03fe4482335c92704c6144c45d44ab9312371a250c8cd094212aa333cfbd0a0e4342250c4a1119919960338082835703a40d5876a8ca3406c328825c8a330d1c28c41ab86de19c46cb86ef0dd60b74333825d0d8a18640d5466181d20e4c80d879b0ca309648c391850c3a01d2323c0e9072605d4108836d026202f463383b88ac708441b6938e809f19442b18049032e191c2b28581152e14741c292dd06ca2214445879f10ea200487787450e8e166454786df0c9e013c32ec9311515013e1258b01009e2a32323c19718aa165428e87070cba20343b08fa30a56191a32ec38525ba222c40085810a3a15942cc8a950cb3127c5464657950e2a3c36b8a96819f033c7ca4653817a2202328c0490c93065c54845338a662a3a2c1c58309321d6a31bc12d0bf704a403180888b1b04a4946812c872f19541b183968af7050c70045638092252223bc36f075508ae115822908dd0b1e3868476809301240d185630c922ac41638ac3157223d44e087750b1a17ea163cab506ce0e342ca880f071a16541638ac304fa2a622b1c0490c6e2ac48fa8fa30ac62ae42ec8abf157615ec5594563a3ea3e8c55d8ac51566158c9998365110a222c2f2879f10ea200455e86a112ca013c36f864f04962ada324c0491281191e38a91208c6f01242ddc1a31569116e2e290988093012422d8acf15a616142b28ad7093e18da22dc5bb0092116c1138acd0aca2b3c5698567092618de28e875a88b718dc8fa804915a616042b28385159e2b6426283650a3a22143ad879f10ea12643a3874521de2b2c32786df15a2092c22d8acc8c6f01242ffc1a3159117ee2b086a88b77012449e4591899a21846b344fb8c6a32aa23bc31726050ebe348890c86b3157409641d98aca12f428b814502e311dc28440498b2215940d1817103b20122172c44705c907662c183af098a222c40084fb03b20e141b785950976365c3388af30dbe0d6457a44fb8b06165457c876d093e20cc48943af8b0647d4262888b10020ebc3ba859904e20efa1d7d1f5071a131444588010b06165416383af093e13e61328aac875f16648fa92e304d60efa163c3030cf20b1c9e4404982e216440d1804885cb4e0c27c84848093160c2b2804915f60d94262888511161e7c43a8801219a1d1c3a28af30c9e1b7c0278aed0496076657781d915e9092e2bc8cbf079232cc2a889cb09e9013e2c184fa8093160c2b284c5111620040278049162a2cb40ecc4930d1901261b3838d07423e8c262888b1002221c8cd888510ea1e7c2b2817506ca1d1c3a2864f0dbe0764490820d049603346c781890a9214fc0ac82e5009207fa172c5830b32124c23e833d161d01262b28515009213c2125c4c511121f1434883850e3a267412541d9898a222c400888510ea160c0ec85990926099455141d9a5c64d1c28e8b0e809f0d9c1c684c505ca0e841888fa3110e1f640278aeb0e1209941d78aaf02b202f433a8ceb0319013e34884c5110a21d444487c505ca3e8c4458801070a0d9c2c1856506ca1d1c32781d9009e13ee1fe84990a4a16620ecc36509f6) (q (ReplayFast.packedGroup 6 0x83e032816a83ff065c54241d9832e2a5a0c4d1c71f2e01bc0c441af8a7612120d6c67909c1012604c80ad009206ac56b85650a4a2b3a0d5c0130c8e02ba056c4590159058605e81338cf20dc48b740ad8aca147404c8707015a2ccc1f08b1e815b02640098707026602b41f08ae105c623140ac86df0e060c0c55d81ad154902b658e8ae905c623140ac86df0e060c0c56180ad155904ce38380990b02004c06a813311ea1d5c443862f063a4d52099c31d1586043c36f830309f1035607482fc8133004c04c80d50aca04cc0a2893b02c205a605e88f6828b065c37441338026026406a93c70aca1604024897301d21c0c0578a9b02560bf42e08ad9159e0d8c563879103b22214568879f10ea1a843a386df0c9e092c94140d58b2a2194009804901d204a42ff80bd015d026622c809900264f1c0cb8a9701aa2b14074870305fa05641718aea81ab004c9e38b1f0a3a15946958583110a2c2440c829b164e194c04ec265155d026604e809918aa0a8400985950ed604942dd80e905fa0352092c38522c1027615080130ce215f462a8227092602742dd80e90d4e04ac094854b05fa00ec45987150e0e00141118008813b004c1508c55044e124c2be86710b02083c2b281a30a3a34ac3ef888b013a2b6c4008af307220ec41568165031a16642a58af1093232fc5764013832e004a04cc1a315f5004e04c855f00262a2c54887710b02049454a84a90b3220e441d91451006119454641258026026454881ab06422a3c3748125152e1e2c3b083890d01004e0d580990b2a05d41c681450ac604cc02480e90e06159c00980af15a22b4c0b48ace826716540d78567035e1c0c07482a1071a165409981ff0a5607c414482f506860cfc39041af8ac6157c0ff8585094905160d5838d0f1605140d783130eb506be0d581450dd20e343c5839d0b2e1d3c3aa41ab8b2a219404c82e50d4e15fc2af8323035e1bbc2cc883b03561e7c32e80af0bfe068c5798ff9153d06be2ca81a30901026604c83bf097606bc1c58a8b152a12a454885810ac216543bf81f10b321c1c18885cf107906be2ca81af0acf1c0c074838b0ece07c49549023138e0a220d7c70301d205d41c5801305121c0c1c5859503e205d4074801306d61a9c2a68987035d12ee1df80990b2a2194353857f0ac6159422981ab0d190efe04c8565094a09c42b183bf0b0912965618abf15762704252449383462a7a229c1a315e90c8e0d18aee81ab0c8c3e087071c59026606a80990643051476f8a971516257476f8a9715222a2c2ec85951fa60c443bf8a8d26b6124c37285f915060c8454241459dbe25cc057814515b22b3456787cd153505164b9870301d20a2476f897308a625e4343814488a72aa458c8b2d0f9a2c3a0a2c453028a147418e86f2828b12ec0a293468977176458f89bf0926147435444538ace17645518aa509762aba04cc59510ca0354353854d0e0603a41c9817508a6197405783730252255404c87f28cbb1c0c0ac86a70afe03a41c982110cfe04c412c8687039601c448b81650bfe068c57a8adb0e1e0a3c91f44538e0603a41c981750026114c05785fe88a70a840ba839301d21c0c00986ef0686068c9e18a9e8027084400989b281ab114c17280d50cba0c4a378c0e52652019409543138dd21bc43aa83850626458458a431389262a941898b1e8cbb47d432e40d585ca114c37485650eb62a2c53f8a8102aa083c06a8a970f161dfc1c485f915091d6e8fa839c85cb1bbc17244538dd2114c2cb86ef107e1d5432e874f86d20e341d083110e9d1d5658c8493161d1d3e379849326ba2c7a379d35d16291bc655c849315751bbe0d1891e88a70b9441f839d8dd215942b384530dde2c641ce8b2c8ddf14742c2c3850ace166441c91450eb621043ac4453958a114c55f42e58aca068c5778af50b0a2ad457886910eb60b9426246e9809e012454142e5910a22243bd82e48ce719d40d985e5017a1e7223fc70f08fd15e60cb8a94830315e40c043458af20d12130c35d04c10b361c7936c826747d409941d18ad20742139c6a504e50ace16682b28a2719b428946618b124daa247c515091d179611392c28943128401345638eea009a0a6c6f3029902e605c85628abf157c01345d98bb2009a027c2a1009d14f605b853c8b9f1de49814125828e049229fd3330fa6490a299c62110b5149628e898a8a333f0487d84ff21b5145e111908e8977124c2294313841e0352171c313051e0b8a172c58105c912be1538d2a894b14741f042a7854e221224fc90f0d221a2452b44598e0e147418e85ce888f0c7494243ed9ab621ca1f0c49f0d121aa20a2d2a310e5049628b83ec815f15940b092f3024a159c0b081a315ea2bbc5788a9f0a3a02bc22387070926166422c814510762bec57987fd2272388a0d5c7750ace20e441d91451006068c57a8af915de119457841258542013c0b0859510ca03a409282fd0e2a06ac25784c10cd614bc29284a522410496150804f0b2a058443280e90e0602841f085d7024a14bc292876d0c7e446c0d18af90c5a2bb2092c0bb010204921f0c59502c216143b684af0976068c28c83e10b32147457a44af8e2a19cc252c1a312210f8641c883b228a21d425784a507c1146657c849f15e10f8660983e1182112be4b38b9086c301d432642c5831a) (ReplayFast.packedGroup 6 0x150479842d785ae0a4c19345af89ce1fba2ccc40b19b5165e219863e8b2b4a2c18143bb89fa13fc7e342438b2a232412183ba88ab3efc7dd83ff1f69079622a84511dee3bbc0f28efa8b2b23242ca841707fe3ad22cacea5081642c22c2c3b30315160e2b889ce8a87150c36d44a58a864c42190c19506422a54404826d15850c8601283210dae12922c0c593105115e61b285710dca01220f8c76703e2271c1d3456b8ece180a2b3c17106ed142e2d392650b410fb61f6915c89ab1adc88744d189aa2aba1f2c62f0e0e44a2125c60304950b8e023812c82e309c406cc0d902e20f9440486a501ee1cb491a802707e61454171850b17da2f4c2688567093618b47d190ff17761904372910c8a171c1c2b5917517aa221443a915d22d22dbc2858bb685c72f945ef8bcf0c5a0b8c8ae916916e62ee4285c0bd1f461e8c09642e38e0e21cc43c91450ef21e443978bbf0dca24b20b8c2e3101205c45f342e381b20b8c91a8159101209fc55f42e381b21cb44048bed02e305c406c872d246a0564404850b02e203642c0923482e30364396858912c2033491a880917ba2fa41b2868902e20e045e0816505c624545ec42e390121cb45f4896107e614b42b680ab106105c640480d90e5a2fa45ee8961019a460c315888517b221d41f9915d12ca14b45ba864f017a11bc21a812c81b320240b88abd01b20f94404837b157e2aec0d78ab681b320241f28bc717961a9407b80d917920b8c0d78375031115ae352868901ee3e5c17143e58b261bf20b8c99302e2202455d41718af2164c0b88581031905c61c888090d4a03dc2c384bd004e0fcc3448e6d11461454443856b233605c41f2458182b215f63838661104e45d22bcc8091569159e38a8bd31146126c887450b84fe2f920d7c707035d135637286e317010f0665f854b0df90ede7fb82890ab50cce2dc8dda846f470434c405382ee014c073800b0aba009a029c33b07160e84048864f069a05dc19d838b00a60f049db8237017e17741db84d500da0ccc28581bd1f0e024432781750ace15e436587650b5115e69e2809102ea069c35988468acf155490182dd0e2a3272029c17902ea03c4048864f06764e6c2b3893f07d2014c048864f190a1e1a2b3c1750b510cce9ca8333001a0eda1f4c765204508f600583b7069a0cec048864f046e08f2199d39513760ccc1f445659f921d02086c10d1e19158e38a8e9a8ac30da467d40d78952035c25a455f91ce23a435886b9224514fe7eb81ed1ce1149605e867508dd147621b8041078513e620b84f88027004c5f040258026009202fc01300bd13e6009892289d3004c62044e180262fea25dc0131aed12e600985ae896b004c54944b180262aaa257c01316f112a60098ac0894b004c62444a1802612e224cc0131789124e0098c02891f004c591448580262eba241c013184912060098b6688cb004c622445d80262d4a22cc01315ed114e0098b8287c3004c56a43bf80262ff21d7c01316510ea60098ae6874b004c597439d80262cc21bbc01316090dc60098b8a86bf004c5d4435d802612d219fc01309610c8e0098a328643004c61f431380262c6a186c01316d106be34483e30a3e126c0d7407380e6019421f42ff9fd21c5c7f242e581d61ef2013c013004d0b8e1f1849b21ad0aa61c386890e0e06ba14dd0d11f2e3ef20d7c5870eba221c444919b0ef606bc284425f80ea097a144c73b0e7a0312109c27104da29920ffc2a90446089477641ef8026340a0ecc6bd22d102be037922a814715cc3df80a3090602ba0dac57509d106ae3d085fc8347147c67641a183de1cd2087c515021d065e0ca8b4082bb057459c416982d224243f1909f0e4a44b20b4c6df106a1f8c88c872b214105862b487ae828b11742478145135e105c863414588464e32082c01306bd0356082810b023a3952057cf31061902b62c5837681331c1c1c39356809f146c90381d0809334ec3a2401b980e004e0d18197003602bc00980d5009e05a404c804901d22b4c17e87b7015902660a280af013219220a2c145074a09f42bc414581aa013c00d873f12bd013e0578595009e219206ac14501aa006c1448abe81ab0514057801b032e01242578a80815f006c44a81a126f20354516801b0aca1c1c28e83e1146a058451287b70bf224f425084d7015d058697981a100363e8c49e831d042503560d08a21028a006c257889480370a6c009801b013203549e38b2c81ab0a6c00d809908a5006e14d8013032e006c0b081ab0e06056417282e301aa02b20b0c29b03b2004c0b083a50b2a21940b4893b0afa0dac0cb8579269606dc32c80a680370a6c00d8049157e09c4595404f8092114a00dc29b03b215e400d827d0749006e2ca8865028a0d740278013017a0c0c33c801b16ba1b7c9e481ff062206d429f429b926a4bcc9bc838d0f16068451a85651462476c38383e1145905a60098169015d084e39f885123b6260206cc3af0535006e1c4836b017a19e418183a100364f241d4821301b225a409141ab8356013a123c21106da091c17f8234855b1c0c353854d02ea0ab2172c04915a50ab6441897c853325b414c40ad950a02b457242a7817a465a14cc175071e08441b4919706a602fc05b82990b6e23ec014429b979a1a245e44289854e131458c424b864a0232113c26308e1))))) (q (q (q (ReplayFast.packedGroup 6 0x10247d941478716008412540df84862c02029c5bd27ad00861c5819d01be45cc7e9814700a64d7c40480211f4606140e181b70dca2cca0e1c45b256506de18e8ff1055e06dc5da87f11761068e37286e71885037e0ce802107160bdc06f88990345037e188819d028e014c01086ff0386037c37293590a2a169c3b28aac83870674188805300421bfc1ad81c30dca073c0ce814700a620242b88a95055a2caa0e7c7650b4e14549ac41c3828e037e7d1819d07164d7c0c2802105ee2ccc3b280df049e169c45381be834746b48c541478d4a06741c5935f0042068c17b91ad0cf6051c30a83330abd051e3528146838309640e7825c83470e2c0ce83a106723f4c352935f004246b412d81d7028f1c442de88ab0c72157a029cfa300a606744048a8281bf008417b819d1f460e2c44c8765051e061412785a70c364bec0df40538042051c17b819d07164d7c37f8fa300a608743e7888510ea2b64013915d12ca433456b864f15a21d9414786cb049e17f430d92f511e5014e7d1805304222a6a029c19d07163e8c02988991535014e010814705ee0e2c12c805304b6186c1778fa3071646148c3828901be0da454d41479f4606748b98ad707163f4c9af880900421bfc0a38b55166e4574439914522ea2d420a3cfa3033a45cc56b8fd307164d7c01086ff15b2051c54d419d833a3e8c1f0419d833212d401086ff0f9e221443a9169033906660d18021071606648e981af8e064abc42541a3838208040ce414783864572058c31d07c10086010802504c20e72010cfa307164d7c05881471666009c56c8b2d137e22643b285e5155e169c2fe8b1f036e152401089a716120f8c805414787164d7c058814704fa2aba0a3c1471f46009c3e380bd002223aa0a3c0b107164d7c4048a9716120e1c58f81af165902c60588fa30346051a157cad7036e2d12147c38b07d21d9436383390b4e1b242f4825b0a52256431e41a3804e15c41b2880906220a3c5418ad30e0e4cbc442888710ea1de43a3864f0782068c565428f8ae20d9440483110dca0a3c1568b19070e45a443991452306454c59586870eca1b1c36485a70c9e18a428a8564855b1b94341428f8dca009c2b88a9126b6458428a851f065a1504580857b25990a362bb802484c302c413081990ae23e8c1f084b505720eba0ccc0e9033225cc17e898684c308040e0424f8d1e3e7c37d81e30dd9080639f8de683830e9413e84b083330e3c074932905ea212a0a3c1471f461cfc0588153071e009c0cc92a90aea17f41d385a7030a150c2a483390a5a00843e3854704b61eec8c2919108d610d436841998e7e1a140a984e107c23e3424741479f461cfc058868502a60c441c7839f0382138435088790faa0f842478261028e06640db8d0f1a220a348f784b0838302c43b2839f1f461cfc34281530ae20c441c781c115ae1b948c9887910fa1f543be8b2504c206640a38ff5051a344468783530442084455641c19f4615c418881c110122a3c568919311522c5a0e0c8090dc643344398879228a1de431787370a362a442c78b18830b070493b803f025904de1da8088804319ac29486850041041622d9280816304dc91c8339203e03341c7833706120564058836b011a093c0828201061a06143d4888b265e1192100c1590eca2dac0c287a911164cbc6234105849e080409b92390672407c066838f066e0c240ac80b1011a04143b2916910e61e940c28a94820b04dc91c833901620e3c19b8309203e033410083551fa63e8c0ac86e522d221cc43c87a50faa0614082831d055e0cb48b08480849f080409b92390672407c066838f066e0c240ac80b106d63f4c7d1824f051e42a40c2428f851e09f459f428f8d121a9431786e5063a427489390a6849f093c12b827d168d093e13e8bac840304dc91c8339203e03341c7833706120564058836b011a3e8c100876515ae093c5aa825717f1093e7d1808d04021d9456b813724720ce40588fd3049e09f459b424f9f460234100876515ae04dc91c8339203e03341c78337061205647e9824f16fe095e15a858e849f3e8c04682010eca2b5c09b92390672407c066838f066e457443987a5228a3e82100c13724720ce480f80cd071e0cdc184815901623e8c22e81850f52222c99783be826f023409a8201071e3e8c91c833706d60da418381d704ae009c127834305fa04ac0028137036e0f82127c7650aea04ac094803b0112461c8c287bb046e1bdc21a816884030e3c9724135849e04d20bec38f02f907d60fa820122020ffc86442018812100c86141f5a1b642dc20a90e8812b1a140a9809514b23de20f8d07320fe10147484013802616da0f7c0bd004d0676012839c802700941ce827d071a009435282010ad607c400982ad0d4e1c0c1b8835f090a114c2bf81590d1207bc1478365033a0ba410681cb109507c63528025071a07d425780e903e21c0a100c0250d4a090400981f5090a0e143b383a322c2114a0fac0251285004e352873f0ece488435280f7002607d41af84af098a221443a89650d6e44420fac31322ba21cc8a284c5108612620f4c1e91cb23d040f38f3283d307d472981e91ca107d610081f48bf3173c2048ecc8bb3029c9cb929f1cfd173e24385bb083e101c75a45bb884610843804487890e4c04212840f21a516de14284588a83) (ReplayFast.packedGroup 6 0x77e0478393064a135c0e1c0e9058906be0478393017e17041624199897606ba074cc530b820302043c08701d215d43c283268307060c77882231e0d060e1108225200903a6074808f064601ec00d83fd0e2a14bc9ba8ed281d3023c68e40b1833e2442043c0870246148c70580b0810f0ff44d3808f03860c8c074819901da0ff40c18087008200ec0ef418381d2066407683fd011e337c3ca803b08de1b0c0c141df939a045c77f84091df9070e2c980e907fa023c1c9869f031906267818117212503a60cc80ed07fa1a940e181df01d247240c441df81c61cfc0ef8fd3035d070e2c98575038616920efc08f0646364c95c41c3833203b41fe86a5011e06248e480e903860c8c07192b90e7e1dac7e98d92838706640c483fd01da47243af808f10a21c5438381de83130ff41c9818909ee16640e1907e835f006c1d6419987fa023c0cc8961278e21444d3801b0e2a0c4c1fe852f0e4d06660478393033244fc1914199872644fc3a9414d8b7e08e2091c31f062e2b6a074c1f123723a342059070818f0dbc3af83aa814311040508022811f202400983a501d20e4c3818159011e25cc0cc80e302460534063852b18a617043d189550192092c3cd86970d8213ec0e28721117e0d94134848e829b03a4095812306222024009808f0332038c07483a5003625cc1c9914b0a921c0c2698c530f46255470083c90a2a053444741239012023c0cc839307420ce4091408f81d21c0c0d785c1011d06be07482fd004d023e095870300ca202400983a5004a02241fe876b0976249c1fd808f0bae0c9c00d8e2c811f1c0c07480fb072609040478c53042e09640d782f5212a42ac7a3908b0c160b42100c351190207d621f82430045073e191873f050e038a0e5c5110a6e143a04cc58b0131070e211840b2101067626e88dc8047008c0ce8aec83471b8c024402386ee2c040d1856700461d9458340239602164c2d280230b4d068e580872d10a2164c0138b090a464cac5838515038621a443991690d4225948ae8acb0dbe193c55081a305a60b1c56e41c395fe4514580872d004e148c58385db10a106de33a86ca834715d491a838d0d2a16bc8cb8caf08e50676580827922ae159c13680271542455c55b8673160d04c678f8fab1f5e12e47d640c9a036353417a81cb02b20c440ce81310882068c0648d4d026211040ce82f500e206dc0ba85670b4e49242a281c312c20e341cf816f05da455493041c38b261a9428541b79a9a04c4220819d160103266a681310882067417a81cb02b20c4460080c90347120c23f849281930bd40b685930b4e09240988d4d0882067417a831102da068c2c087650191068e17a83268193309c61180c9185104c66a682f500e2348c68a865b02da3e6c6e187a307ea04c4404843b002600941d286c50e0a4c9a0cecd4d05ea0ff43d180a0830b020c04580690875060e845907d07fe42520aec01b0233046408f8ec8829b1b7c9ac414b8e0e28c209cc1a315ad048e1c5897a81c70e94071839d004e4f1c3a940e3873a009419140df868e377a06dc391173606340b288c681931b8c28d9358817300847e9832503de23da021c0210716010c1088fd301920ff402e832519a602e44ab871c8193010c7e9821106d20e2c9af880900422c042b985290dfa15042a6854f06a60324277813907d503261e783d1106e0aec2784043901203242948b01019214a406d9287028e1d941c5804306720e84064852901b618fc2cd80211012085c1a7834d26be037c094895500764c2412e918502461c540fa816d1f22038c48381850e0e060c4114123a43e119a071c90701c63d2c1ff8f5081c710542048f4881bf14a431f8251049a1c5410c83471012189c06f8957064a13040a680c481bf05b438a86d325d6139c09140db819214a4010880902da010c1a38147025604b44d380db0486139c02392eb12ad036e3b2863e8193010c10b81470eca202406f812b025a039c06d92b707a20f2406440df8a8215cc0108809028e0e2c02183390742085c10c876526be238c0b6832505661b4c4ab8029053e255432880670c7e0f4c33e8b010e2a0b24318872101be414487490e71f760b7c0ae40df880e241a06dc9a70c7e2c04050c4870b9e16ec2fc8eb28087009c01081470e2a010c3b2838b26be202405084c102da1b4c06d80bb0aba255c6bd812a81b71f1c2b9812d1af606741a2846d183a0ccc1bc40a18086051c3b2838b26be02843e387491af606742ae8345236e3072050c021101205b4021838b25d60cdc47740438ae6051c3b2838b26be202401080430142037c01e8d7b005205dc0a5813b01c60ccc8db81b709da166c294805d238a036c22484cf0e2a2c04091c12303e906de19992591919038e1c58d7b007a0f0404440df808604b40a380e3025614a402e80e70aba0e2c3da839f09ce1c3440491e701bd048e3838ae515222b4c84b8b2c8013002435584d481c7010c09580e7025a157409d814b071615cc0a3876526be0084995854d0f6a0e7c071925d236e13b2071c71511e60f04275863f02d1010e1c5804301c6039c6bd812281c7010c1c5935f028e1d942b98021025204b43868715007a255c044814b027614a419280e309d621bc0b440e389da449c21d404387160084021939f0192038c6e3419d80821c8a0c2c455082a)) (q (ReplayFast.packedGroup 6 0x4c2c986fd02a2128c075827701d21c540898f0e81d7258407580270b261bf43b187bd1f4604e48c280af0f764644370890082731a1409c910c81fb00d402480d7020605640b683b500421a6c1d58021004e1d8c00a80fd08de0f2492b815081fb0e2c3288021115612cc19984cf23821e4c332825c806b02e407e816d0d3608fc92686ad006a075411e822081fb08441b480d701720e2c00a86890206009c0ac81750b260af47e986fd05660bb40a8823106a6128c11a8dfb017e1f848d682771c05035e08c87670093056400a8027009205b407e84b510260c8c010802507b612a406b839d07063d6c3d386b7279903f60138015020601240b6838901fa00842d383a326be0e9c07b88f50a521a141b4913b04fa134207ec103004e005402481590d360df41d580270b4e150c29491a7086a054425180fc82a315f4517404980261c7c0244103861a038c7cb8159020605bc297801506561cb44b080cd0d12435c12791ad22fe201486d815121a505be00a832b0535054643a89bf0d6a2592081c0e31f2e0054195816d0206008400a80f711ea435a081c3b51f2e005434d91f701c60cac7a68eb102060aa450e404990260c8a00ac151146a47e40a883a5034e00545748b2b0b261cb45998269164a1bf41868707246a05644b08a35163a183419680e30396208443a86a121b60be4029918920fe1ca4869401585b60e940a881a70e5a2ccc2b88365071a164c6a1923512c205d451a802716561704629816f04d2012400a813f164a1b7c37e805d19be491c95c4151874a087c1198593163a2cac54a838706be2ba40a88ac300860a34592826916650d7e1d283891f464d7c56b9161166508ce10f83a5004e4cac28a83bf15ae3e8c574870904662c9437e804306be2cac561888723360d9c54a815116390d9e1d2923502b20f4c58e4233843e0e9401383bf15ae3e8c574870906ce4cac28a823316664334371887326b24514188930f07420e3454a43bf874a087c1198b3322d221cc8a2835f164a09a4595435f843e0e940218b2b1a562b0a10fcaf9074a009c0ca8a950e3e023c561835f043d09a61d2836522fa09a41df8a9486fb0df4954843086fb03dc07a80cf034e23d47b342b39fa625b41768220823b0cd497e4033823a1adc0194287850e03ec1be414d829a11ba143c287033e0ffa143c0fb060a03ec20188bd0722164c159818d02b2009c14385750b4a1d7c0cf8287004e2bec13d827f153e2bcc33a88d68803100408584058a32199c28084fd1f6d100620084050a02141c7a744058b6a3c82201c32708050a1e141828715f1100e08f80fb117a048c38a8707212510067a98f6109fe3c921ffc26f15690ff602a930c87eb11a41fa437d83260df21fac6c3028904e614381388493067c12443ef9d5a0aec75d43eba186436c1648ec887d33ae415d8ec687cf0a0c143827b17210f0e00683c287c74a1c306812a87a7038c0e543d1a5a61f721e7c7b125b90efe0ac923487774f3c99743ad8ad21cca0c2c18502890eae1da939b11250e7e00e8a8e86ef21c490d822d234d0dc610e8734809f013c877435f82ba1da2154c30d0551021607180848553038c19582a88387070c51a4085810a4342109c1f1042629420f1d05103c6400a1add04b03c63fea1aac3fd09410d3e1fe83e6867f0ff419f40238836008a1a6c41d00450cde20c802280f701ec011432d893a008a195c49b00450c9620b8022863b105401143178842008a186c51f00450c26208802285df103c01142e9881a008a172c40b00450b4e204802285a3101c01142c9880a008a163c40300450b16200802285770ffc01142b9884a008a15ac4230045089620f8022843b18c401141ad844a087200ec51b0039051e0a381ac81db470c07641a38ad2068a030c60f00c100ce01984f885670b9438d421384de084a157c6191de90ab69398024853304242ef428fa5c20092063c0c7023105c62f6851c802705c400940d981b2004a146c9b10049098636c802483a70a242a9406180c20fbc0e9425984f209b454c42518826008a127c48d0a721222125c8c3117a4d84428424983262d7a121c2b522a508961dd8fc30a0e4462110c21106d20e2c1a9421d9f76437c28090e883a305dc2ba855b0b26485a00ec01d03a21b8c2b4832b10364af210cc70b0045085e362855f146907c6141828704de2f3209bc065026d05ae0328d2322ce05aa0f7c95704b9077e035811482bb057401341cf8022006404441c38c5a008a0d6d09d0d6242320abc15711fd05760ae802514be16540d641af8c4a18640fa4199803e006407c408d804a1d8c046415d83de04b20a2c1450886008a0a3c6b90d5e424208cc025039d04261468577039d03b680d885b04b1038e1f18022818319d414c4095812a471a043c765028d006e38a801b011e1a94071873f10a20c8c1d4815d24ae1e44076888510ea020c95886e08037023c04386710cea030408c859306461dac00d8715222a046c0848ee309e63da208cc0870cea023c1c980e90319030604386750a46023c9cd8393023200ec27980c1003e12aa08cc7150036023c08c8322812b48ac6c183fa810f021c011808f072606bc0ef81c3117a048c0cc8593227e0f04939871501d6177406084d7012a1c1c08c41c3811e0e4c7e981c283331a94071873f0331) (q (ReplayFast.packedGroup 6 0x34485f4103a1aa0b2476141018dca254a07ec0fd05760b9475340fda1660c9475b40eb8d9202bc0fa40e985ae0ca206bc0d71d3a425417282b521164b7c85140db81d2036c192831d1d2903a68398e91069a423206dce8d056a41d206bce9d20fa0c9484a40d185920c9486b40c1879214a498940b99d9e0b9487040ab9f3a39940f38fa6811b023486c8ec705924302054d0fd064a3b5204ec31d069a3b0a04cc5e30bce42f2018c0a7006200e4750408d811a42d41728eaa811b0c941f4405f9352054c4688f78809f013c2c9932b07220ec40c6852d02ca0d12027c593072244fc0c681650ad9012630b82d8806b112c2c64021804e00849e3801b0a46009413a802700424f1c01288510e0e006c3b28523006a0e8c38a816d222a047c02f4035804e00849e3802510a200d43f881931445009601a80270042006c04380250a0a009c0128087278e012404e8ac480931c1c3b285a70a2a45cc188815a806b00d40138021278e006c3b2852315222a5c383804f143a021c2d3804902aa2a3c8b085291506038c1f183a30e2a43d2027c02700424f1c00d8523152e2a443838765009e2a0c1d18715023e4452027c57106ca1c1c01386e522c245a4197887310f221ec43e91450ef21f0c3be88310d0e1b1c36493d30c9e18a453f8731015205fa01ac02700424f1c00d87650a462c645468b1f22e6169c18885150e0e45f49978b17110e14a43bc8370804b19d43b281aa8043006c0138575002a00d491a8025151a00845528503163e0d942b88193145a02e405e88f50b1a03044e74021803600d40128b19009e48d45468015011a2c7c8ae8873228a1e440c98ae1004228b2046c01b006a00940279235151a0a340c98a2c809f00541358aba804b005400d8025009e00d491a808d0caa0d9434482810b062872046c0150036009402780db006a48d434487071062221c3bc8275006e1d8c36f828100be02342e38447144502361b5801b0ec600dc013857502024c74895405f8e2a137c7e5404f804a006c00a8689009e454c442888710ea466c135805f011a0084021915d165a2bac2868b26811b4574562405f803600dc3b1828d011a1b7c2d38abf0622145404c404f8036009401a9235002a2a440278a97006e1d8c146808d0dbe169c02f8a80809f0fb48ae8a8510e600848a284c51501009600d8035246a00540138575004a013c53f8503017202f454b81550b1a460c055929c809f005400d8027004a1a2401a92350aea454c4428875009e2aa428180b9017a2cb42c689650183193c94e404f8036009c012804f006e1d8c281828d011a1b7c2d38a9900bf0c44087404f8036009c01280150d120e1c01a92350aea017c0278369017202f4094858d019a0b840cc8017253a4d440ab92cf1f4609c4559405f8036009c01280150d12454c4428875006a48d402180f700be2abc4b2864f07820aa202fc0bd02521634096809f036a47a405980e30656435a012c01b006a48d400a80270d120094281885100be287451b915322fa0aa42b88365110a28bc29482a480bf006c01a9235004e140c42880150d1212542518193152e20c4442888910ea1dec8668965151e193c083848b0432111465f4025943e064c53f401b81820ea4012839d00be12c4189801b07da005200dc0c10752017c2588025073a0d8c1d783130346123c00d82650951006e1d483af0f22222c3d4888723361f64013801b096a05b4274837f19e20f8406886d306461f1c071830d067903067d183e100be00941ce84b1062645e426284a9004209ec191402580be12c40138025278e044c191405f80be04641ce405f86260ebc02f80c10752008425483851f4645841f040c1804e02f41b483810f22221444488750f8a259432782a7047612a41068691039a16b202fc73f004e0c8c2d4838d00be15ac26b826f0951017e1d783230e7e0f8402f85a9018215e41d440c1804e030409284a8809f2abc1e78aa680930d940d18999009d00d601a83af01ae0c4a01ac015004e00d4024850310a2004c05c80fc8093036c009816d071200849af804881b72144518872d113501264288aa9165a2afc0098571072e2a4201ac0eb006a056400a8a2d020605d41c685930e5a350c0898aa501b621cc8a280e91fa60bb4110805d0dfa0122074cd2b1575036e3968b1f06d215c41c685931a8625840ba9193219a25945678b170c9e1bf4159805d01d236f406d411385020052081c03501d628b40c98a8c81d700d400a801302da0e240108fa326be055458f9161159d012658f827f162d00d600a80270206035c01a80f7009203ac00980fd817a0f6c09440eb86d203a41c48689004e15d40ac80eb02ea164c4b0816502ce32bc37e8dbd022a054441784a31fee37ec2ad40eb8d1205641ed80cf04ae3d642518a1c809300d401380150206035c024876301d20e2407583db01ee0564089854b0b3604e41d591e901f904e609581290272486c21b855e82730ccc23483d0822700d401380150206035c024876301d20e2407583db01ee1a242ba81590b421bf407e812b02523e8c1a1820f087205dc09f855f0666118c661855b120e1ae470e40fd8d12033c3cc815081d715d40ba80130b261bf46578ccb08e216744558333076d03a60b68c53071a004c2c98c56806b005402480d70d12040c0ac803501fa) (ReplayFast.packedGroup 6 0x219a054c09d01fa0ad475b8ec305a202e42938c790056009c77082650152011c1fe42b5813a0ad475b8ec305a63b5215ac30f056a0b94873430fa1fa0c2486a40a99c9e05ec72e409d9e2a0c3c04e80a8861f0c3c18a928f1e2a07b48304315861e3a9c96f8ed4861f0c3c75383151d9e08947614315862a13941918edc861f0c3c15a82b921f20ad418a84e5220e0c8e3d593fc862b471c93d85b907850c3e15a90bc861b09940a94219844a0c5c76c416787d60fbc19282e5216d055675b82231cd5041e87582b51d79028e01380a305520c3a051c30d02aa456c08382a9250e021400986c5043e1a1c11d8013049e0084154821902721c1c418816721ca22145438a970cae0fe43cf83990ae2028a186c10702aa01042fd41c1871e070216bc32911960c9a042c08505ae45fa042c155020e21bc1548139061a041c0aa8041261221bc31f831504ba0fdc5a480851575018623d8060862b048411d86c305010c4e11f823a85af1b0411d4107820e04aa128c3732451065e0bb84c308cd041e0aa823b033204b404b915b04a209a41f180a10bda219c22682d70d4a1b040cb8107062607b4422904e862705542f682e5108a07b482a410781f63afc7678ed11d661914303847b06ba202c42b81070d263a0412085aa832f08ec16b823f025a05540cc825107c6028443380bd04d2456c1898315014e0c8c17781971d850c8e86a81978446065a18ac15506a204b2189c155025a09441f1823b05ae08fc0cc80a110ce02f4134915b062e0b4475b819704460d44735430f861a04e20cbc30d032e2e3a16bc3e30c7e0282128c25704620f620aac1550c7e055415e823b041f1b0c0d0c2eb004d054e010823b04c2054c107825103422a1a128c23b04ae08dc013825100250686013823b0342139c130815307c614540098af515e21c1c0718f7d02ce05ec3438f0922b61b1a0d0c2d7047609840a98afb05d6193c1dd8af482a708ec10783e30a2a087c09c81530e0e4cdc1cd90f5110e1c5417b87790342414a128c671061e1c4a107c249047608dc12b852c82cb05ac1d9820e807b497c269803d0722059426c415587c60552119d1d1066a462a0bfc6c30c7d0556128817e829708c4237846d0d86152c11940238046055401183131d460aec75940b18162052a189c02305ca0c9485742e98fce28d2162c0c505ba0d82128c251044a0ba2128c2c505a2094485842c5a1760b1486942e982fe0ba419b90ac860b0d549648e1a85fb0cac1968a3482f308c40bc916c858f0654290417f82fe42e485782d3218d05fe0bf90d1058e43da0bfc2bb063a437a00dc17f0035013e027801a8183030400d40e181c2006a081c1030035045608a801a8233046400d42ed86ee006a043c087003505ae0b5801a8147028c00d41d183a2006a175d21b00350b8e4de801a8087010c00d42e18782006a16dc58500350b66989801a85af150c00d42c98a82006a15ec4a500350ace285801a856316c400d42a987e6006a0dac1b500350a9e291801a854b1f8400d429b8f7a006a146d32b00350a063df801a84ff0ac400d427d8e3e006a13dc71b003509de91a801a806f00dc00d427592c2006a138c78d003509be935801a84d749b400d418b8316006a0c7c18f003509a6924801a84cf469c00d42658b36006a130c5290035095e2b9801a849f1d7c00d42498b26006a11fc765003508ee2d3801a846f169400d42358b42006a119c59f003508c62ba801a8027004c00a422188ae05743cb41bf8c9e02440df868f007e4b3c1498780815f4ab4057812a829b268c194814681b3097405e91b512ee0e3c94d4013804e0084009827101b20844175828502ba02f40a68a8715f6193c1b285710661087e010813901c62902009c0210026290209cc0210271086600d802707e6084e0108a408423184455a420d803615d4309823683b30a1c50f8279144d073620084050d7228d20e5c8b9003506ae3f282030df1069e09680bd1901049626691b31acd006e00d812483473b8488582e521e10496432801b0249064e7ef819283374c340ccc04105c5064e6a58c4f014105fe04f8097234d05be383869102cf0e1c2c5875d110e22248cd877b0a12072c29d889682b7092451a415787ce287c13e8a3482ab0c5c16882511d3d054e1cd908a824b0c14047845904da12a208cc75f02320a3a08ac5290a2a0084092811502a605545798195151e023c24b415582aa195c0ca917d15f50556013808f01c21ecc96e8885110e21d48cd90cd0cc22bec56281590b62099c19a834124322aba0a9c02700422c8457a8b2d032a1b8c8668a9110f203843bc8ae504ee0c5208ac125004204541308139895a2bd2070c39107620bf42d880e102ca0a7c1ac41258a52008445e8125022b009c3af84770229049609280210862008445e87070b12164c09c8afb219a21cc8a2881f0eb219841ba8d068273008445e86d7089d049601084bf15e5045601385290a2a04543af81198ce2150c90d84330d950456010811515e62c9c0ec8ad0822b008425e811515922bec4d4834a822b1b5c0cd8ad882270e7c54b41038ae614a427384dd09ca4d3207ec0fd0205043e1098285146903460688ec4820f1aac32282450c121a4a011c02321723a8417790ac8047041c01182c921a1041e75882c51d7d040e08190bc81a3)))) (q (q (ReplayFast.packedGroup 6 0x1e2433480110c424dfc05c8f9710a201840684101a51e02cc2ec80b109b6045c51a805d0586076207ed01901e31b142af801481cb1764085821681c717cc30040db850e02c451a40d783e2043a068d05703da238205cd37f044a081c47040b18bb2228435c853e801705dc005855d047902ae3b486d081534eac0548e69040e3faa054c1f903f63a52011c43d00450066118828907f6031400c84491a59027680e80ab0a023b6483281e7205d026e80d80a0813316f470b4095812a009c13e8212812b025411f8b19004e2bc411886d7162e29040088268812b093c58f408d88720a3203ec52d0145017e4d1808d0652009c03e8ceb0ce20304342813900be065432b408d849201f60138115051901ee13182c48097407402582b90155018618b8219044a1404732405d847e1b2202bc12d02562fdc037809480ab067c578405384920722027c38d02d9012e7318e61066e3992021c06d01e100ae29680118042004445e804304c2145410e804b0622268c0918293086209241c8818d1e5e00ac1308011011607d499181668097162439a8869228a207c3ac932f266a0dd45438249031a2bc40ac83d2808f010c00882610a2a28c40108a27063e4cdc10e903680870044018c707004222f2015c2610022022c28a84dd0056099402e8031047e093c01383d502f2010c218829b064e048c0588562808701ec5138a37063e08742b8826d020210c40ec8a2109ae288a018c02700220984021803100f6070a018c04300560994008826100ba0f5431f804b006248c4023404b82ea01260108430808f139c00882610c7e3c2c17e8a2c808700ac13284e70022098402e83d50c7e022c0218c731cb600c40bd8e4c8087098410e403189ba095c2ad8055013500ae010802b002209840458031251e1a3a018c043020e00c41728eda8087440c86e83091d9500c616981068057004427384e504c2022c2f6863d10ba186401587eb10ce010c08180308087095c19380e909220ed412482368057098431f85ed0c7a184c008808b27a600ac2d980319346035a015c2610bda18f4309863f27a621c400884e50c32139c1948b3525e2096c5214011804e09840088129025600ec0e7816b05b6022403380bd009e054c28a8021043e04e45208707043a00c48e7825d005500c60f190e900a60712015c52102de0842008c04f004e0984008833b0ab202441a4864f025a362c9ce80bd04021394021802101d1004601080130022009c130830d0a2a0ab4015812100c618dc0c087730332193c33a8c1d0dbe00c40478259264100c601880470e0e04e2023c1391482161c18f87f680632bec1b2874310e6451457a932f150d00ae008826100ba009c186812d06b203940738055009e0984013812d017a07d49918167058e011a008c04f02a6098402e8027089a0c3412b84c90022073c26186370ab602f4100819708c607d431f91cf0d4a08fc156932302ce00c4023804b064a0124150802a808f1c1c57a4031808e07d4053803101a206a404c82230c0a0a8c97686cd0d9e215404687770bd6015c37b404f84c20f8a024c047057611440aa83c71cd5010e186804300260f5427384dd09ca098402e863706a2119c05e82d50122268c67a8db11a7e0124155822316f5010e1ea830d09ba09849de804300ba119c0bc858d025a1bc4044404983660e541948261009200ac027819907c602a415d831d2101013e130804f0112019c266404f82a60994130805d072a036c096812b09ba119c0cb895702ea0b1a024c0a7072a0ca40a98261036601f436193230a2e2714849402b80ba18fc024819b0332404443385ed09ba054c0d9863d04ca1b0c8e7861920220c641ca8329009e07fc233802b044634fa027c395065206ac13681cf03de2a62024c319072a0ca431f86a5009e07f4296815300921b0c8e7824f2646027415d810500c10276025907a80c341c484490851fca421c84186050352179c367845104460a8a027c0490139012e31f86ff072a14b402481530d86473c03080e30652012c37f804f039e04dc13686110ede03f2025c3950652054c8e7863f0d860124095804f009602e403682f50da60d64013404b872a07b474f804b1d51013e027802681c714b40a991cf0c7e1b0c1cd8049013a073c071806701fb0d1401340e3a0f241dc024907108f602740e7830b059a40fc032816509c609141a2803b03ca2f5a030c395064e048c04e8e07039e348c18f8fa920e241e481f826d05be141c03040b99cfa0b9482440a9a0ea0b4c838409d813a0aec1928e8e813b3a341729070810b0454009404b88f62902023c2b5013a03f404283d704624c340238ceb0152012c11b40a98152027405c90d505de43e205cc0a9013a0c5c05c404b856a027407e808507ae08c4986804708e2155c0258059015200ac16880e305ca3c1c088818281c73c340bd8f80810b02a415a809d01fa00ac08d82e505de37dc87c808501c609940ce810c81c702740d140858236095c042824b01c628b208dc08504ae02a404e90d5062e092c08d8021144e28b417e85870e0e4cd40d18885110e093c43a919b146e14c494841838472060c50f4085813a03f415a802b010a0c546f0830e862b0ad4042809d01fa02a401582e51bee0c3e1688152833b011c433930d033a119a168c265033604b40cc84dd08ce) (ReplayFast.packedGroup 6 0x6c8af817c80370c9c091800f8806137c0984003809600fc00c800f008601442ee80630036000c1c9824700be0ce412d81570d7e19aa02fc001003200fc21d800f00960144031927f099a177400d80430006091c165801101d217c437a80c702ad01460008019007e10ec00780430096004408e8051064e0e3c149805f01061aec2f886f50e9606fa02fc03f0032003c028832704ba010c039915f0edd0146007825d023a012c00c84cd265a08b4099867507721da41c9837c80870ca4092400f80a2012c0338d3704ce152c007804300d2017c19c83c50cda19dc0ab405f807e0064025806700d20ca469b82670aae152c218819100be4ad4957813505f501a61c984308087019c165927f00860b5416785f1078a037415f4043864e0e3c17a81910861003e02580671a6e099c2a58665001e0b2c93f8051007e000400c843b0022010c105824d04a6017c034832703ae0782034c55705aa17c41bc8f350dea188c09180c7028e28d42b7818880bf053402f8014809f0d941ab8afa809700fc0008019010a10ea01fc0b90115006600c8037886e05c404580110145006601b8019007e09747038619071e097a01fc2310bba11bc133854b011a05fc11b4037846217a4479846f0bba00dc033825d007e473c11b403f8c6a083201bc03b011a022200cc2dd0419000e00d91488003012c01f83cb016600dc00c80690002000c0278021025a033a001c021009600fc01b801900d202cc0008625000602bc33c80b1825a036a057c2390026036a001c04b007e109c01b8019000633ac058400380320ccc025803700d200fc059862500060fc41e692e90c3a109c1e48001016a007c26380ae816b02d42188127046603e205ac24901631da4138403f809600dc00c80690002406c16c842f007d01a630b842925a611ba00cc03700960064214842d0295006601b804b00d20f2c04886250031024611880c50892089a00cc04b00d202cc000812f07920f2c01b809119d61fe400c4091809602c403480b3000207cc1948003025e0f241e58037084e09fc37a83cd04c618841f88091003e131c1738249077a0b5c9178b34812307cc001812f00520244057c2e7049204b42184091864e04fc09d849101d101a6025803700d204540a2406984ce10bc15e40378002012c2268091016e1a9401b8069085634dc2ee80fb000a406c9d88057860a07ec1ad403780ae02dc0108091006e000405493ab0652031c0578515002222f41438a1f04f2298457d86e30e0e0582057c057016e00840488037009605141e584690d8a0b745214057816e024402580af028a0f2402b40af809602dc0108091000202a419383290526004421380ef203604bc05d80b5046204ac057829b00de216c29980eb01f21b140d2826508c6197a05bc0910002012c05f80b6819f406c06d40bf885610bc01d8013030902de80d803e8163017411f861d0cd6034a049c2310125024602584290c2e08c40488093818a45043318638812310b421485e9012500de02580370122185c334842d0125024605e809100d234da049c8f30519024601b8001009608c40a28011203602448a0803f04de024c30e80c50d4629bc3378684812707cc05e80bf00ba10c41528326812319d401fc0b1002900de02580b30852406c01b8003800606e201bc0b30002012c21483cb203604bc1e4803700de0fc40628019042a06c401f86ad0ac203da01fc249017a10c201bc0b3000211a40258429017e02dc230901b017a00a491580370a92074407281e8806f012c213828c800300dc438803f045202f4234804b020203443a6830320220f341e584270166001c0008091013a216c2658093064e09ac4c282dd019d024e03086ad01ed024630e80f0807f00dc438804b0796013c1f8803e809f08c40628669207500fe01b804b020203441e684270166001c1fd922b25d200fa022c7690d1d00fe14088710e9a174c80882b7079a0f24000845f029e19d401f801f0a7a131c0bc8249025a03d433d8430807f0c0c014803f071209aa01fc231007e04fc0b682490ab500fe1648140806f012c08080d1020616e41f88f29008a193c116809104ce15442258037028a00fc0418f91053e46cc15482950282053c179816c806f16e41f88045045a3ca431286210c3a03f4217804f0602024c01b805d1be1024e08a812d02ad013e1168267089615443278091058619e40278329064e06ec0a782f3263600a2027d30b0cf6214407984cb04ea03fc174849f07c90116794846f05d6237402280930896071c0e28029056e1f5c0a082f3009e0c9a081c04b01fa04040688001046203142fa846f11e60bac1178559046a10bc1fd885b0206406c082822b0d5a26b2082c5f5020a11ba081c04b0462040406880fd018a17d423788f3046a216c1fd842f0582040c082c12b2735040e2fa846f01fa02f40de832900c209d4265869d0abe0ba207ec23101f904061188617085217bc06280fd88924504116826681c70af417640d180960344217901b1acd034615e901b1ace0bb4034842b036a49fa04ec0c503620712030c23f036d012e05c804b04123c54030802b0289012e78a8061251e4a1c3d58f97004200ac05188bd0096407404e8501066e0ae47564061a5be018405cc02b01450186059928f01fa456c2f980e30202013480881c500b2)) (q (ReplayFast.packedGroup 6 0xa42001c01b06520064164823b001a008c00d80090256039c0968097002e02e401a802f006e066421485e1005204e446a931b0006050c003828f0016007402c4037801204ac0738019256e02e201ac0b9006a05144d28290806b17845fb4031871e0fec8d880ed068e0692006c0b9010a0024095802302b2006c12080cd002e0af400f802f0026009c5208007051e0bac1218329001a11e4007402f8d8a004a011c023003600240958c77064e009c016c1a70355008e004812d0172004c36286c9004e02141fa4009801200b401180b9005a10e415e84370341002605c802d08720af421b820f001100b601680b900fe0fec2e28001004d00b601080090026093c05c8017004e021401a80070272002c02783ad00b1008e96985c50002088200fc12b025a01ac05c92b708d2009a00bc02700320aa2007c013004e0aa400380b9062604e400582110f8e013c3a880ad00b1003617c82f3019217b42ea9011009a00bc3a68871001e155409f800d014a077c093400f85c6327400083de801b1f5c640400b85162bea004c23b010a054c03e4007851e0c4c5438a97000e2a3c36b8138800f001c051802707921d4416c855d04760b8403f83f4800f0dec54191610271001605481ab0c321b040ee83dd071e025400282b10271001600282ff03f23a3c72f84ff1d2500160fb8203014e002c73540038002026439d85c5000600140048007079a21c4808800d08ea076c0ee803900da049c06b400d80020a5c1b6873b0b9617142de800d02be00fc2e681d300e201b4091825501b2003a006c3270b92477447685550db9002680d81f4800b000c000809901520ca419382f7000a02ac0ea873b0dd60dbc14e901b0f5a24040144005800a000404c80a90e76172c2e282c103ba005c055821b05320dbc01682f0800b000404c80ab0dd60c0a001c0010132172c2e285bd1ace0ca402286eb05320c0c00181f510b60fec095800d038a036a001c46910e202c2000c0010062004a000c01f000600240008023014217b4018802111e24efc002832701ae49040ab401f803e00c60048231046a00240108031014600ce12484308063000c0048001014218cc01185ed0122118403d80c504c60f340e5802104761c44360824f0c9a02742fb834706820ce401880e90066032c16b4033814238dc9d240318356331c0c9401f8c7e000c0048001014100260018001001207d4010801f003210c200fc24900060024000802b120200441188237003e001438c832707220a6c0c68ff702f1007e124817500560f2c001800900022404008801f0cea21c405480ef064e0b9c1c88ff70319007e004800304621b1416e801f1ace0c9c152929d0535007e105861f1986062a00cc0850055002600c8008801711ec73a4009802618fc2cb8021003e0014193800300621eec00a800b05ee06bc96980088017002c06b4019805610cc00c401f8ab201dc175400b8026000c0028329064e0e3c2e8829322b2055a002c037000a000c000803b003e00f40eb81d5001600fc9df82af25a60f2c019401f8006000400f861f03aa002c01f801f11e24cfc15784330067170c0fc8203014e00cc7f1403f83ea030c054403d871e359c0d582cd04b617bc30a80748077004c06b403990e240442348229017a157c4c2815a806f000c01b803901ee000c01b8039003e082c095827b086100e600a80390d62234c3c182af02e500e60fb820503d639d476b82af1d0900de0018001039611347488e8f006e3a64303847b0d620cfc606880b050647f451a8321069d00de7478e9111e2007c10580d51caa11f402d84b91d2a4cfc21982af1d2e3a3473486b7007212da00fcd671ee606aa002c013080628d41428a268007001400f8f9b0006349c0b5818a803f00141248003000208c413480370056020421c84350076007c2538c4f007e04f401e83271f3209d41c6871501ee1774313846f04ce19a42d1403d846209a4040803b027a092401e84350872133402085dd017a063c6cf8590808305d4094846f030e1e0201fc27d04ee062c3b483270bba057431d84cc8077059416d403784620014134800300560a9c118826901c210e421a8c4f064e149426680fd1f224cb42dc9266806b098427a4005807e010403f803b006e000c0008231023200142ee83db01f200d4060929d086a19d499683130272012439081630085001601f803b0082046401b8003000204a400280bd022a10ec27a80e308d21b147ff87210272012602f8656808300ec001803f006e349c21880058d4a113402e823f1ffe08ec0308513086a3e440028907023e015a01bc037003100ee0098048806b00d413340198c6618d404940038006008401d8041003210d402840198082000c01d804b0ce621c404780210002006405184f5079619ac16e83270652093c362838f0dea098c0eb872104b64bc409c81430226017e28d8059832a2bca020c0030076012c3398871008200642668067011210d41e483cb0cd60b7412786c50dea098c311816880a301040e780a301124c244ab8011254204746cd805901d1012e009803a808705240fd81ac8077008400180410002006404586650106291c21a83cb04ba019416e825d117a00ec0e09180807707340d6401b810e004a001c021009600fc0008019000611bc01d85dd1a6e09ec332825d00e6) (q (ReplayFast.packedGroup 4 0x1d2c237400980120052005c00900160aca001c0031179005e2518016803b002c11b401b80aa005e00b8026803300248d6401780160a3400b8019008e000c1ca88bd0012002c0018395146a28b40a881590c8609ca00cc003002e0e54218401780060084513401380160a32008c0090ed1003e39c878e801b002404c400b8042000c0194009800a0924004828d004d002608a802a800f0a4c1248391229600440ba80cb094e027c2ad86d51fee16f498a4005804210c4001c0b9002e000c3438013004e0214012811904760af400386bf22a632fc44288750016013c87780588007005c05c8009025604b404b800301f201bc0028085014100160128009025604b404b8017000603e403785ab0172004c0138085039604640d38139009239ba001c0b9010a000c011801b001204ac073812d0476003400e8019005e01e42e68c81001e004c0188004801f006c004812b003a006415e800d0c9a008c1c7825b03ae0a64001823b005e01e42e6804f025a320400b800b0482192c00982d5000e1b7c09c800f0a6a1a0a00ec00300460e3c004812b068e093406f830723c6009c01680a08033003415e8023071e006c004812b01ce02e412d81d70026009c3628635051e01ec1ac867304a1003611d800300460e3c004812b003e037c12d809b0c32) (ReplayFast.packedGroup 2 0x4e0014010800b0026000438a8391003208c400182610012006c00e82b1002e1a24008815905f215f4003909115e60c6c5684001801e002400a80170c5e00040069100802b008400d400f8042003a005c0210056002a007c7070005001e149800f00a6004c1b787390212001c1e68f1b0d16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34313 : (runProg 6 (evenMask 217) (s34313,get4 s34313 0) p34313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h20 h24 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,Z7532,(R u1 Z3 1)⟩,⟨(R u20 Z1005 20),(R Z4651 u107 107),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1820,(R Z5666 u107 107),Z1820,Z1820⟩,⟨(R u49 Z2578 49),(R Z6622 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z180,Z3880,Z7699,Z180⟩,⟨(R u24 Z1217 24),(R (R Z4923 u12 12) u76 76),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z1989,Z6022,Z1989,Z1989⟩,⟨Z2784,Z6811,Z2784,Z2784⟩⟩,⟨⟨Z357,(R (R Z4106 u12 12) u76 76),(R Z7806 u104 104),Z357⟩,⟨Z1404,(R (R Z5014 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2199,(R Z6204 u104 104),Z2199,Z2199⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6987,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z724,(R Z4438 u103 103),Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5436,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2383 45),Z6428,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,(R Z7267 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,Z7548,(R u65 Z29 65)⟩,⟨(R u24 Z1107 24),(R (R Z4737 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1836,(R Z5768 u107 107),Z1836,Z1836⟩,⟨(R u113 Z2615 113),Z6664,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,Z4000,Z7721,Z244⟩,⟨Z1307,(R (R Z4956 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2039,Z6066,Z2039,Z2039⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6840 u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z380,Z4219,(R Z7832 u64 64),Z380⟩,⟨Z1440,(R (R (R Z5036 u12 12) u76 76) u107 107),Z1440,Z1440⟩,⟨(R u60 Z2254 60),Z6256,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3060 60),Z7059,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4520,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5477,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6504 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3456,Z7316,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R Z7580 u104 104),(R u65 Z65 65)⟩,⟨Z1148,Z4779,Z1148,Z1148⟩,⟨(R Z1869 u104 104),Z5845,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6706 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z294 u78 78),Z4035,(R Z7745 u104 104),(R Z294 u78 78)⟩,⟨Z1345,(R (R Z4974 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u109 Z2115 109),Z6108,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2871,(R Z6857 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z455,Z4334,Z455,Z455⟩,⟨(R u93 Z1490 93),(R Z5216 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6360,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7101,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4556,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1734,Z5525,Z1734,Z1734⟩,⟨(R u113 Z2510 113),Z6544,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3512,(R Z7375 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,Z7618,(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),Z4852,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1957,Z5988,Z1957,Z1957⟩,⟨Z2762,Z6769,Z2762,Z2762⟩⟩,⟨⟨Z328,(R (R Z4080 u12 12) u76 76),Z7777,Z328⟩,⟨Z1382,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1382,Z1382⟩,⟨Z2166,Z6154,Z2166,Z2166⟩,⟨(R u60 Z2947 60),(R Z6877 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4382,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5269 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2331 45),Z6392,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3305,Z7156,Z3305,Z3305⟩⟩,⟨⟨Z988,Z4607,Z988,Z988⟩,⟨Z1765,(R Z5561 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z6584,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R Z7500 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,Z7536,(R u1 Z12 1)⟩,⟨(R u20 Z1009 20),Z4666,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1824,(R Z5694 u107 107),Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6632,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3884,Z7703,(R (R Z191 u76 76) u84 84)⟩,⟨(R u24 Z1221 24),(R (R Z4927 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2000,Z6030,Z2000,Z2000⟩,⟨(R u63 Z2795 63),Z6816,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4115 u12 12) u76 76),(R Z7810 u104 104),(R u16 Z362 16)⟩,⟨Z1409,(R (R Z5019 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2210,Z6216,Z2210,Z2210⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7008 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4448 u107 107),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5446 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6436,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3372,(R Z7286 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,Z7552,(R u65 Z34 65)⟩,⟨Z1127,(R (R Z4741 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1847,Z5784,Z1847,Z1847⟩,⟨Z2628,Z6674,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z261 14),Z4012,Z7730,(R u14 Z261 14)⟩,⟨Z1323,(R (R (R Z4960 u12 12) u76 76) u107 107),Z1323,Z1323⟩,⟨Z2044,Z6076,Z2044,Z2044⟩,⟨Z2843,Z6844,Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4227,Z7838,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z5042 u12 12) u76 76) u107 107),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2279,(R Z6264 u104 104),Z2279,Z2279⟩,⟨(R u60 Z3067 60),Z7084,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4526,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5483 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6514,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3465,Z7343,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,Z7588,(R u65 Z69 65)⟩,⟨Z1167,Z4804,Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z5864,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6718,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4054 u12 12) u76 76),Z7757,(R Z298 u78 78)⟩,⟨Z1349,(R (R Z4980 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6861 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z483 u12 12),Z4344,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1494 93),Z5224,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6368,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3183 u61 61),Z7128,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z934,(R Z4566 u107 107),Z934,Z934⟩,⟨Z1749,(R Z5534 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,Z7390,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,Z7623,(R u65 Z118 65)⟩,⟨(R u24 Z1204 24),(R Z4862 u107 107),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1969,Z5996,Z1969,Z1969⟩,⟨Z2770,Z6795,Z2770,Z2770⟩⟩,⟨⟨Z334,(R (R (R Z4091 u12 12) u76 76) u103 103),Z7785,Z334⟩,⟨Z1386,(R (R Z4998 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2178,(R Z6168 u64 64),Z2178,Z2178⟩,⟨Z2965,Z6899,Z2965,Z2965⟩⟩,⟨⟨(R Z559 u76 76),(R Z4390 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1528 93),Z5305,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),(R Z6400 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7172 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u20 Z993 20),Z4616,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1787,Z5570,Z1787,Z1787⟩,⟨(R u113 Z2549 113),Z6592,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3635,Z7515,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R Z7540 u104 104),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R Z4687 u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R Z5739 u107 107),Z1828,Z1828⟩,⟨Z2600,Z6644,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3974 u12 12) u76 76),(R Z7708 u104 104),(R u1 Z195 1)⟩,⟨Z1278,(R (R (R Z4931 u12 12) u76 76) u107 107),Z1278,Z1278⟩,⟨Z2031,Z6046,Z2031,Z2031⟩,⟨(R u63 Z2807 63),(R Z6831 u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z366,Z4196,(R (R Z7814 u64 64) u104 104),Z366⟩,⟨Z1413,(R (R Z5024 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2214,Z6224,Z2214,Z2214⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z7015 u64 64) u104 104),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z776,Z4464,Z776,Z776⟩,⟨(R u93 Z1591 93),Z5460,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6444,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3384,Z7307,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R Z7556 u64 64),(R u1 Z38 1)⟩,⟨Z1139,(R (R (R Z4745 u12 12) u76 76) u107 107),Z1139,Z1139⟩,⟨Z1854,(R Z5803 u107 107),Z1854,Z1854⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6682,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z270,(R Z4019 u103 103),Z7735,Z270⟩,⟨Z1330,(R (R Z4966 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2051,Z6084,Z2051,Z2051⟩,⟨(R u24 Z2850 24),(R Z6848 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u1 Z408 1),Z4239,Z7844,(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z6278,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7088,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4534,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5495 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2494 49),Z6522,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3472,Z7351,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,Z7599,(R u1 Z90 1)⟩,⟨Z1190,Z4815,Z1190,Z1190⟩,⟨Z1936,Z5960,Z1936,Z1936⟩,⟨Z2742,Z6734,Z2742,Z2742⟩⟩,⟨⟨Z309,(R (R Z4064 u12 12) u76 76),(R Z7769 u104 104),Z309⟩,⟨Z1355,(R (R Z4984 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2152,Z6132,Z2152,Z2152⟩,⟨(R u49 Z2901 49),Z6865,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4352,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1498 93),(R Z5239 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6376,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,Z7139,Z3207,Z3207⟩⟩,⟨⟨Z954,Z4583,Z954,Z954⟩,⟨Z1753,Z5544,Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z6564,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3553,Z7492,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,Z7688,(R u65 Z128 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z4870 u107 107),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R Z1974 u104 104),Z6004,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2774,Z6800,Z2774,Z2774⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4096 u12 12) u76 76),(R Z7790 u64 64),(R Z348 u103 103)⟩,⟨Z1391,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1391,Z1391⟩,⟨Z2185,Z6182,Z2185,Z2185⟩,⟨Z2991,Z6950,Z2991,Z2991⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R Z4399 u107 107),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u93 Z1535 93),Z5422,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6412,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3318,(R Z7207 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z997 20),(R Z4630 u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1801,Z5591,Z1801,Z1801⟩,⟨(R u113 Z2553 113),(R Z6606 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3644,Z7519,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R Z7544 u104 104),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z4715,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,Z5757,Z1832,Z1832⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3990,Z7715,(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,Z6058,Z2035,Z2035⟩,⟨(R (R Z2834 u103 103) u127 127),Z6835,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4207,Z7821,(R u24 (R u16 Z370 16) 24)⟩,⟨(R u20 Z1424 20),(R (R (R (R Z5030 u12 12) u76 76) u103 103) u107 107),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2244,Z6242,Z2244,Z2244⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7032,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z785 16),Z4515,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5469,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R Z2456 u64 64),Z6496,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3413,(R Z7312 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,Z7564,(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),Z4769,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1864,(R (R Z5824 u103 103) u107 107),Z1864,Z1864⟩,⟨(R (R Z2676 u84 84) u124 124),Z6692,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z285,(R Z4027 u107 107),(R Z7741 u104 104),Z285⟩,⟨Z1336,(R (R Z4970 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2056,Z6092,Z2056,Z2056⟩,⟨(R u24 Z2859 24),Z6853,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R Z7848 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1486 93),Z5210,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),(R Z6292 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7092,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z908,Z4547,Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5513 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6534,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,Z7363,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R (R Z7611 u64 64) u104 104),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),Z4831,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1945,Z5976,Z1945,Z1945⟩,⟨Z2751,Z6742,Z2751,Z2751⟩⟩,⟨⟨Z321,(R (R Z4074 u12 12) u76 76),(R Z7773 u104 104),Z321⟩,⟨Z1359,(R (R Z4989 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2158,(R Z6140 u104 104),Z2158,Z2158⟩,⟨(R u113 Z2933 113),Z6872,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4370,Z512,Z512⟩,⟨(R u29 Z1504 29),Z5254,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z6384,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7148 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4592 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1760,Z5552,Z1760,Z1760⟩,⟨Z2522,Z6576,Z2522,Z2522⟩,⟨Z3575,Z7496,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z7693,Z141⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z4879 u103 103),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1980,Z6012,Z1980,Z1980⟩,⟨Z2780,(R Z6805 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4101 u12 12) u76 76),(R Z7798 u104 104),(R Z352 u103 103)⟩,⟨Z1396,(R (R Z5008 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2191,Z6194,Z2191,Z2191⟩,⟨(R Z2995 u124 124),Z6965,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4415,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z5426,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),(R Z6420 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,Z7245,Z3333,Z3333⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R Z4636 u103 103),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z1815 u107 107),(R Z5630 u103 103),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2557 113),(R Z6614 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3651,Z7524,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,Z7533,(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R Z4652 u107 107),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1821,Z5667,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z6624 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3881,Z7700,(R (R Z188 u76 76) u84 84)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z4924 u12 12) u76 76),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z1996,Z6024,Z1996,Z1996⟩,⟨Z2785,Z6812,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4107 u12 12) u76 76),(R (R Z7807 u64 64) u104 104),(R u16 Z358 16)⟩,⟨Z1406,(R (R (R Z5015 u12 12) u76 76) u107 107),Z1406,Z1406⟩,⟨Z2203,Z6210,Z2203,Z2203⟩,⟨(R u60 Z3002 60),Z6990,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z729 16),Z4442,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2384 45),Z6430,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3352,(R (R Z7271 u64 64) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7549,(R u65 Z30 65)⟩,⟨(R u24 Z1108 24),(R (R Z4738 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1837,Z5770,Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6666,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z4006,(R Z7722 u64 64),Z247⟩,⟨Z1315,(R (R Z4957 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2040,(R Z6070 u104 104),Z2040,Z2040⟩,⟨(R (R Z2839 u103 103) u127 127),Z6841,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4220,Z7833,(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5037 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 Z2256 60),Z6258,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3061 60),Z7061,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4522 u103 103),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1654 u88 88),Z5479,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2484 u80 80),Z6508,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3458,Z7317,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,Z7582,(R u65 Z66 65)⟩,⟨(R u24 Z1154 24),Z4799,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1870 u104 104),Z5848,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2681,(R Z6708 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z295 u78 78),Z4042,(R Z7746 u104 104),(R Z295 u78 78)⟩,⟨Z1346,(R (R Z4975 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u109 Z2116 109),Z6114,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,(R Z6858 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z459,Z4336,Z459,Z459⟩,⟨(R u93 Z1491 93),Z5217,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6362,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7106 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4560 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,(R Z5526 u107 107),Z1735,Z1735⟩,⟨(R u113 Z2511 113),Z6546,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,Z7377,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,Z7619,(R u65 Z115 65)⟩,⟨Z1200,Z4854,Z1200,Z1200⟩,⟨Z1960,Z5990,Z1960,Z1960⟩,⟨Z2763,Z6772,Z2763,Z2763⟩⟩,⟨⟨Z329,(R (R Z4083 u12 12) u76 76),Z7778,Z329⟩,⟨Z1383,(R (R Z4995 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2175,Z6156,Z2175,Z2175⟩,⟨(R u60 Z2958 60),(R Z6883 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z537 u12 12),Z4384,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1509 29),(R (R Z5286 u103 103) u107 107),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z6394,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,Z7165,Z3306,Z3306⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z4608,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1770,(R Z5562 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z6586,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3620,Z7512,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7537,(R u1 Z18 1)⟩,⟨(R u20 Z1013 20),Z4667,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1825,(R (R Z5726 u103 103) u107 107),Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6634,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3885,(R Z7704 u64 64),(R (R Z192 u76 76) u84 84)⟩,⟨(R u24 Z1225 24),(R (R Z4928 u12 12) u76 76),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2001,Z6032,Z2001,Z2001⟩,⟨(R u63 Z2796 63),(R Z6817 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4116 u12 12) u76 76),(R (R Z7811 u64 64) u104 104),(R u24 Z363 24)⟩,⟨Z1410,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1410,Z1410⟩,⟨Z2211,Z6218,Z2211,Z2211⟩,⟨(R u60 Z3007 60),(R Z7010 u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4450,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z5449,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z6438,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3373,(R Z7289 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7553,Z35⟩,⟨Z1128,(R (R Z4742 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1848,(R Z5792 u103 103),Z1848,Z1848⟩,⟨(R u60 (R u20 Z2637 20) 60),Z6676,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨(R u14 Z262 14),Z4015,(R Z7732 u64 64),(R u14 Z262 14)⟩,⟨Z1327,(R (R Z4961 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2045,Z6078,Z2045,Z2045⟩,⟨(R u24 Z2844 24),Z6845,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4231 u107 107),(R Z7839 u64 64),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1468 29),(R (R (R Z5043 u12 12) u76 76) u107 107),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6266,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨(R u60 Z3068 60),Z7085,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4527,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5484 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6516,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3467,Z7344,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,Z7591,(R u65 Z70 65)⟩,⟨Z1174,(R Z4805 u103 103),Z1174,Z1174⟩,⟨(R u109 Z1906 109),Z5954,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R Z6723 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4055 u12 12) u76 76),(R Z7758 u64 64),(R Z299 u78 78)⟩,⟨Z1352,(R (R Z4981 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2145,Z6126,Z2145,Z2145⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6862 u64 64) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z495,(R Z4347 u107 107),Z495,Z495⟩,⟨(R u93 Z1495 93),Z5225,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R Z6370 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3195,Z7131,Z3195,Z3195⟩⟩,⟨⟨Z936,(R Z4567 u107 107),Z936,Z936⟩,⟨Z1750,(R Z5536 u107 107),Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6554,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3548,(R Z7397 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,Z7625,(R u65 Z125 65)⟩,⟨(R u24 Z1205 24),Z4864,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z1971 u104 104),(R Z5998 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2771,Z6797,Z2771,Z2771⟩⟩,⟨⟨Z340,(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z7786 u64 64),Z340⟩,⟨Z1388,(R (R Z5000 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2182,Z6170,Z2182,Z2182⟩,⟨Z2979,(R Z6916 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R Z4391 u103 103),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u93 Z1530 93),Z5308,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6406,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7187 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z4623 u103 103),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1788,(R Z5573 u107 107),Z1788,Z1788⟩,⟨(R u113 Z2550 113),Z6596,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3639,Z7516,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7541 u104 104),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z4694,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,(R Z5741 u107 107),Z1829,Z1829⟩,⟨(R u113 Z2602 113),Z6648,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3976 u12 12) u76 76),(R Z7710 u104 104),(R u1 Z200 1)⟩,⟨(R u93 Z1281 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z6048,Z2032,Z2032⟩,⟨Z2810,Z6832,Z2810,Z2810⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4199,(R (R Z7816 u64 64) u104 104),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u60 Z1417 60),(R (R Z5025 u12 12) u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2215,(R Z6232 u64 64),Z2215,Z2215⟩,⟨(R (R Z3047 u124 124) u127 127),Z7028,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4490 u107 107),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u93 Z1593 93),Z5464,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R Z6446 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3385,Z7309,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7558,(R u1 Z39 1)⟩,⟨Z1140,(R (R Z4746 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1858,(R (R Z5817 u103 103) u107 107),Z1858,Z1858⟩,⟨Z2660,Z6684,Z2660,Z2660⟩⟩,⟨⟨Z276,(R Z4020 u103 103),Z7736,Z276⟩,⟨Z1331,(R (R Z4967 u12 12) u76 76),Z1331,Z1331⟩,⟨Z2053,Z6086,Z2053,Z2053⟩,⟨Z2852,Z6849,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z415 1),Z4247,(R Z7845 u64 64),(R u1 Z415 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5052 u12 12) u76 76),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2298 45),Z6280,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7089,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4538,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5499,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2495 49),Z6524,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,Z7353,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R Z7604 u64 64),(R u1 Z91 1)⟩,⟨Z1191,Z4816,Z1191,Z1191⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨Z2748,Z6735,Z2748,Z2748⟩⟩,⟨⟨Z310,(R (R Z4066 u12 12) u76 76),(R Z7770 u104 104),Z310⟩,⟨Z1356,(R (R (R Z4985 u12 12) u76 76) u107 107),Z1356,Z1356⟩,⟨Z2154,Z6134,Z2154,Z2154⟩,⟨(R u113 Z2921 113),Z6867,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4356,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1499 93),Z5242,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,Z7143,Z3208,Z3208⟩⟩,⟨⟨Z962,Z4584,Z962,Z962⟩,⟨Z1755,(R Z5545 u107 107),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z6568 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3563,(R Z7493 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R Z7689 u104 104),(R u65 Z129 65)⟩,⟨(R u24 Z1209 24),Z4872,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨Z2775,Z6801,Z2775,Z2775⟩⟩,⟨⟨(R Z349 u103 103),(R (R (R Z4098 u12 12) u76 76) u107 107),(R Z7795 u64 64),(R Z349 u103 103)⟩,⟨Z1392,(R (R Z5005 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2186,Z6184,Z2186,Z2186⟩,⟨Z2992,(R Z6951 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z564 u107 107),Z4402,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R Z1552 u78 78),(R Z5423 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2356 109),Z6414,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,Z7209,Z3319,Z3319⟩⟩,⟨⟨(R u20 Z998 20),(R Z4633 u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1812 u103 103) u107 107),Z5601,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2554 113),(R Z6608 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3645,Z7520,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R (R Z7545 u64 64) u104 104),(R u65 Z26 65)⟩,⟨Z1091,Z4716,Z1091,Z1091⟩,⟨Z1833,(R (R Z5762 u103 103) u107 107),Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3992,Z7716,(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2036,Z6060,Z2036,Z2036⟩,⟨(R Z2835 u127 127),Z6837,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 Z371 16),Z4210,(R Z7822 u64 64),(R u16 Z371 16)⟩,⟨(R u60 Z1426 60),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2245 60),Z6244,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3054 60),Z7039,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z786 16),Z4516,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5473 u103 103),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2467,Z6498,Z2467,Z2467⟩,⟨Z3422,Z7313,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R Z7565 u64 64),(R u65 Z62 65)⟩,⟨(R Z1145 u88 88),Z4770,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1865 u104 104),(R Z5828 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2677 u84 84),Z6696,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z286,(R Z4028 u107 107),(R Z7742 u104 104),Z286⟩,⟨Z1337,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1337,Z1337⟩,⟨Z2083,Z6096,Z2083,Z2083⟩,⟨(R Z2861 u64 64),Z6854,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4326,(R Z7850 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1487 93),Z5211,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z6350,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7093,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z926,Z4553,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5515 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,Z7364,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,Z7612,(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),Z4836,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1946,Z5978,Z1946,Z1946⟩,⟨Z2752,Z6758,Z2752,Z2752⟩⟩,⟨⟨Z322,(R (R Z4077 u12 12) u76 76),(R Z7774 u104 104),Z322⟩,⟨Z1360,(R (R Z4991 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2159,Z6146,Z2159,Z2159⟩,⟨(R u113 Z2934 113),(R Z6873 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,Z4374,Z531,Z531⟩,⟨(R u29 Z1505 29),Z5256,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z6386,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7151 u64 64) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4595,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1761,Z5555,Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,Z7497,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3877,Z7695,(R u20 Z160 20)⟩,⟨(R u24 (R u20 Z1213 20) 24),Z4887,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z1983,Z6014,Z1983,Z1983⟩,⟨Z2781,Z6807,Z2781,Z2781⟩⟩,⟨⟨Z353,(R (R Z4102 u12 12) u76 76),(R Z7801 u104 104),Z353⟩,⟨Z1400,(R (R Z5010 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2193,Z6198,Z2193,Z2193⟩,⟨(R Z2996 u124 124),Z6982,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4416,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5432,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2361 109),Z6422,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3335,(R Z7256 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z4642 u103 103),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5633,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2558 113),(R Z6616 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3671,Z7525,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,Z7534,(R u1 Z5 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4656,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1822,(R Z5683 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2586 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3882,Z7701,(R Z189 u76 76)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z4925 u12 12) u76 76),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z1998,(R Z6026 u64 64),Z1998,Z1998⟩,⟨Z2786,Z6814,Z2786,Z2786⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4108 u12 12) u76 76),(R Z7808 u104 104),(R u24 Z359 24)⟩,⟨Z1407,(R (R Z5016 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2205,Z6212,Z2205,Z2205⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7000 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z750 u13 13),Z4444,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5443,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6432,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3353,Z7284,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,Z7550,(R u65 Z31 65)⟩,⟨(R u24 Z1111 24),(R (R Z4739 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1838,(R Z5774 u107 107),Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z6668,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4007,Z7725,(R u14 Z255 14)⟩,⟨Z1321,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1321,Z1321⟩,⟨Z2041,(R Z6072 u104 104),Z2041,Z2041⟩,⟨Z2840,Z6842,Z2840,Z2840⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4223 u103 103),Z7834,(R (R Z401 u80 80) u104 104)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5038 u12 12) u76 76),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2259 60),Z6260,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3062 60),Z7066,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4523 u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1655 u80 80),(R Z5481 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6510,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3460,Z7318,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,Z7583,(R u65 Z67 65)⟩,⟨(R u24 Z1155 24),Z4802,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1871,(R Z5855 u107 107),Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R Z6712 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z296,Z4043,(R (R Z7747 u64 64) u104 104),Z296⟩,⟨Z1347,(R (R Z4977 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z6116,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6859 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4338 u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1492 93),Z5218,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6364,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7120 u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4563,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,Z5527,Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6548,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,Z7381,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,Z7621,(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4855,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1967,Z5992,Z1967,Z1967⟩,⟨Z2764,Z6773,Z2764,Z2764⟩⟩,⟨⟨Z331,(R (R Z4084 u12 12) u76 76),Z7780,Z331⟩,⟨Z1384,(R (R (R Z4996 u12 12) u76 76) u107 107),Z1384,Z1384⟩,⟨Z2176,Z6160,Z2176,Z2176⟩,⟨(R u60 Z2959 60),(R Z6893 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z550,Z4386,Z550,Z550⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5288 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6396,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3310,Z7168,Z3310,Z3310⟩⟩,⟨⟨(R u20 Z991 20),Z4614,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1782,(R Z5564 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z6588,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3632,Z7513,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R Z7538 u64 64),(R u65 Z19 65)⟩,⟨Z1042,Z4668,Z1042,Z1042⟩,⟨Z1826,(R Z5728 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z6636,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3886,(R Z7706 u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1254,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1254,Z1254⟩,⟨Z2002,Z6034,Z2002,Z2002⟩,⟨Z2797,Z6829,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z364 16),Z4194,(R Z7812 u104 104),(R u16 Z364 16)⟩,⟨Z1411,(R (R Z5022 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2212,Z6220,Z2212,Z2212⟩,⟨(R u60 Z3009 60),(R Z7011 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4454,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5456 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6440,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3375,(R Z7291 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7554,(R u1 Z36 1)⟩,⟨Z1131,(R (R (R Z4743 u12 12) u76 76) u103 103),Z1131,Z1131⟩,⟨Z1852,Z5797,Z1852,Z1852⟩,⟨(R u60 Z2645 60),Z6678,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z263,Z4016,(R Z7733 u104 104),Z263⟩,⟨Z1328,(R (R Z4962 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2046,Z6080,Z2046,Z2046⟩,⟨Z2846,Z6846,Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4234,Z7840,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1473 29),(R (R (R Z5045 u12 12) u76 76) u107 107),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6270,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨(R u60 Z3072 60),Z7086,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4530 u107 107),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5486 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),Z6518,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3469,(R Z7345 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,Z7595,(R u65 Z71 65)⟩,⟨Z1186,Z4809,Z1186,Z1186⟩,⟨Z1924,Z5956,Z1924,Z1924⟩,⟨Z2731,Z6725,Z2731,Z2731⟩⟩,⟨⟨Z300,(R (R Z4056 u12 12) u76 76),Z7761,Z300⟩,⟨Z1353,(R (R Z4982 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2150,Z6128,Z2150,Z2150⟩,⟨Z2893,Z6863,Z2893,Z2893⟩⟩,⟨⟨Z505,(R Z4348 u107 107),Z505,Z505⟩,⟨(R u93 Z1496 93),(R Z5227 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),(R Z6372 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,(R Z7137 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u20 Z941 20),(R Z4568 u107 107),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1751,Z5538,Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z6556,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3550,Z7490,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R Z7629 u64 64),(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z4868 u103 103),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R Z1972 u104 104),(R Z6000 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2772,(R Z6798 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z343,(R (R Z4094 u12 12) u76 76),Z7787,Z343⟩,⟨Z1389,(R (R Z5002 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2183,Z6178,Z2183,Z2183⟩,⟨Z2982,Z6948,Z2982,Z2982⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R Z4392 u103 103),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u93 Z1531 93),Z5420,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z6408,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7202,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z4624 u103 103),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1789,(R Z5575 u107 107),Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R Z6600 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3641,Z7517,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R Z7542 u104 104),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z4702,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,(R Z5753 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R Z6652 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3982,(R (R Z7711 u64 64) u104 104),(R u1 Z201 1)⟩,⟨(R u93 Z1286 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,Z6050,Z2033,Z2033⟩,⟨Z2817,Z6833,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z368 16),Z4203,(R (R Z7817 u64 64) u104 104),(R u16 Z368 16)⟩,⟨(R u60 Z1420 60),(R (R Z5027 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7029,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4492 u107 107),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1606,(R Z5465 u103 103),Z1606,Z1606⟩,⟨Z2435,(R Z6448 u64 64),Z2435,Z2435⟩,⟨Z3386,Z7310,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z7559,(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),(R (R Z4747 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1859,(R Z5819 u103 103),Z1859,Z1859⟩,⟨Z2666,(R Z6688 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z277,Z4023,Z7738,Z277⟩,⟨Z1333,(R (R Z4968 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2054,Z6088,Z2054,Z2054⟩,⟨(R u24 Z2853 24),Z6850,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u1 Z420 1),Z4314,Z7846,(R u1 Z420 1)⟩,⟨(R u93 Z1484 93),Z5208,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z6282,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7090,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z883,Z4539,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5504,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2498 49),Z6528,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3496,Z7356,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R Z7605 u104 104),(R u1 Z92 1)⟩,⟨Z1192,(R Z4818 u103 103),Z1192,Z1192⟩,⟨Z1940,Z5966,Z1940,Z1940⟩,⟨Z2749,Z6737,Z2749,Z2749⟩⟩,⟨⟨Z315,(R (R Z4068 u12 12) u76 76),(R Z7771 u104 104),Z315⟩,⟨Z1357,(R (R Z4986 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2156,Z6136,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z6869,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4362,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1500,Z5245,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6380,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,(R Z7145 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z979,(R Z4590 u103 103),Z979,Z979⟩,⟨Z1756,Z5549,Z1756,Z1756⟩,⟨(R u113 Z2520 113),(R Z6570 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3566,Z7494,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,Z7691,(R u65 Z130 65)⟩,⟨(R u24 Z1210 24),Z4874,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z1976 u104 104),Z6008,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2776,Z6802,Z2776,Z2776⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4099 u12 12) u76 76) u107 107),(R Z7796 u64 64),(R Z350 u103 103)⟩,⟨Z1394,(R (R (R Z5006 u12 12) u76 76) u107 107),Z1394,Z1394⟩,⟨Z2187,Z6190,Z2187,Z2187⟩,⟨(R Z2993 u124 124),Z6953,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4406,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨(R u109 Z2357 109),Z6416,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,Z7210,Z3320,Z3320⟩⟩,⟨⟨(R u20 Z999 20),(R Z4634 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5606,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2555 113),(R Z6610 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3647,Z7522,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,Z7546,(R u65 Z27 65)⟩,⟨Z1095,(R (R Z4734 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1834,(R Z5763 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z6660,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3994,Z7719,(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2037,Z6062,Z2037,Z2037⟩,⟨(R Z2836 u103 103),(R Z6838 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u24 Z372 24),Z4211,Z7825,(R u24 Z372 24)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 Z2248 60),Z6252,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3055 60),Z7054,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z787 16),Z4518,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1639,Z5474,Z1639,Z1639⟩,⟨Z2473,Z6500,Z2473,Z2473⟩,⟨Z3427,Z7314,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R Z7566 u64 64),(R u65 Z63 65)⟩,⟨Z1146,Z4773,Z1146,Z1146⟩,⟨(R Z1866 u104 104),(R Z5839 u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6700 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z289,Z4030,(R Z7743 u104 104),Z289⟩,⟨Z1343,(R (R Z4972 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u45 Z2084 45),(R Z6100 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,(R Z6855 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z4331,(R Z7851 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1488 93),Z5213,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6352,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7094 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z927,Z4554,Z927,Z927⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R Z6538 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,(R Z7370 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,Z7614,(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),(R Z4841 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1948,Z5980,Z1948,Z1948⟩,⟨Z2754,Z6759,Z2754,Z2754⟩⟩,⟨⟨Z323,(R (R Z4078 u12 12) u76 76),(R (R Z7775 u64 64) u104 104),Z323⟩,⟨Z1370,(R (R Z4992 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2164,Z6148,Z2164,Z2164⟩,⟨Z2942,Z6875,Z2942,Z2942⟩⟩,⟨⟨(R Z533 u12 12),Z4378,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5260 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2329,Z6388,Z2329,Z2329⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7152,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z985 u84 84),Z4596,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1762,(R Z5559 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2525 49),Z6580,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3595,Z7498,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3878,(R Z7696 u64 64),(R Z163 u12 12)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z4899,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z1984,Z6016,Z1984,Z1984⟩,⟨Z2782,Z6808,Z2782,Z2782⟩⟩,⟨⟨Z354,(R (R Z4103 u12 12) u76 76),(R Z7803 u104 104),Z354⟩,⟨Z1401,(R (R Z5012 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2197,Z6200,Z2197,Z2197⟩,⟨(R Z2998 u124 124),Z6983,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z688 14),Z4426,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1564 29),Z5434,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6424,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,(R Z7264 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4643 u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1818,(R Z5638 u107 107),Z1818,Z1818⟩,⟨Z2574,(R Z6618 u104 104),Z2574,Z2574⟩,⟨Z3672,(R Z7530 u64 64),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z7535,(R u1 Z8 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4659,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1823,(R Z5693 u107 107),Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z6630,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3883,Z7702,(R Z190 u84 84)⟩,⟨(R u24 (R u20 Z1220 20) 24),(R (R Z4926 u12 12) u76 76),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z1999,(R Z6028 u64 64),Z1999,Z1999⟩,⟨Z2787,Z6815,Z2787,Z2787⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R Z4114 u12 12) u76 76),(R Z7809 u104 104),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1408,(R (R Z5017 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2209,Z6214,Z2209,Z2209⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7004,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z767,(R Z4446 u107 107),Z767,Z767⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5445,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2393 45),Z6434,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3359,Z7285,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7551 u64 64),(R u65 Z32 65)⟩,⟨Z1120,(R (R Z4740 u12 12) u76 76),Z1120,Z1120⟩,⟨Z1846,(R Z5775 u107 107),Z1846,Z1846⟩,⟨Z2626,(R Z6672 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u14 Z256 14),Z4008,Z7727,(R u14 Z256 14)⟩,⟨Z1322,(R (R Z4959 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2042,Z6074,Z2042,Z2042⟩,⟨Z2841,Z6843,Z2841,Z2841⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4224 u103 103),Z7835,(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5040 u12 12) u76 76),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R Z2264 u12 12),(R Z6262 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u60 Z3066 60),Z7082,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R Z4524 u103 103),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5482 u103 103) u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6512,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3462,Z7326,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,Z7586,(R u65 Z68 65)⟩,⟨(R u24 Z1158 24),Z4803,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1873 45),(R Z5858 u107 107),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),Z6713,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4044,Z7748,(R Z297 u78 78)⟩,⟨Z1348,(R (R Z4979 u12 12) u76 76),Z1348,Z1348⟩,⟨(R Z2133 u107 107),Z6118,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6860 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4340 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1493 93),Z5220,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6366,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7127 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4564,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1737,Z5532,Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z6550,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3546,Z7386,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R Z7622 u64 64),(R u65 Z117 65)⟩,⟨(R u24 Z1203 24),(R Z4860 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1968,Z5994,Z1968,Z1968⟩,⟨Z2768,Z6793,Z2768,Z2768⟩⟩,⟨⟨Z332,(R (R Z4088 u12 12) u76 76),Z7782,Z332⟩,⟨Z1385,(R (R Z4997 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2177,Z6164,Z2177,Z2177⟩,⟨(R u60 Z2962 60),Z6897,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z555,Z4388,Z555,Z555⟩,⟨(R u93 Z1527 93),(R Z5298 u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),(R Z6398 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7169 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u20 Z992 20),Z4615,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1786,(R Z5566 u107 107),Z1786,Z1786⟩,⟨(R u49 Z2532 49),Z6590,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,(R Z7514 u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R Z7539 u104 104),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R Z4679 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z5736,Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z6640,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z3946,(R Z7707 u104 104),Z194⟩,⟨(R u29 Z1255 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2003,Z6036,Z2003,Z2003⟩,⟨(R u63 Z2804 63),Z6830,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4195,(R Z7813 u104 104),(R u24 Z365 24)⟩,⟨Z1412,(R (R (R Z5023 u12 12) u76 76) u107 107),Z1412,Z1412⟩,⟨Z2213,Z6222,Z2213,Z2213⟩,⟨(R u63 Z3018 63),(R Z7014 u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z774 u80 80),Z4462,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5458 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),Z6442,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3382,(R Z7292 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7555,(R u1 Z37 1)⟩,⟨Z1138,(R (R Z4744 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1853,Z5798,Z1853,Z1853⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6680,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4018 u103 103),Z7734,(R u14 Z267 14)⟩,⟨Z1329,(R (R Z4964 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2050,Z6082,Z2050,Z2050⟩,⟨(R u24 Z2847 24),(R Z6847 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z406,Z4238,(R Z7842 u64 64),Z406⟩,⟨(R u29 Z1474 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z6274,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7087 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4531 u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5494 u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),Z6520,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3470,Z7347,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3811,Z7598,Z88⟩,⟨Z1187,Z4811,Z1187,Z1187⟩,⟨Z1930,Z5958,Z1930,Z1930⟩,⟨Z2734,Z6726,Z2734,Z2734⟩⟩,⟨⟨Z308,(R (R Z4062 u12 12) u76 76),(R Z7762 u64 64),Z308⟩,⟨Z1354,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1354,Z1354⟩,⟨Z2151,Z6130,Z2151,Z2151⟩,⟨(R u49 Z2895 49),Z6864,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4350,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1497 93),Z5231,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6374,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,Z7138,Z3206,Z3206⟩⟩,⟨⟨(R u20 Z945 20),Z4576,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1752,(R Z5543 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z6560,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3551,Z7491,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R Z7632 u64 64),(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z4869,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R Z1973 u104 104),Z6002,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2773,Z6799,Z2773,Z2773⟩⟩,⟨⟨Z347,(R (R Z4095 u12 12) u76 76),Z7789,Z347⟩,⟨Z1390,(R (R Z5003 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2184,Z6180,Z2184,Z2184⟩,⟨Z2990,Z6949,Z2990,Z2990⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4395,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u93 Z1533 93),Z5421,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6410,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3317,Z7206,Z3317,Z3317⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z4627 u103 103) u107 107),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1791,Z5577,Z1791,Z1791⟩,⟨(R u113 Z2552 113),(R Z6604 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3642,Z7518,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R Z7543 u104 104),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4714,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z5754,Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z6654,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3984,Z7712,(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2034,Z6052,Z2034,Z2034⟩,⟨Z2820,Z6834,Z2820,Z2820⟩⟩,⟨⟨(R u24 Z369 24),Z4204,Z7820,(R u24 Z369 24)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2243,Z6240,Z2243,Z2243⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7030 u64 64),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4498,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5467 u107 107),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u16 Z2453 16),Z6494,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3390,Z7311,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7562,(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),(R (R Z4749 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,(R (R Z5823 u103 103) u107 107),Z1860,Z1860⟩,⟨(R Z2675 u124 124),Z6690,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z283,Z4024,Z7739,Z283⟩,⟨Z1335,(R (R Z4969 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2055,Z6090,Z2055,Z2055⟩,⟨(R u24 Z2856 24),Z6851,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R Z7847 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1485 93),Z5209,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),Z6286,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7091,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u20 Z894 20),Z4546,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5511,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6532 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R Z7362 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R Z7606 u104 104),(R u1 Z99 1)⟩,⟨Z1193,Z4822,Z1193,Z1193⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨Z2750,(R Z6740 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z320,(R (R Z4070 u12 12) u76 76),(R Z7772 u104 104),Z320⟩,⟨Z1358,(R (R Z4987 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2157,(R Z6138 u104 104),Z2157,Z2157⟩,⟨(R u113 Z2928 113),Z6870,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4364,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5252 u107 107),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2325 109),Z6382,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7146 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z980,(R Z4591 u103 103),Z980,Z980⟩,⟨Z1759,(R Z5551 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2521 113),(R Z6572 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3568,Z7495,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z7692,Z139⟩,⟨(R u24 Z1211 24),(R (R Z4877 u103 103) u107 107),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1978,Z6010,Z1978,Z1978⟩,⟨Z2779,Z6803,Z2779,Z2779⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4100 u12 12) u76 76) u107 107),(R Z7797 u104 104),(R Z351 u103 103)⟩,⟨Z1395,(R (R Z5007 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2188,Z6192,Z2188,Z2188⟩,⟨(R Z2994 u124 124),Z6961,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4414,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5425 u107 107),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),(R Z6418 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3328,Z7243,Z3328,Z3328⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R Z4635 u103 103),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R Z1814 u103 103),Z5608,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),(R Z6612 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,(R Z7523 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,Z7547,(R u65 Z28 65)⟩,⟨(R u24 Z1096 24),(R (R Z4736 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1835,(R Z5764 u103 103),Z1835,Z1835⟩,⟨(R u113 Z2614 113),Z6662,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3998,Z7720,(R u65 Z233 65)⟩,⟨Z1304,(R (R Z4955 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2038,Z6064,Z2038,Z2038⟩,⟨(R (R Z2837 u103 103) u127 127),Z6839,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4215,Z7830,(R u24 (R u16 Z373 16) 24)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 Z2250 60),Z6254,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3056 60),Z7057,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4519,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1645,(R Z5475 u107 107),Z1645,Z1645⟩,⟨(R Z2482 u104 104),(R Z6502 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3452,Z7315,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,Z7578,(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),(R Z4776 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1867 u104 104),Z5843,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6704,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z292,Z4034,(R Z7744 u104 104),Z292⟩,⟨Z1344,(R (R (R Z4973 u12 12) u76 76) u107 107),Z1344,Z1344⟩,⟨Z2107,Z6106,Z2107,Z2107⟩,⟨Z2868,(R Z6856 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z447 65),Z4333,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1489 93),(R Z5214 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6358,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z7100,Z3158,Z3158⟩⟩,⟨⟨Z929,Z4555,Z929,Z929⟩,⟨Z1733,(R Z5524 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2509 113),(R Z6540 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,(R Z7371 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3824,Z7616,(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),(R Z4851 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1956,Z5986,Z1956,Z1956⟩,⟨Z2757,Z6768,Z2757,Z2757⟩⟩,⟨⟨Z325,(R (R Z4079 u12 12) u76 76),Z7776,Z325⟩,⟨Z1380,(R (R Z4993 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2165,Z6150,Z2165,Z2165⟩,⟨Z2946,Z6876,Z2946,Z2946⟩⟩,⟨⟨(R Z534 u12 12),Z4379,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1507 29),Z5264,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),Z6390,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3304,Z7154,Z3304,Z3304⟩⟩,⟨⟨(R Z986 u84 84),(R Z4600 u107 107),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1763,(R (R Z5560 u103 103) u107 107),Z1763,Z1763⟩,⟨(R u49 Z2527 49),Z6582,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3596,Z7499,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z174,Z3879,(R Z7697 u104 104),Z174⟩,⟨(R u24 Z1216 24),(R (R Z4922 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1987,Z6020,Z1987,Z1987⟩,⟨Z2783,(R Z6810 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4104 u12 12) u76 76),(R Z7804 u104 104),(R u24 Z356 24)⟩,⟨Z1403,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1403,Z1403⟩,⟨Z2198,(R Z6202 u104 104),Z2198,Z2198⟩,⟨Z2999,Z6986,Z2999,Z2999⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4434,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1565 29),(R Z5435 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z6426,Z2382,Z2382⟩,⟨Z3341,(R Z7266 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4644 u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1819,Z5645,Z1819,Z1819⟩,⟨Z2575,(R Z6620 u104 104),Z2575,Z2575⟩,⟨Z3675,(R Z7531 u104 104),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34313 ok34313)
