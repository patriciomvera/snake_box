import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s25343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154966773776) (lf 57349) (lf 57349)) (node (lf 131404458746023) (lf 16846094424) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002018649834406084) (lf 9076843009546522525732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 974963)) (node (node (lf 9597722763) (lf 100067638165556) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 1098953083653980168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 8707836088069808390212) (lf 6510321741) (lf 6510321741)) (lf 3449251)) (node (node (lf 117110136283269) (lf 963882476215304232) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292335) (lf 127552879132686) (lf 12819292335) (lf 12819292335)) (lf 16443580645) (lf 3391835)) (node (node (lf 1026915284114751620) (lf 8855401025763917086774) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315497029) (lf 9076626829067826954262) (lf 7315497029) (lf 7315497029)) (lf 139104396091597) (lf 13691805772))) (node (node (node (lf 7158066364012550996100) (lf 7084369458605781860368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 1130537660177088582) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881943) (lf 9003056034351061729318) (lf 122610110881943) (lf 122610110881943)) (lf 7986913337)) (node (node (lf 112711552868493) (lf 112163071557696) (lf 112711552868493) (lf 112711552868493)) (node (lf 532537) (lf 134149546344456) (lf 532537) (lf 532537)) (lf 778327) (lf 3309861)) (node (node (lf 1543675913) (lf 8855247897879028072492) (lf 1543675913) (lf 1543675913)) (node (lf 140750441922744) (lf 972858889278324756) (lf 140750441922744) (lf 140750441922744)) (lf 7986798663) (lf 3244397)) (node (node (lf 8486322024707295297670) (lf 9298167931624653324364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097415308) (lf 12348489760) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 62129856700463) (lf 16913031292))) (node (node (node (lf 11074183301) (lf 11543085096) (lf 11074183301) (lf 11074183301)) (node (lf 103915996881045) (lf 1130538762775740532) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 127556637229126) (lf 5973401685) (lf 5973401685)) (lf 1711436585663037532)) (node (node (lf 9731956871) (lf 16107044942) (lf 9731956871) (lf 9731956871)) (node (lf 1564861) (lf 9002677717688710758412) (lf 1564861) (lf 1564861)) (lf 140752589652184) (lf 3359035)) (node (node (lf 5973155873) (lf 8265060175009817395246) (lf 5973155873) (lf 5973155873)) (node (lf 15369609413) (lf 8781478922788425629716) (lf 15369609413) (lf 15369609413)) (lf 7584161833) (lf 3473789)) (node (node (lf 11611234443) (lf 1130531058946473992) (lf 11611234443) (lf 11611234443)) (node (lf 7583932433) (lf 140749836845088) (lf 7583932433) (lf 7583932433)) (lf 141303419363561) (lf 1008913531129298998))) (node (node (node (lf 11208351879) (lf 11543363628) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957911) (lf 675614713043927048) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 135255768875116) (lf 778323) (lf 778323)) (lf 210014103650366)) (node (node (lf 79724123619464) (lf 819754091852234792) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389107757) (lf 7969876222341210996748) (lf 8389107757) (lf 8389107757)) (lf 1925283) (lf 3227975)) (node (node (lf 6510092321) (lf 1008905279020580916) (lf 6510092321) (lf 6510092321)) (node (lf 15638143175) (lf 972859988789952534) (lf 15638143175) (lf 15638143175)) (lf 68727060930637) (lf 1008895936393117712)) (node (node (lf 846771849111306380) (lf 1130531059751780372) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309182611) (lf 107763145932836) (lf 16309182611) (lf 16309182611)) (lf 8389566517) (lf 131954482479182)))) (node (node (node (node (lf 1138821) (lf 864770297587630096) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260774) (lf 16846323828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 118758396592166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986896951)) (node (node (lf 13624270987) (lf 116560312827956) (lf 13624270987) (lf 13624270987)) (node (lf 4362543159) (lf 9002749773083725561864) (lf 4362543159) (lf 4362543159)) (node (lf 15101305045) (lf 9076870059731589120088) (lf 15101305045) (lf 15101305045)) (lf 3178761)) (node (node (lf 954862087049461892) (lf 117653516173352) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11806208975238779568160) (lf 7305739393590442262542) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15906676933) (lf 3408225)) (node (node (lf 30239724216359) (lf 1008911876090347584) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871749) (lf 828752495148040224) (lf 130305886871749) (lf 130305886871749)) (lf 139104127590573) (lf 14227767363))) (node (node (node (lf 4630585349) (lf 7527136352371890192400) (lf 4630585349) (lf 4630585349)) (node (lf 93091568025198314593337364) (lf 1130538760896692312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 127555697705016) (lf 118211661586583) (lf 118211661586583)) (lf 7852597337)) (node (node (lf 918828891648401546) (lf 123158187999296) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416630964) (lf 8707691939896383438856) (lf 12416630964) (lf 12416630964)) (lf 1827031) (lf 3326247)) (node (node (lf 3825475607) (lf 7896125292435443646508) (lf 3825475607) (lf 3825475607)) (node (lf 614467) (lf 91269397528596) (lf 614467) (lf 614467)) (lf 16577798375) (lf 3277173)) (node (node (lf 31338833174537) (lf 1135024762163740750) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302181903) (lf 15570108448) (lf 5302181903) (lf 5302181903)) (lf 131957436268774) (lf 864785697394393132))) (node (node (node (lf 1006706695) (lf 13690830888) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424759956) (lf 6789032397843495747592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 127557845188696) (lf 6510288981) (lf 6510288981)) (lf 141304224719085)) (node (node (lf 11745222791) (lf 131955623329876) (lf 11745222791) (lf 11745222791)) (node (lf 1564851) (lf 140746883858444) (lf 1564851) (lf 1564851)) (lf 106994141370981130044981282) (lf 3408193)) (node (node (lf 10330573028833030750228) (lf 7896161322331974303790) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1630279) (lf 9002893894868871446548) (lf 1630279) (lf 1630279)) (lf 131957033582820) (lf 3383707)) (node (node (lf 8633859947400709554314) (lf 1130484879725854732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513271052682756112) (lf 1071965570347876384) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 140753663541484) (lf 1008911880586788928))) (node (node (node (lf 13356032135) (lf 131952938975276) (lf 13356032135) (lf 13356032135)) (node (lf 135802505339063) (lf 8781325793804024987656) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 17181818990) (lf 1810643) (lf 1810643)) (lf 141304224555201)) (node (node (lf 9731932296) (lf 1008905279020367912) (lf 9731932296) (lf 9731932296)) (node (lf 12685058221) (lf 1153049057351761932) (lf 12685058221) (lf 12685058221)) (lf 1876069) (lf 3178833)) (node (node (lf 1351843) (lf 9298167918430513791028) (lf 1351843) (lf 1351843)) (node (lf 14564237449) (lf 6789140491931134230550) (lf 14564237449) (lf 14564237449)) (lf 110016824881924623630630956) (lf 11544059948)) (node (node (lf 8707709974640019669132) (lf 138004279394336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 129753378816036) (lf 48933972254741) (lf 48933972254741)) (lf 139104664576213) (lf 1080981565829988419)))) (node (node (node (node (lf 1138823) (lf 774698305979777040) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 1130533261190987832) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 134151559610406) (lf 48934106488855) (lf 48934106488855)) (lf 135805928259798)) (node (node (lf 24740152582155) (lf 138550545711156) (lf 24740152582155) (lf 24740152582155)) (node (lf 466999) (lf 9002758780282980319240) (lf 466999) (lf 466999)) (node (lf 16980353237) (lf 1153055660864077932) (lf 16980353237) (lf 16980353237)) (lf 3326217)) (node (node (lf 12282159251) (lf 1008922871206674472) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047669792) (lf 675621310113693716) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 15369543845) (lf 3539297)) (node (node (lf 88859811120685952352403462) (lf 8855401031261475225664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 1098968476816801824) (lf 121509793800333) (lf 121509793800333)) (lf 9298240007368016167084) (lf 14362894422))) (node (node (node (lf 4630814725) (lf 8855301925681393827856) (lf 4630814725) (lf 4630814725)) (node (lf 99517816152213) (lf 1130538761970434152) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 135252279214136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1693418338862694456)) (node (node (lf 25839664226315) (lf 116561923440716) (lf 25839664226315) (lf 25839664226315)) (node (lf 499763) (lf 1153022668803866632) (lf 499763) (lf 499763)) (lf 12986944728738600517664) (lf 3359023)) (node (node (lf 2214764553) (lf 8265105209906579554348) (lf 2214764553) (lf 2214764553)) (node (lf 1663171) (lf 108861583835156) (lf 1663171) (lf 1663171)) (lf 16040911047) (lf 3424633)) (node (node (lf 57728185999397) (lf 9298239993616737894484) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510207053) (lf 16509747232) (lf 6510207053) (lf 6510207053)) (lf 131957436235950) (lf 1135014320024813612))) (node (node (node (lf 4764852231) (lf 15033172008) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 5534689829625983565832) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 17181638744) (lf 123709622509781) (lf 123709622509781)) (lf 141304224653501)) (node (node (lf 18143082831881) (lf 138552827412566) (lf 18143082831881) (lf 18143082831881)) (node (lf 2056371) (lf 118756651761676) (lf 2056371) (lf 2056371)) (lf 1876163) (lf 3522881)) (node (node (lf 14966513807) (lf 8855446057362144362542) (lf 14966513807) (lf 14966513807)) (node (lf 12027736550504384708614) (lf 9003083046053221351444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15906726059) (lf 3506559)) (node (node (lf 11068532865973856059428) (lf 1130531059214909452) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839167571) (lf 140751984590880) (lf 5839167571) (lf 5839167571)) (lf 16577896691) (lf 954875284275494988))) (node (node (node (lf 1140924421) (lf 105564793733166) (lf 1140924421) (lf 1140924421)) (node (lf 100617327796375) (lf 747672307484590088) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 9002893914660080746552) (lf 1827019) (lf 1827019)) (lf 141304157438144)) (node (node (lf 12013723795) (lf 963870381587218472) (lf 12013723795) (lf 12013723795)) (node (lf 4362592303) (lf 891790796242812942) (lf 4362592303) (lf 4362592303)) (lf 7047258149) (lf 3375445)) (node (node (lf 1351717) (lf 8265006136212335362102) (lf 1351717) (lf 1351717)) (node (lf 118760544960648) (lf 6789149499130388987926) (lf 118760544960648) (lf 118760544960648)) (lf 132507057873101) (lf 13087653934)) (node (node (lf 61026049777679) (lf 1130531060959739942) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974708232082422267924) (lf 17181212708) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664461493) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 7084360451406527102992) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 1130531062973005892) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 9076626837863919976486) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 135805122822326)) (node (node (lf 112709673787531) (lf 117659958689846) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825639465) (lf 118756383326216) (lf 3825639465) (lf 3825639465)) (lf 6510338135) (lf 3457297)) (node (node (lf 14429642887) (lf 1135030259721961512) (lf 14429642887) (lf 14429642887)) (node (lf 106115624304824) (lf 9002686729286012026900) (lf 106115624304824) (lf 106115624304824)) (lf 7047274567) (lf 3211625)) (node (node (lf 819750800901554310) (lf 8265096220299510841420) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 828753594659684384) (lf 990904631520952460) (lf 990904631520952460)) (lf 9298240007367613317292) (lf 16107044931))) (node (node (node (lf 13221568645) (lf 1008885487811280912) (lf 13221568645) (lf 13221568645)) (node (lf 134702859493557) (lf 140754334613612) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798001593970114710) (lf 129755526299716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056435)) (node (node (lf 81605370723237347941498886) (lf 138552156323916) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 516139) (lf 1153056753664835592) (lf 516139) (lf 516139)) (lf 123709958095064) (lf 3424565)) (node (node (lf 5972860937) (lf 864786791201767470) (lf 5972860937) (lf 5972860937)) (node (lf 11953940561512599404548) (lf 134150351650836) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15503777959) (lf 3375485)) (node (node (lf 1400875) (lf 16845438984) (lf 1400875) (lf 1400875)) (node (lf 6510206993) (lf 972878680487821344) (lf 6510206993) (lf 6510206993)) (lf 7584211049) (lf 1080959575597277230))) (node (node (node (lf 10134560903) (lf 98967589650476) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407855638) (lf 7969660047360073564168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687700) (lf 135255500439656) (lf 123159866687700) (lf 123159866687700)) (lf 9335178535360133824700)) (node (node (lf 2214731789) (lf 1008900880973791272) (lf 2214731789) (lf 2214731789)) (node (lf 4362575917) (lf 135249326424076) (lf 4362575917) (lf 4362575917)) (lf 1892547) (lf 3293509)) (node (node (lf 14899724430) (lf 8265006135112823734324) (lf 14899724430) (lf 14899724430)) (node (lf 1035945575395639430) (lf 1153056754470141972) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9224444023324234301610) (lf 13087408144)) (node (node (lf 130303739125901) (lf 16845488142) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309199059) (lf 140753863868448) (lf 16309199059) (lf 16309199059)) (lf 16309182643) (lf 116553870327875))) (node (node (node (lf 9731907717) (lf 117659421818926) (lf 9731907717) (lf 9731907717)) (node (lf 9076653869361651925158) (lf 972852292208558088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 1153049060304551992) (lf 2056395) (lf 2056395)) (lf 3195139)) (node (node (lf 1220629) (lf 1008911876090232872) (lf 1220629) (lf 1220629)) (node (lf 516143) (lf 90169483231246) (lf 516143) (lf 516143)) (lf 7852564549) (lf 3408215)) (node (node (lf 99517413499013) (lf 1008906378532208694) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 135249997512726) (lf 15772262603) (lf 15772262603)) (lf 130307900154029) (lf 12886237248)) (node (node (lf 96218744414351) (lf 1130538757541249062) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007239381) (lf 9076626836764408348708) (lf 134705007239381) (lf 134705007239381)) (lf 1135041812513849524) (lf 112159850332176))))) (node (node (node (node (node (lf 90117) (lf 131951059927056) (lf 90117) (lf 90117)) (node (lf 131403384938639) (lf 16846225512) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 101166210285606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 974935)) (node (node (lf 11476770955) (lf 105565196386356) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 1107960283042938888) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 1153049061109858372) (lf 8389402717) (lf 8389402717)) (lf 3482023)) (node (node (lf 98966046916740) (lf 1008918473160097832) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564855) (lf 129751902421006) (lf 1564855) (lf 1564855)) (lf 15638241477) (lf 3440987)) (node (node (lf 1026919682161262724) (lf 8855446061760190873654) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5167947789) (lf 1153022669743390742) (lf 5167947789) (lf 5167947789)) (lf 139104396091565) (lf 639043))) (node (node (node (lf 872488965) (lf 7527091316375616405520) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 1130531064315183192) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 107764488110136) (lf 135804250415303) (lf 135804250415303)) (lf 7986815065)) (node (node (lf 112711552835717) (lf 12885540928) (lf 112711552835717) (lf 112711552835717)) (node (lf 466985) (lf 135249057988616) (lf 466985) (lf 466985)) (lf 778319) (lf 3162407)) (node (node (lf 3825393685) (lf 9297969755648862617644) (lf 3825393685) (lf 3825393685)) (node (lf 140750441906360) (lf 1062930883167911956) (lf 140750441906360) (lf 140750441906360)) (lf 7986798631) (lf 3309933)) (node (node (lf 31338833174565) (lf 963886874261880910) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302214727) (lf 13153894432) (lf 5302214727) (lf 5302214727)) (lf 7449731119) (lf 112155286634531))) (node (node (node (lf 13221666949) (lf 11677319208) (lf 13221666949) (lf 13221666949)) (node (lf 134702322458773) (lf 140754334695542) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 129755660517446) (lf 6510288983) (lf 6510288983)) (lf 1711436585663037500)) (node (node (lf 96216999387271) (lf 16912449614) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548467) (lf 82472767504396) (lf 1548467) (lf 1548467)) (lf 843877) (lf 3391803)) (node (node (lf 5973155849) (lf 8855355985369596788782) (lf 5973155849) (lf 5973155849)) (node (lf 13758931077) (lf 9002839851673342902292) (lf 13758931077) (lf 13758931077)) (lf 13282160193960349040680) (lf 3506557)) (node (node (lf 15772000427) (lf 1130534357481406472) (lf 15772000427) (lf 15772000427)) (node (lf 7584096273) (lf 972885277557686304) (lf 7584096273) (lf 7584096273)) (lf 141303419347177) (lf 1135007169977540662))) (node (node (node (lf 13355835527) (lf 116559775957036) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669491) (lf 82472499068936) (lf 135802102669491) (lf 135802102669491)) (node (lf 778267) (lf 17181802604) (lf 778267) (lf 778267)) (lf 1720439936224313406)) (node (node (lf 79724123619464) (lf 864790088797028392) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953559221) (lf 9076680866765797359628) (lf 12953559221) (lf 12953559221)) (lf 1990851) (lf 3293511)) (node (node (lf 53330676293649) (lf 7896161325630509187124) (lf 53330676293649) (lf 53330676293649)) (node (lf 14564253833) (lf 1071939182068498454) (lf 14564253833) (lf 14564253833)) (lf 68727060930605) (lf 327715)) (node (node (lf 1062952877763674276) (lf 1130533258775068692) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8929188018558074372242) (lf 108862657576996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7852433461) (lf 138546787237955)))) (node (node (node (node (lf 1204357) (lf 954842291477217296) (lf 1204357) (lf 1204357)) (node (lf 1071952929991475342) (lf 16846340214) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834291348) (lf 127554489745446) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986667575)) (node (node (lf 13624500363) (lf 117659824472116) (lf 13624500363) (lf 13624500363)) (node (lf 4362543159) (lf 91268592222216) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 1153056759033544792) (lf 15101305037) (lf 15101305037)) (lf 3211529)) (node (node (lf 116560313360516) (lf 123151745400872) (lf 116560313360516) (lf 116560313360516)) (node (lf 1441187619047702584) (lf 8781478919489890746382) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676901) (lf 3440993)) (node (node (lf 88858040197222780681601030) (lf 1080969471202017344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 891802890870751264) (lf 112713566560397) (lf 112713566560397)) (lf 130307497500845) (lf 14228676692))) (node (node (node (lf 4630618117) (lf 864770298527350800) (lf 4630618117) (lf 4630618117)) (node (lf 101716973740197) (lf 1130533264412213352) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164759) (lf 129754720993336) (lf 135804116164759) (lf 135804116164759)) (lf 7852597305)) (node (node (lf 918828891447050372) (lf 131954281152576) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12886417590) (lf 8781478916191355863048) (lf 12886417590) (lf 12886417590)) (lf 1843297) (lf 3457321)) (node (node (lf 5972959255) (lf 8265060173910305767468) (lf 5972959255) (lf 5972959255)) (node (lf 680003) (lf 8781397857995132813332) (lf 680003) (lf 680003)) (lf 15638257863) (lf 3252619)) (node (node (lf 57728185999399) (lf 1080987063388209230) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449862223) (lf 15838576672) (lf 7449862223) (lf 7449862223)) (lf 1080995317913796782) (lf 918841537910636588))) (node (node (node (lf 2617319431) (lf 639016) (lf 2617319431) (lf 2617319431)) (node (lf 9002839869819446395028) (lf 639585916024897544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 129756868477016) (lf 6510288981) (lf 6510288981)) (lf 141304224719069)) (node (node (lf 783705509597364358) (lf 138552693194836) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564843) (lf 90169349013516) (lf 1564843) (lf 1564843)) (lf 1892581) (lf 3440961)) (node (node (lf 10330573028833030750216) (lf 8265096203806836424750) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 47834057990151) (lf 9002902902068126203924) (lf 47834057990151) (lf 47834057990151)) (lf 7449976939) (lf 3408255)) (node (node (lf 1417261) (lf 1130494775330652172) (lf 1417261) (lf 1417261)) (node (lf 1513271053890732048) (lf 140750776483872) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 140753663541480) (lf 1080969474624847936))) (node (node (node (lf 1122313) (lf 138550008840236) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 9002686722688942260232) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 17181868148) (lf 1810635) (lf 1810635)) (lf 141303419248833)) (node (node (lf 1543675923) (lf 1135006070465789992) (lf 1543675923) (lf 1543675923)) (node (lf 16980091061) (lf 9003074034455920082956) (lf 16980091061) (lf 16980091061)) (lf 7315726437) (lf 3211601)) (node (node (lf 1368227) (lf 9298239976024551850036) (lf 1368227) (lf 1368227)) (node (lf 15637979273) (lf 7305649325995941199894) (lf 15637979273) (lf 15637979273)) (lf 110016824881924623630434348) (lf 13087637548)) (node (node (lf 1062952877763625100) (lf 17181925408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 130852890460196) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576181) (lf 1135039060579942512)))) (node (node (node (node (lf 1204359) (lf 7084333429808762830864) (lf 1204359) (lf 1204359)) (node (lf 3691421747) (lf 1130534360702631992) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 135251071254566) (lf 65426915254295) (lf 65426915254295)) (lf 135805928259766)) (node (node (lf 42334217707533) (lf 105565330604086) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362543157) (lf 101164197019656) (lf 4362543157) (lf 4362543157)) (node (lf 16980353229) (lf 1153056760509939822) (lf 16980353229) (lf 16980353229)) (lf 3195149)) (node (node (lf 14429642899) (lf 1135023662652096552) (lf 14429642899) (lf 14429642899)) (node (lf 1441187618913452064) (lf 82473304375316) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 1892455) (lf 3162467)) (node (node (lf 100617059360903) (lf 963882476215320652) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886822541) (lf 1107975676205760544) (lf 130305886822541) (lf 130305886822541)) (lf 8855504637150434525356) (lf 15033720928))) (node (node (node (lf 9463472261) (lf 918813494055895056) (lf 9463472261) (lf 9463472261)) (node (lf 134702322573477) (lf 140754334580840) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571222) (lf 17181376568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1693418338057388088)) (node (node (lf 43433863553039) (lf 117661435084876) (lf 43433863553039) (lf 43433863553039)) (node (lf 499755) (lf 9003056017858387312648) (lf 499755) (lf 499755)) (lf 141302345490649) (lf 3457327)) (node (node (lf 3825475605) (lf 8855446056262632734764) (lf 3825475605) (lf 3825475605)) (node (lf 1728707) (lf 127553281785876) (lf 1728707) (lf 1728707)) (lf 16040911015) (lf 3449251)) (node (node (lf 57727112224777) (lf 9298239994716249522262) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583948877) (lf 2097184) (lf 7583948877) (lf 7583948877)) (lf 131407344877742) (lf 819750794189783086))) (node (node (node (lf 4764917767) (lf 16107044904) (lf 4764917767) (lf 4764917767)) (node (lf 65424767508519) (lf 666607513789169672) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384981) (lf 129757942218856) (lf 14564384981) (lf 14564384981)) (lf 9445872513900345131196)) (node (node (lf 1140973577) (lf 131956428636256) (lf 1140973577) (lf 1140973577)) (node (lf 2056363) (lf 127552744914956) (lf 2056363) (lf 2056363)) (lf 1876131) (lf 3178821)) (node (node (lf 12751913102) (lf 7084369478396991160372) (lf 12751913102) (lf 12751913102)) (node (lf 15503909063) (lf 9076870022348193775636) (lf 15503909063) (lf 15503909063)) (lf 16040943819) (lf 3539327)) (node (node (lf 11068532865973856059404) (lf 1130537656284774412) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7718215763) (lf 140753058463776) (lf 7718215763) (lf 7718215763)) (lf 16443662547) (lf 963882483530252364))) (node (node (node (lf 2751602697) (lf 112161863598126) (lf 2751602697) (lf 2751602697)) (node (lf 105015642742935) (lf 9127067656) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 8781541992974418231352) (lf 2056415) (lf 2056415)) (lf 141303352131776)) (node (node (lf 14161207443) (lf 1008906378532012072) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 972855590743441422) (lf 532543) (lf 532543)) (lf 7852630117) (lf 3391829)) (node (node (lf 29140078370853) (lf 8265060179407863906358) (lf 29140078370853) (lf 29140078370853)) (node (lf 127556637982856) (lf 101165136543766) (lf 127556637982856) (lf 127556637982856)) (lf 132507057873069) (lf 12080930868)) (node (node (lf 11142112669538808283150) (lf 1130533259983028262) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400518164) (lf 7305739405685070168100) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139104664330421) (lf 98965710602256)))) (node (node (node (node (lf 1597579) (lf 810727102998806544) (lf 1597579) (lf 1597579)) (node (lf 16308936883) (lf 1130537660042870852) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 1153022670817132582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1112522164304265398)) (node (node (lf 112711552835723) (lf 123157516910646) (lf 112711552835723) (lf 112711552835723)) (node (lf 466997) (lf 127552476479496) (lf 466997) (lf 466997)) (lf 6510338127) (lf 3424537)) (node (node (lf 14429905047) (lf 8264925065921484406828) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151800) (lf 9076473705580984451092) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047274535) (lf 3228009)) (node (node (lf 1035927981531652258) (lf 8855392030659290234956) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1062962225558880396) (lf 1044926379994693664) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1957999) (lf 16107724912))) (node (node (node (lf 10000375941) (lf 1080943082922950672) (lf 10000375941) (lf 10000375941)) (node (lf 101716973625493) (lf 1130537662861443182) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 135253084520516) (lf 1777753) (lf 1777753)) (lf 2056427)) (node (node (lf 9961593105863934074886) (lf 14227767374) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 516123) (lf 639588115048153100) (lf 516123) (lf 516123)) (lf 1153045214564942040) (lf 3359031)) (node (node (lf 5973155861) (lf 8265006131814288850990) (lf 5973155861) (lf 5973155861)) (node (lf 11953940565910645915652) (lf 17181081620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9076870068535266164902) (lf 3391869)) (node (node (lf 3154485291) (lf 1130504670667014152) (lf 3154485291) (lf 3154485291)) (node (lf 7583948817) (lf 1062950674377408544) (lf 7583948817) (lf 7583948817)) (lf 7584194665) (lf 1135002771931029550))) (node (node (node (lf 11208302727) (lf 100067101294636) (lf 11208302727) (lf 11208302727)) (node (lf 93696104703966975552176150) (lf 8707529810309797806088) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778333) (lf 17181769832) (lf 778333) (lf 778333)) (lf 210014640652382)) (node (node (lf 2214731785) (lf 864786790262095912) (lf 2214731785) (lf 2214731785)) (node (lf 8389140541) (lf 17181016076) (lf 8389140541) (lf 8389140541)) (lf 1892515) (lf 3342661)) (node (node (lf 122058542596238) (lf 9298023803242437673012) (lf 122058542596238) (lf 122058542596238)) (node (lf 14564253893) (lf 738672804677025814) (lf 14564253893) (lf 14564253893)) (lf 1941613) (lf 864780748316999696)) (node (node (lf 130304812884133) (lf 1130512367651176462) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 91270471270436) (lf 14295916691) (lf 14295916691)) (lf 9224480056519836713138) (lf 116561319460942))) (node (node (node (lf 79174032212100) (lf 123156980039726) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925142) (lf 1044909887320227848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967398977738) (lf 9076870042139403075640) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3219847)) (node (node (lf 46732801122323) (lf 1135012667535654952) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953575607) (lf 91268994875406) (lf 12953575607) (lf 12953575607)) (lf 7852564517) (lf 3424599)) (node (node (lf 125906229502117) (lf 1080963973643878454) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 17181098006) (lf 13758980235) (lf 13758980235)) (lf 139104396091621) (lf 12885450816)) (node (node (lf 131403384971431) (lf 16845832248) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771141) (lf 7969885242734605287460) (lf 134704738771141) (lf 134704738771141)) (lf 1103514964915290292) (lf 9664315408))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138548129792016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458745999) (lf 16846258284) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406036) (lf 107763280150566) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 974903)) (node (node (lf 13624254603) (lf 112162266251316) (lf 13624254603) (lf 13624254603)) (node (lf 3825655861) (lf 140746615422984) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 1153051260133146692) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 116558232961156) (lf 1080976068271767592) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564847) (lf 135249460641806) (lf 1564847) (lf 1564847)) (lf 15638241445) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 918839882334961728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7315496973) (lf 747687700647411744) (lf 7315496973) (lf 7315496973)) (lf 132507057627309) (lf 1597518))) (node (node (node (lf 1409359877) (lf 819734302253563920) (lf 1409359877) (lf 1409359877)) (node (lf 64324987412501) (lf 1130533263338471512) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441649815) (lf 108863999754296) (lf 119311441649815) (lf 119311441649815)) (lf 7986815033)) (node (node (lf 774698310208405636) (lf 116561118134336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106115288719541) (lf 17180983304) (lf 106115288719541) (lf 106115288719541)) (lf 15101321431) (lf 3260711)) (node (node (lf 5972877333) (lf 8264961094718503436332) (lf 5972877333) (lf 5972877333)) (node (lf 565315) (lf 1098959680723746836) (lf 565315) (lf 565315)) (lf 6912794663) (lf 3285391)) (node (node (lf 22542605918217) (lf 1080980466318344270) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 13288128544) (lf 6375989319) (lf 6375989319)) (lf 132507192090799) (lf 112163272884264))) (node (node (node (lf 13221798021) (lf 12080021544) (lf 13221798021) (lf 13221798021)) (node (lf 6936804533563976614036) (lf 630578716770140168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288983) (lf 135253218738246) (lf 6510288983) (lf 6510288983)) (lf 1711436585662906428)) (node (node (lf 11745239183) (lf 117661971955796) (lf 11745239183) (lf 11745239183)) (node (lf 1548459) (lf 9395503116) (lf 1548459) (lf 1548459)) (lf 876645) (lf 3350935)) (node (node (lf 10330428900450144256008) (lf 963865983540903982) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 117111747289221) (lf 9076626827968315326484) (lf 117111747289221) (lf 117111747289221)) (lf 16175145191) (lf 3539325)) (node (node (lf 11745452171) (lf 1130537656016338952) (lf 11745452171) (lf 11745452171)) (node (lf 1513271053890732108) (lf 140750642249760) (lf 1513271053890732108) (lf 1513271053890732108)) (lf 1153054011731837160) (lf 918841539252813888))) (node (node (node (lf 11208417415) (lf 117659287601196) (lf 11208417415) (lf 11208417415)) (node (lf 105015777091751) (lf 6789077433839769534472) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955020955674) (lf 134156391448686) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 141304224686305)) (node (node (lf 9731948684) (lf 98961281417256) (lf 9731948684) (lf 9731948684)) (node (lf 12953559213) (lf 1153029266142167052) (lf 12953559213) (lf 12953559213)) (lf 1990819) (lf 3342663)) (node (node (lf 303139) (lf 8265096207105371308084) (lf 303139) (lf 303139)) (node (lf 15637995657) (lf 1107967979624333334) (lf 15637995657) (lf 15637995657)) (lf 62129722466349) (lf 1335336)) (node (node (lf 1062944631225090188) (lf 1130537656821645332) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 118758262374436) (lf 1744981) (lf 1744981)) (lf 68727329169461) (lf 138551552344142)))) (node (node (node (node (lf 1335429) (lf 1080943082922639376) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260750) (lf 2097403) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 129753513033766) (lf 1761367) (lf 1761367)) (lf 135805995245751)) (node (node (lf 909820592747806859) (lf 123157382692916) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3825655849) (lf 6789149491433807593480) (lf 3825655849) (lf 3825655849)) (node (lf 16980386013) (lf 1153055660595642472) (lf 16980386013) (lf 16980386013)) (lf 3227913)) (node (node (lf 1237015) (lf 131948912164904) (lf 1237015) (lf 1237015)) (node (lf 11806208975238779568160) (lf 1153022669206519822) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16443547845) (lf 3490145)) (node (node (lf 88859811084653856798556166) (lf 8265096213702441074752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 972867685371379744) (lf 130305886871693) (lf 130305886871693)) (lf 139104127393965) (lf 14362632278))) (node (node (node (lf 2483200005) (lf 7822284257551779889168) (lf 2483200005) (lf 2483200005)) (node (lf 101716973740181) (lf 1130534363923857512) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 130854232637496) (lf 135804116066455) (lf 135804116066455)) (lf 7852466233)) (node (node (lf 918828891648401540) (lf 138551351017536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12886417588) (lf 9002839845076273135624) (lf 12886417588) (lf 12886417588)) (lf 6510321697) (lf 3391789)) (node (node (lf 3825393673) (lf 8265096202707324796972) (lf 3825393673) (lf 3825393673)) (node (lf 1614019) (lf 101165002326036) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 3375481)) (node (node (lf 57727112241161) (lf 8265105231896812109908) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731087) (lf 15972810784) (lf 7449731087) (lf 7449731087)) (lf 1080995317913796782) (lf 107213927071788))) (node (node (node (lf 4764803079) (lf 14227767336) (lf 4764803079) (lf 4764803079)) (node (lf 9002857884217955877012) (lf 78074452492296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 729173) (lf 130856380121176) (lf 729173) (lf 729173)) (lf 141304224719037)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (node (lf 2056383) (lf 101164465455116) (lf 2056383) (lf 2056383)) (lf 1925349) (lf 3473729)) (node (node (lf 10330573028833030733832) (lf 8265105211006091182126) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 12027736550504854511682) (lf 1153049057888632852) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16040960235) (lf 3441023)) (node (node (lf 59926403915789) (lf 16845471756) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890715664) (lf 1062968266563715104) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 140753663525096) (lf 1135012670153392192))) (node (node (node (lf 1140924423) (lf 98967723868206) (lf 1140924423) (lf 1140924423)) (node (lf 135802102669479) (lf 9076473698983914684424) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 17181884534) (lf 2056413) (lf 2056413)) (lf 141304157569248)) (node (node (lf 10134659219) (lf 864791188308672552) (lf 10134659219) (lf 10134659219)) (node (lf 16980091053) (lf 1153051256375050252) (lf 16980091053) (lf 16980091053)) (lf 7852597349) (lf 3244369)) (node (node (lf 1400995) (lf 864791189248278582) (lf 1400995) (lf 1400995)) (node (lf 15638143113) (lf 8560027923010472411158) (lf 15638143113) (lf 15638143113)) (lf 110016824881924623227781164) (lf 11678277678)) (node (node (lf 1433647) (lf 16845668388) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 134151425392676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706483601589) (lf 9664004112)))) (node (node (node (node (lf 1335431) (lf 783705505234534416) (lf 1335431) (lf 1335431)) (node (lf 7717969971) (lf 1130537659237564472) (lf 7717969971) (lf 7717969971)) (node (lf 65426780905495) (lf 17181229094) (lf 65426780905495) (lf 65426780905495)) (lf 135805928128694)) (node (node (lf 9887797105876965343236) (lf 112162400469046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362543157) (lf 107761266884616) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232471756) (lf 1153056760912593012) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3211535)) (node (node (lf 118209782145171) (lf 1008923970718318632) (lf 118209782145171) (lf 118209782145171)) (node (lf 141300197744825) (lf 6789077440436839301140) (lf 141300197744825) (lf 141300197744825)) (lf 7449944167) (lf 3195235)) (node (node (lf 127005875364007) (lf 1080976068271784012) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629901) (lf 140748494503968) (lf 130306960629901) (lf 130306960629901)) (lf 9298240007368015970476) (lf 15033172035))) (node (node (node (lf 10000343173) (lf 8855355968876922372112) (lf 10000343173) (lf 10000343173)) (node (lf 103916265447589) (lf 1130534364192292972) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 108864805060676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1693417238545760312)) (node (node (lf 9961448974183116652550) (lf 123158993305676) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 499739) (lf 1153051256106614792) (lf 499739) (lf 499739)) (lf 141302345474265) (lf 3375413)) (node (node (lf 5972959253) (lf 9298167914032467279916) (lf 5972959253) (lf 5972959253)) (node (lf 11953940565911115702338) (lf 129752305074196) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 16577781959) (lf 3187075)) (node (node (lf 57728185999369) (lf 9298240000213807661152) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302231057) (lf 882806686598234144) (lf 5302231057) (lf 5302231057)) (lf 1974385) (lf 963877534318641198))) (node (node (node (lf 4765048839) (lf 16912449576) (lf 4765048839) (lf 4765048839)) (node (lf 65424633159703) (lf 81372987424776) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 130857453863016) (lf 15101272279) (lf 15101272279)) (lf 9445872513900345000124)) (node (node (lf 2214731791) (lf 138553498501216) (lf 2214731791) (lf 2214731791)) (node (lf 1126004373065187498) (lf 129751768203276) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1925351) (lf 3195205)) (node (node (lf 14899396750) (lf 8264961099116549947444) (lf 14899396750) (lf 14899396750)) (node (lf 14430036103) (lf 9076897043945958047764) (lf 14430036103) (lf 14430036103)) (lf 16040943787) (lf 10939924496)) (node (node (lf 95119232770189) (lf 1130538755796418572) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 140753326932000) (lf 5704933395) (lf 5704933395)) (lf 16577880275) (lf 1080976073842098252))) (node (node (node (lf 9740061023700435124228) (lf 11677581358) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135801968320663) (lf 828737101985218568) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 1153030368606601272) (lf 1728715) (lf 1728715)) (lf 1157563658807279808)) (node (node (lf 14161436819) (lf 954868679756480552) (lf 14161436819) (lf 14161436819)) (node (lf 4228309039) (lf 1071934784021987342) (lf 4228309039) (lf 4228309039)) (lf 7315693637) (lf 3424597)) (node (node (lf 88255274414891845003001860) (lf 954863182198456374) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127557845958792) (lf 108861718052886) (lf 127557845958792) (lf 127557845958792)) (lf 139104127639757) (lf 12215148598)) (node (node (lf 11142328850567594852390) (lf 1130534359494672422) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311307530437) (lf 8560118002699601379364) (lf 119311307530437) (lf 119311307530437)) (lf 1135041812513980628) (lf 100065222246416)))) (node (node (node (node (lf 1335443) (lf 7822230214356251344912) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 1130538759554515012) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 8560181054193896308774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986913385)) (node (node (lf 95117487743109) (lf 131953610063926) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362543145) (lf 129751499767816) (lf 4362543145) (lf 4362543145)) (lf 794719) (lf 3178789)) (node (node (lf 963870385950048390) (lf 7527082324569524437036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231151800) (lf 9932374036) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449927751) (lf 3309929)) (node (node (lf 1035923583015338118) (lf 8265105227498765598796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464460) (lf 1071947978161569824) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7584211023) (lf 16912769148))) (node (node (node (lf 11074117765) (lf 1134986279256702992) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025317) (lf 1108016358136594459) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 17181474884) (lf 53332287348821) (lf 53332287348821)) (lf 2072701)) (node (node (lf 9731956875) (lf 14362001486) (lf 9731956875) (lf 9731956875)) (node (lf 417835) (lf 78074720927756) (lf 417835) (lf 417835)) (lf 140752589668572) (lf 3408183)) (node (node (lf 3825475593) (lf 8855301942174068244526) (lf 3825475593) (lf 3825475593)) (node (lf 97926681115943859833552900) (lf 7969822183543728963604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1908841) (lf 3416479)) (node (node (lf 3020251147) (lf 1130512367248523272) (lf 3020251147) (lf 3020251147)) (node (lf 7584096333) (lf 1071957873766367264) (lf 7584096333) (lf 7584096333)) (lf 132507192107241) (lf 878307492533633076))) (node (node (node (lf 13355786375) (lf 105564659515436) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407757334) (lf 9002677715489687502856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 130857722298476) (lf 761939) (lf 761939)) (lf 210014640652350)) (node (node (lf 10035172900632860393480) (lf 1008901980485435432) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094074925) (lf 7231952416195958210572) (lf 4094074925) (lf 4094074925)) (lf 1990891) (lf 3162439)) (node (node (lf 4362346513) (lf 8855355988668131672116) (lf 4362346513) (lf 4362346513)) (node (lf 15637995717) (lf 10066591766) (lf 15637995717) (lf 15637995717)) (lf 68727060930667) (lf 918841536031588368)) (node (node (lf 130303739076749) (lf 1130534357884059662) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 9002758795676143108132) (lf 16309215443) (lf 16309215443)) (lf 2007157) (lf 117660831105102))) (node (node (node (lf 1138699) (lf 131953073193006) (lf 1138699) (lf 1138699)) (node (lf 9076626847213796245654) (lf 1062924286098145288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 9076897063737167347768) (lf 1810525) (lf 1810525)) (lf 3326211)) (node (node (lf 5704687637) (lf 112155421147176) (lf 5704687637) (lf 5704687637)) (node (lf 12953575599) (lf 101164599672846) (lf 12953575599) (lf 12953575599)) (lf 6778560549) (lf 3490135)) (node (node (lf 810742502000967812) (lf 8855392018564662329398) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1053954476615417994) (lf 7969822184643240591382) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 132507057823949) (lf 13087801408)) (node (node (lf 131403384971407) (lf 16845930564) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307415701) (lf 8560181053094384680996) (lf 119311307415701) (lf 119311307415701)) (lf 1135041811574325428) (lf 116557896908816))))) (node (node (node (node (node (lf 1106053) (lf 819734300642836496) (lf 1106053) (lf 1106053)) (node (lf 855780147877691534) (lf 16846274670) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9002984002601856041108) (lf 108862791794726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986667575)) (node (node (lf 11476787339) (lf 12080234548) (lf 11476787339) (lf 11476787339)) (node (lf 3825655861) (lf 90169080578056) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 1153051260267364422) (lf 8389369933) (lf 8389369933)) (lf 3383707)) (node (node (lf 116560313360530) (lf 1135019264605519912) (lf 116560313360530) (lf 116560313360530)) (node (lf 1581121) (lf 17181032462) (lf 1581121) (lf 1581121)) (lf 16443613413) (lf 3375457)) (node (node (lf 1368103) (lf 954868679756595264) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 11006148640) (lf 59928551661581) (lf 59928551661581)) (lf 139104127590605) (lf 14228414548))) (node (node (node (lf 2483101701) (lf 8264961079325340647440) (lf 2483101701) (lf 2483101701)) (node (lf 93091568025198314593337380) (lf 1130537661385048152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 118759604551736) (lf 135804250415255) (lf 135804250415255)) (lf 7986683961)) (node (node (lf 918813498284261508) (lf 117660629778496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105565532897460) (lf 7969822176946659196936) (lf 105565532897460) (lf 105565532897460)) (lf 1843423) (lf 3309863)) (node (node (lf 2214780937) (lf 864785691690139692) (lf 2214780937) (lf 2214780937)) (node (lf 581699) (lf 90169885884436) (lf 581699) (lf 581699)) (lf 16040927463) (lf 3482023)) (node (node (lf 57727112241189) (lf 1080981565829988430) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731143) (lf 14496235552) (lf 7449731143) (lf 7449731143)) (lf 132507192058031) (lf 123158389325864))) (node (node (node (lf 1105927) (lf 12885426216) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424759972) (lf 76974940848136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729175) (lf 17181491270) (lf 729175) (lf 729175)) (lf 1711436585126035516)) (node (node (lf 11745222795) (lf 123159530176596) (lf 11745222795) (lf 11745222795)) (node (lf 2056381) (lf 972854491231813644) (lf 2056381) (lf 2056381)) (lf 876647) (lf 3375425)) (node (node (lf 10330573015638220111880) (lf 1008901980485697582) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 8412670172895966150788) (lf 1153022669609173012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175145189) (lf 3359103)) (node (node (lf 15772016811) (lf 1130538755527983112) (lf 15772016811) (lf 15772016811)) (node (lf 1513262256589733904) (lf 972886377069330464) (lf 1513262256589733904) (lf 1513262256589733904)) (lf 132507124990184) (lf 107215269249088))) (node (node (node (lf 13355901063) (lf 123156845821996) (lf 13355901063) (lf 13355901063)) (node (lf 105015777091735) (lf 7969669054559328321544) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827037) (lf 135255903092846) (lf 1827037) (lf 1827037)) (lf 141304224686273)) (node (node (lf 9731948680) (lf 954862082686615592) (lf 9731948680) (lf 9731948680)) (node (lf 16980123837) (lf 8707836057283482812428) (lf 16980123837) (lf 16980123837)) (lf 8929278100447367282850) (lf 3457359)) (node (node (lf 319523) (lf 9298113875234985246772) (lf 319523) (lf 319523)) (node (lf 15638143173) (lf 90170020102166) (lf 15638143173) (lf 15638143173)) (lf 68726792233005) (lf 1597480)) (node (node (lf 1062952877763674252) (lf 2056224) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610181) (lf 127554355527716) (lf 64327403610181) (lf 64327403610181)) (lf 112434676543674628493180980) (lf 963886874261880899)))) (node (node (node (node (lf 1597573) (lf 1134986279256391696) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 1130511270958104632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 130853024677926) (lf 65426915254343) (lf 65426915254343)) (lf 135805189939383)) (node (node (lf 1155085) (lf 131953475846196) (lf 1155085) (lf 1155085)) (node (lf 3825655849) (lf 8781397851398063046664) (lf 3825655849) (lf 3825655849)) (node (lf 14832804045) (lf 1153052362329145452) (lf 14832804045) (lf 14832804045)) (lf 3293449)) (node (node (lf 5838921751) (lf 138546787237928) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702560) (lf 1153056754067488782) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 16443547813) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 9298113881832055013440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629957) (lf 1044925280483049504) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007368016167116) (lf 14362001475))) (node (node (node (lf 4630683653) (lf 8265006115321614434320) (lf 4630683653) (lf 4630683653)) (node (lf 134702591025331) (lf 1130537662458789992) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 134152767569976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7047159865)) (node (node (lf 1171471) (lf 13690847308) (lf 1171471) (lf 1171471)) (node (lf 516157) (lf 9076626821371245559816) (lf 516157) (lf 516157)) (lf 6510288929) (lf 3457325)) (node (node (lf 5972877321) (lf 8855392013067104190508) (lf 5972877321) (lf 5972877321)) (node (lf 1630403) (lf 107762072190996) (lf 1630403) (lf 1630403)) (lf 16577847527) (lf 3408249)) (node (node (lf 31338833158153) (lf 9298167936022699835476) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644899552838074382) (lf 16375513120) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 131957436268718) (lf 1080971124496269356))) (node (node (node (lf 1543626759) (lf 14362001448) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424645268) (lf 9076437670186895654920) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794713) (lf 135254426697816) (lf 794713) (lf 794713)) (lf 141304224653533)) (node (node (lf 1140973581) (lf 131955757547606) (lf 1140973581) (lf 1140973581)) (node (lf 1466539) (lf 108861046964236) (lf 1466539) (lf 1466539)) (lf 1990885) (lf 3506497)) (node (node (lf 12819030159) (lf 8855401021365870575662) (lf 12819030159) (lf 12819030159)) (node (lf 12027736546106338197510) (lf 1153051256911921172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906726091) (lf 3473791)) (node (node (lf 11068316684945203691532) (lf 1130504670935449612) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 1071975465952673824) (lf 1728595) (lf 1728595)) (lf 7986913395) (lf 112163272900684))) (node (node (node (lf 2751537159) (lf 100067235512366) (lf 2751537159) (lf 2751537159)) (node (lf 135802102669463) (lf 738665108095631368) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 8707746009480191049784) (lf 1827027) (lf 1827027)) (lf 141304157569216)) (node (node (lf 14161191059) (lf 918834384642424872) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 9529720846) (lf 4362592311) (lf 4362592311)) (lf 7047258181) (lf 3293521)) (node (node (lf 1466531) (lf 7896071254737473241142) (lf 1466531) (lf 1466531)) (node (lf 127557845958852) (lf 91269531746326) (lf 127557845958852) (lf 127557845958852)) (lf 139104396091627) (lf 11677491246)) (node (node (lf 61026049810471) (lf 16845684774) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 135250937036836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461525) (lf 94567664025616)))) (node (node (node (node (lf 1597575) (lf 8855220860888101011472) (lf 1597575) (lf 1597575)) (node (lf 12282405043) (lf 1130512371275055172) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 7969822193439333613606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1112522164304265398)) (node (node (lf 95117487743115) (lf 12214452278) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825639465) (lf 108860778528776) (lf 3825639465) (lf 3825639465)) (lf 1826911) (lf 3244303)) (node (node (lf 12282159239) (lf 1080987063388209192) (lf 12282159239) (lf 12282159239)) (node (lf 141300197728441) (lf 7969669061156398088212) (lf 141300197728441) (lf 141300197728441)) (lf 7986815079) (lf 3178857)) (node (node (lf 127005338427527) (lf 1135019264605536332) (lf 127005338427527) (lf 127005338427527)) (node (lf 1062970472097464516) (lf 11140382752) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9298226494919463764140) (lf 15033983072))) (node (node (node (lf 11074084997) (lf 9298077826646756917264) (lf 11074084997) (lf 11074084997)) (node (lf 103916265447573) (lf 1130537662727225452) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 127556503011396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072827)) (node (node (lf 9961593089371192508422) (lf 131955086458956) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 516147) (lf 1153052355618258952) (lf 516147) (lf 516147)) (lf 1153045214564942040) (lf 3391797)) (node (node (lf 3825377289) (lf 8264961095818015064110) (lf 3825377289) (lf 3825377289)) (node (lf 11953868503918561476612) (lf 130851816718356) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16577781927) (lf 3219847)) (node (node (lf 10920940896786378440712) (lf 138005084799003) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7584096335) (lf 891813885987192864) (lf 7584096335) (lf 7584096335)) (lf 7584211053) (lf 1008913530592428078))) (node (node (node (lf 9597689991) (lf 95669054717996) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855654) (lf 6789068426640514777096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272277) (lf 134155988795496) (lf 15101272277) (lf 15101272277)) (lf 9445872513899808129212)) (node (node (lf 1140957193) (lf 138554572243056) (lf 1140957193) (lf 1140957193)) (node (lf 4362575925) (lf 130851279847436) (lf 4362575925) (lf 4362575925)) (lf 1990887) (lf 3227973)) (node (node (lf 14899724438) (lf 7822284277342989189172) (lf 14899724438) (lf 14899724438)) (node (lf 15503777927) (lf 1153055654958497812) (lf 15503777927) (lf 15503777927)) (lf 15772246187) (lf 9664225296)) (node (node (lf 130303739125925) (lf 140754333827084) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 140753461166112) (lf 14430150867) (lf 14430150867)) (lf 16577880243) (lf 1135019269370642508))) (node (node (node (lf 9731907719) (lf 116559910174766) (lf 9731907719) (lf 9731907719)) (node (lf 7010591510958326464662) (lf 891787497707929608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 9076770962947600744504) (lf 2056403) (lf 2056403)) (lf 3187075)) (node (node (lf 945853788350218387) (lf 963875879145439272) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516151) (lf 1107963581577822222) (lf 516151) (lf 516151)) (lf 7315693605) (lf 3359063)) (node (node (lf 88255274414894044026257412) (lf 963870381587415094) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127557845942408) (lf 118757322850326) (lf 127557845942408) (lf 127557845942408)) (lf 139104127639725) (lf 12214362166)) (node (node (lf 11142328850567594852366) (lf 1130537658029604902) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134704738771155) (lf 9002839860469435924516) (lf 134704738771155) (lf 134704738771155)) (lf 1135041812513980596) (lf 105562780467216)))) (node (node (node (node (lf 1597587) (lf 9297969740255699828752) (lf 1597587) (lf 1597587)) (node (lf 16308953267) (lf 1130534361642156102) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748119) (lf 8781623047872106397734) (lf 119311441748119) (lf 119311441748119)) (lf 7986913369)) (node (node (lf 112709673787525) (lf 138550679928886) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362543145) (lf 130851011411976) (lf 4362543145) (lf 4362543145)) (lf 6376054863) (lf 3227941)) (node (node (lf 2214780949) (lf 8264952087519248678956) (lf 2214780949) (lf 2214780949)) (node (lf 140750441922748) (lf 828743699054985236) (lf 140750441922748) (lf 140750441922748)) (lf 7449927719) (lf 3342697)) (node (node (lf 1035927981061849222) (lf 8855446073854818779212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 140748628738080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584210991) (lf 16912449603))) (node (node (node (lf 13221601413) (lf 9298113855443775946768) (lf 13221601413) (lf 13221601413)) (node (lf 134702591025301) (lf 1130538762373087342) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 118760544075846) (lf 5973401685) (lf 5973401685)) (lf 68727329366077)) (node (node (lf 96216999387275) (lf 15033172046) (lf 96216999387275) (lf 96216999387275)) (node (lf 11584834534455200006170) (lf 81373255860236) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 140752589668568) (lf 3424567)) (node (node (lf 5972959241) (lf 7822338317239982850094) (lf 5972959241) (lf 5972959241)) (node (lf 14295867589) (lf 8707691946493453205524) (lf 14295867589) (lf 14295867589)) (lf 7584161893) (lf 3441021)) (node (node (lf 11745468587) (lf 1130522262853320712) (lf 11745468587) (lf 11745468587)) (node (lf 6510190609) (lf 1098979471933243424) (lf 6510190609) (lf 6510190609)) (lf 141303419363565) (lf 107214598160438))) (node (node (node (lf 10134610055) (lf 112161729380396) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957927) (lf 9076464691784659927048) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 134156257230956) (lf 761883) (lf 761883)) (lf 210014640521278)) (node (node (lf 79724190736521) (lf 1080959575597105192) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 8707691942095406694412) (lf 8389107765) (lf 8389107765)) (lf 1925315) (lf 3211591)) (node (node (lf 6509830161) (lf 9298077846437966217268) (lf 6509830161) (lf 6509830161)) (node (lf 13356277897) (lf 828744798566613014) (lf 13356277897) (lf 13356277897)) (lf 62129722712109) (lf 107212048023568)) (node (node (lf 130304812884109) (lf 16845537300) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 101166076067876) (lf 14430134419) (lf 14430134419)) (lf 8389566549) (lf 131948912164899))) (node (node (node (lf 1006739467) (lf 138550143057966) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 1071931485487104008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 1153056756886061112) (lf 6510321749) (lf 6510321749)) (lf 3416479)) (node (node (lf 117110136283283) (lf 954875276826345512) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581247) (lf 118756785979406) (lf 1581247) (lf 1581247)) (lf 15906709733) (lf 3359067)) (node (node (lf 1026919682631049378) (lf 8265105215404137693238) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1679437) (lf 8781478923887937257494) (lf 1679437) (lf 1679437)) (lf 132507057823917) (lf 13690830915)) (node (node (lf 105015105872015) (lf 16845946950) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470204565) (lf 9003056033251550101540) (lf 134704470204565) (lf 134704470204565)) (lf 2023543) (lf 117657408552976))))))
set_option maxRecDepth 524288 in
private def p25343 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ac13a8d6e9bab10441a84dd380c634226dac5d10a1a36d26e8c2510c2936ce29b8db29b9f17446e6c5370c21010e02180ac9b970cfc22c4dc98c92163a38fc6910e3e150a6e3c1c5040d1b063a486c1057d3716174824c99ef05ac67b4d2b82d634aa205c03500f5101e20384690815370e17281e09b8314042e08d4c81730d3c05c824f0dc136fe29485489b7b0b3c1034dbb8a92139c0e385a5041936e616282068e2b09bc08e422d846e08b416a46e384c20b52347c32704aa1a3c6d586a78d4e1b8a1c8c391071611ea264c7370e2a13226dbc16b033d36d61ff823f0bf536ce136819e9b6316f46894daf9b2a163a36ac1c705a91a2e34586d49b5b17443084dab82ce14940c74da98a5a34b26d3c5270b65369619381670a4a063c1a88251081a185a6d1c03b015936861938521081e0d426cfc40d0c291c1667c86de8d4f1c143534d9d88e20e5a2d5c52f19c213742d54d9b89ba16ca210c421083e11ea6cccd450e2d365e2c88d9589ba17d221bc65105a910d621a846f086d364e1eb84328d2f174428684e68d1f148420a835084ff1c14347427d84fa0b2413f424f8e561a5a125c24f0586092a6c8c4891b1f129425c4cf780d233da5dcc143163e04e45dc4143826e050c59045fd82d200f40be410381da040a2fcc48908ae12e22ccc5fd099e17e22cac599099a16523a0c48d0cca12f2357c487012634e42b381d30e821c9c357498f8bc2178c4c74d8d8cde12fa6c5c1bb03ed362628881849b0f15342d54d85810202926c1c5b30b8d36061608d7f894e05626bec48d0cdd09a6134826305a906861818305034135ee18082769af3132c6bbc4cd0b5535d604988b48e3f1b1438f4d738102032a30cc6370ce1185630a84d70c3135c62c6866c998b331423d4d6f8a6e06826b6c2fd1a1d130616581e2897f130423384be9ad709646b4c74d0d7f1ccc35f4d6783c607ac0e080a68caf057c32b4d65894e12e26b1c081014d34c61ec85da957b035406c8abc9a5f34bc6984d6182da070401046dd809a1b726afc2fd063135760f685ac9ab714941a7c327069d1ca6193805506a11c9639287289ab3085c16a4d5782d614cc2734c1d8096013460e483f81e6107c1f1481f8a66016c0ce481d907e207c2ef881c907f17842f1883e8d171cdc3454735996a1c5a377c7050ddd1a8e351873500e935566a286e88dbb0c9c1a780750dba1cd639a86888e8f1d1c3a486f09aa7282430e8a0a9aa306fc1034d4f87da1cfc37ac7330de9175627386390baa11ea351c32702ce1a8c36e818f0c0e0d426a6c5270a91352e42583b710a135260b28cf302ed1cee178830a8cff1cec33f870909611cc639f86310d031a043984d4785b6190a19cc32506710d36193834c9a8b1cd436e4d43970e2ea40d38b96994f0a844044b158262049c09e8b14845f08bc2df85070c9219b46728ca69a7f05ac29984e7002e067a2e9c6390ba5329e22b85f4845f16fc28386490b22163c337866d05ca122c69f84b903b211cc2d78ce5194e33642fb822f05a9350619284ef067134fe33782e50b5e33946538cd9037e17dc11e81e08ba7174c23d4d3d8be61952056c0ed020902a60548009015934de69b84b09a77123c19f83989a430bc469045e98bde17a4273465b8c06196a69cc2e10ace191a69bc30f0cf71c3438786ce8caf0574454410b8926195a083c1070016042a191c169006e143c11e818286430c8c16083208cf3001433d867886b3019c1ac4d358cc234ce65087068d371ccc34d4359865e10b429a83589a633124614862718b134be6978c270c4a313a697c62f0c4630c2696c16b04d6067a695c52d033d34a628085489a4f14d42e8826f0c2d349610f82d49a47085c13c4d2185b60c3a68fc0ed023934761968169008a008268dc509071e0d1a68cc1bf03c11b6638286d89a2f108c30b4d158a2a145c6334caf8a6214e410446e7995e1b9a689c54d0b51344629b819e9a1f06fc1064d0d891e100a685c5351a130cbc1ac4d07865e14e41ac4d0582d614e40d04d038b0a0e6a680c2e7063d1c86395872099ff122c1cc4cfd891a0bac67dc6370cad33e639b86d499ef14e40cf46f78e921bda341c6830dcd1ab639e86ac99eb328c38446fd8e1e1bf237dc6810df533ce36c87050d4133c61728cd499df1b5439b871899db178416f864499d715040b98be699d314bc2d44ce7837e0822672c4d709ba16a2671c4cb099a16a2654c4a319513386297861299bf01cc5394cdd99421ce266dc4a30b3a196a66cc2e50631335e0b6816f05a9334e669830c99ab06fc0f34cd38626198264dc59d193533461bd847a999f18dc176858d0cb11a1e34386bb04b1333665d830c999732ec1854cc9854e2e82663c0c902b1331607981568d6f1cf435b4cc386620ccc23d4cc1845632f265fc217197b06fc17482d49977328c3644cb983122e5a65bc69d196b1cd435145b18cbe0c4c18845af8b5e13542d846d18ea60c2c342c6850da132ce2cf86050cb932c62ce84a30c0a196a389c4a30cc119de33b8713099132be393874e995b1984655c1f70e9e1ace39386b2995316743304ca785fa19ba358c7490d613296076802099471cf439d4ca18e921d1a64fc2e30631327617481e299370bcc251866119330c3c189c7470e921b1a188c313055e0c4264bc379072d) (q (ReplayFast.packedGroup 6 0x38e61dd83c11c7138f628285489c1f0fac7074b9180c22e426eac0251ba938ee01e81809c730ce4382c7051ab538a60208e289c6f12a40ac4e358a0a35326e4c511008a3722696c0651a5938ce020850f0486060a718c511008a0d1a278c519004e13c438f4e2f87521b72716c555039138ae26e84cd0bf51c7e38f80749b3314542dc83a71b31373e0228dce9c531414713c23b0305389627e83389c47147401180d7074e1b722acc3790ab1388610b827a9c3f14e40ce4d999b320d3a232c6f508c9387628781829c3314c42e34e0d85d23352704c0a1073537ee28281809be311bc25c4dd587d20cea6e7c52d0a0a37266db819d030608040c04dbb8a22060a69ec2e506320b2c0f34d278a220602683c05900f52ff601b817c8743146c0d6818c87370e6c23583a097e716142e34b9381da37c25c8c2030e1d2e3669e86949717014c6ea400380062be25b6c1d90aa21a3a18dc2fb06352d6e015838309851ba6258867d0e11130e1e486eb0dd233e46a284c286b316e45f5424f842e091205dc5370339013e0e384e680072e1c001804f1bda0d6402d8bef01aa01441d48521069e1b841278e0904d606640f680ba809f0d641d483490006016c0b5804f17122db41b6852d171a06746db862d0c4e0c045c88b930a0217446888dbb16b61f725b6cb89171e18943158b931b9e2e42027c04f06da2f940a08bde809f2f9c001805b06b22db41d480510a320d3c370824f01aa14dc688819d03da013c5b34b6d97be18945f74b6b9aaa0d3a353c4d50b1d1a3e04181c8809f013c05d43598006016c6838be2816f0bfc18f400395f22f6c1ac800306da0dac6fd86e10dda093c70683a9170e2f945f084af1c320f2c1c085b517d2014405d81ed03e22fac2938d8680070d646fd86e10dda093c36f8cf91c1a01441d4834917ce2dac5f2836917c2000c5b380590d4d000e5f2836917c213bc05b80030d1e0cec2a083e517fa0f2a353c4ef1bf61b84376824f0dbe33e402883a9017607c45f586a7079612ac22c83e50676000c05b46a789de16d42dd854117d22fc4353854d16da094468f8b2696db00bc19c833b06fe0fac6e48bec96d72f9c5c383591bf61b843768e0d07520d2421d84af06de38641e5837f0b6a16ec2dc8be917d62fc4284854d0b1e19243148bec86b30d641b28be296d3338c6a6435986b238745f2435988760d645b5836f00ba2f9c3118d0b17dd0d661ac8be317ce188c3148bef1a4e2fb21accb8b17e60d645b6812b16d12db6317812916d936c62938db09c3b0d8c5f14bfd895611625f9cbf317f9386e1c08d4097f72fe41e44b8b971e18bc5c44b6b88760d7c5c58bfb16d538666ad8d55078d385e27f854884c3098408e4dd18a623422347cbe307521a3c3538dd117dd1a4e5f88be9045e2fb21acc3590d25385624583969c2703fc07b469580561a52708c5d11bcd383e27c833a9c1b03545c34e0b88e212f25fdc12b17f538260a98303060a0662703c2ff02a52d6e5ad8b8a9b5b14a46d64e05843a03da393c72717bd380e01585190d2a1c141a84e01891e37fe2018475073137ce24583991bbb11c425c4bf98dda1b5a5fac4a702a92d6e5c6841116b52fce3178bf28d271a4c5fc862317e936961bd808c89870ce4261834e9a7b33bc3a44cc78e9213bc017871919f20cea600c519069d1d2627785428e7b35541e546a79ab61a9c6d5469587063502349c6270c5e300204ac0950d261a5239bcce51bcd1cce33583208e570c0c6bf472797ce06ac5ed470f8a660672386c0d515f11a8e02a8da48a47148c351470399863772380c0651be51abe17086ae845f15341174697865a1a5a347c0550d1d050e09e81428cb718dc69e41778942196a0b2c16502ed05d60b28174866b0c9419a4337864a0cda19ec325067906460b381908317059c0c54351864e0d420c6c16703191bfe1828cc68d8b1c3c38640058d8a0012348c6c50d211aae39386aa8d331c9c34c46b98e661ae233ec73d0cf90afe39e82be8d871d2436146bb8e921aea376c72b0dd91a4e39b869288cb1c0c23246c38dfe119233ec70108c90afe36182be800b19f40024d978c92141c6cb4dfd89ba16426fdc52500aa0ea41a74d9188a236426d5c0551b5506860b581a09b1305a46c44d318c7234c241fc333107d356e02a8d5a821718dc0854df985fa336268dc32d1a35176e31c85da839305b40e4419d82d606720cdc16b03350df6198837c830b05a40c2418382d2060a0bfc16902fd06060b48180833305ac0cc4347865a0d1a2acc63b0ab1195631b86548ca718dc329422182de08821f1c33307c505f60b4817c8cb318dc32c4d1180ca34426d4c0651b5134160348d04999f124c6674df7859e0b2c13c4df585520b8c1554df382d603140cc4df1817a00820f5c42d1a4d07960f282c503d537be02e8d08997f077c16a481f80f600e41b74201860232fa0cfc05b02d6207c29981fb0402067a6f6c05b1b651aa636286a89bd70dec1ce419f833e37a612f82d49bcf14bc30847358e6a150a6f2c07b0012032a688c16b04ea34426cccd990a85378e0b5826d0a6e066a6d9c16b1b65378638486f38e7a1bca6eac3271ba9377e0338d069bbb174c23d80f307c5376e0348d069bb303bc23d4dc98a0e372219dc3250675063e0b3818e9baf0bac16a4d6f80ca) (ReplayFast.packedGroup 6 0x7bc32e461b8a5e186a0f4c2e903d209127e2cfc511a93f2e2c281e49f9319cc5e04fc78a822ea2085c581021539d62518e749f8b18f47e1c67117651abe35787529f8305bc7ce4ea188ce3a827c4c63b03860b5215ec2db1f120c3a0f7c2bd03de095a7dfc21919793e960648fa49ca3177c2268e509f7b21ec0c488509f7705e46b14fb982b202047bb4fb780ca06727dac2d51f6705640438f769f6317d41244faf853e0a2c4794f6d891e3db27d6c33f07353eae78581569f5315340f1404f859e0b140274fa7859e0b141234fa5818e00827d1c157198a04727d0c21b0bb53e7e123824900820602495c56312553e7610c80209f370ba465e8cd70436139a7ccc48f067e3d7c2004f978bba09327cacdef000e00e468483749f2708247c3820c9f230de41bd81c89f1f00fc1bb404f99ae013c16a4dfb807a37ea7c6c03d1b093e2e4bc80b3126d3e161788f849f131b246518f489b6701846d941b7830e06da7c3c0611b6d2bbe56280cf15dd3e1617789369f07035c5624f8184360b527bfc32d065e0dba7bec4cf0996185a7b3c2e91ecd3dee0bd81e49ef307040654f7782ae056402f80ca9eeb00fc1a34cb7803204720baccb702e93dce5398f71172d37be1bb8def06dd3dc602d8198998306fc1748cc103c13dbe15e81f49edb0cfc1cb4f6b810e07227b4c17903c93d9e0f18f6584560b527b1c1c30ab11abe342830c85730b6c69c86af0e8a0ae4342830e9ec30c0c16a4f5f88ea0e5a769c5611da53d7614e831083d30b3c0f44f5b8312305a7acc2e902f63d5e0df81e28b4b16942d384e69e5f146c7974ec788fe3b1a753c2f91d4d3d56026834e9dfb128c77e44f1836613c2130c0f104c1397e17b8e5e9c4b00c47124e4180aa3902788c50f1e21383e0178e0e9ea714140c14ed585fe35fa693c0451a4d3b2e1738ed49b1301146c441cf9d96073a72fc4a11cbd3bae25082f30c063bac7a74f51893a12c27a7c2a1062134063338d009e9b129c33584bc9a6712c4699865e9e97117422d82f30c063ac432f4e83841208340408e829cdb0ba473682469e930b6c7354f478b1a042a1c7c389071e11ea12ec5071e39096e12e82b704b506860d081568743012c1d04f4580b2347a7a1ca4d160206b457d4f4195f22bec0d28a4c9b5f141c6d7473599f235020c6c73503193cfe050858e9abb149402a8cb51ab91b761d386dc9e7b03f43f94f3b83ba02aa79cc03d1e713cae27f8f2a9e73142c0ee81809e6f00ec0524f35874e1e12799c06504d60662798cbf906713cbe27581ad0a853cb63bc81610f25387e0348e1e9e57170c2a44f298f021e5c1d887849e4f07842ca4f258a5a152236ec51d0db93c8e26e859689e301342784f218b7e14bc68940b980a202e26aecd5d03193c7e02683509e3b15346ab4f1b84da184a78cc17903c13c5e26a85968d170ce434580749e2b14b40ce465b89220bac32d4f138a7201a46e44f11847a05fa787c5710afa139a786c34306ed3c2e089811900413be62c0849307ae114c19f8ef90802325c2f44f0987ae114c201457b865a0cc41cb456f8af615bc2734f078bd617c42734f05893a3ab469984b09dfb06ec0598efc9e070c0c254811b02ad3c0626b84cb0bf53bfe1bb83710a56342277ec2f90b4632b277dc303022e054a77cc54506a60dba77bc5970b8d3bd62a7837c841f0f4422083ee8417083c165820a9de716041cb4ef19bee0822744c65f1cc60a547444eef8c063b02776c5a303ed3bae189865e9dd3122c6c74ed5891a3b52773c50f03013b9629b819a9dc7120c6764ee187be03da76fc2e719f53b761738669063d3b6e03081988e7f06ec0c481f48deb1bd439f4ed9985619246174ed78a16060276ac66919f53b4e24386469da30b8c7304ecf8c62398c32f4ecd8a1605fa765c2bd044d3b260bf850f0a161962763c44907dd34e62438d389d8b0adc1134ec3856e08a2760c3d1087e106a75fc4a509791bd637a83ee9af7064c6bd4ebd85e60c2a75dc57f0ae6139a75cc2f31d2712847494eb78c063ad6179865e9d67141c2c74eb18dfa106a757cca11d5b127472c4eab8c0a18c23a3c3d1087e180c1f787470cbd3a561768e949d53122c25c4ea5813a3a92753c59f0cc13a9604b80209d47085c1244ea188e20e72665cccb0c89394624286311ca2191274fccbb0c8d3a7605080e89d37150431946b985be1ae274ac48d1d293a66299819a9d2f06946054e958cca3a02749c6030cbd3a4639c8cec9d1f142c0c146b984521ae439f86449d1b0b947304e8b87ae10c2744c5e30c613a1e0c482569d0b37741ce4e8380c20082725c4cf1c953a062c18cfa9cff18147328e589cfb0a443028e590bbe11347324e7b8b0a39e605081e69cef12146764e57860a395a73ac5a30cc139ce3a58e71994633b2734ce691181237e48685a311bd39be1268e6d859e078a260c4c1063139ae24285df0c8939a62d1887c9ccf33743224e658c62398e340874c9cc30bf418f43f787ee11ea72fc60b0cbd3976302810f04b1396e2518e5985ee181432f4e57818a35fa72ac0c50419394e296819a9ca31a0439f4e4f8ace235a37ec6fd0ea139361be847a9c9713742c74e4985f60a9464f4e478a0a05fa722c5051c8700dc0c04ca580be3292720c5250319375e2fd85f5042e375a71fc4a902ad))) (q (q (ReplayFast.packedGroup 6 0x181425185b0a06b001c0825033815a403a818c2490082091a817c5b71859409630a8c7e9feb006c00780a49fd30bac2f98f0989221962577caef11a934361a281011a192bbe7e18fe905c2197481282a5050600b4066885100e629cc7f38ac51aea3fd47288bb115de231c30a80c9067e123c03d80351e1140968128fc2a05b00e41cd502ba01e00dc1225029a04a409e47c8ba0a04b1974811c2e31abd267e2b3899ea043117420d40dd875a037280fc073122d40762828501049534ae02d8d2aa037141c2cb461789ba135430b5019867e102280bc45307ae35ee19f8d0c822f045c6bd501580ca082a809c16d02d60822808cc2b17be0734566500f848a3d040c0500d8a161642331c60b0cc51b5631d86d4a0170f5c2299009891e0cfc200500789fe1524802c4d50b21400e08b81110041400653d8065040d3e0631c8f809fff00ec01e824a9feb181444d4a7b841a081c538c5331b6d29be53d8a71034e29ba7f6c00701953fae175802d021635d45644fe9805a219a6bacd7510cd38b60438e2c9fcf3ff40198011014926b622689ac9fcb0f5c22984049f9f1bf420b4fc587be11ea496c5dd0be618c4226892c9f6b1a6c0a44faf899a17d27cfc4a10c16397c22083d1021e3ac27c5cca31cd53d863028e509e83091428782489e3f085c7b04eed848e142c7cf4dd585c239aa6b3cf9105a933ee01a81048d83124c2c086588cbb21ec016865c8d770a8c039814c83df0bd465086bb03de1b0266fc05700f532ae01f8d84993f12a40ad40b385f202cc7764baf8b3e0be46558ea6949b0e0471241f785f2167c0fb472185fe056236cc48f072d1a86254811b02b51a7e17f8c9e83e7061c0f9469d8362302a2d5ca4d15fa06bc57c456988ee11b420143ef88c21bcc1f744c78ce633ea0cbcf03119900b60cb802d0b0616ac2b5402d99be0a0c0cb82e91e8200b432c8baf09220c44365869b10a2231c2268073174e29cc0a6836907d62e8a016c5ab19be0aac1288bab032e18f417481cb0446033411f85eb0be208f458e81e3170e0794016816d038613dc0b2869d0d3e1a8465a8d450e421b6426385b50ad219cc7c545698be6003c019803f1e0e29cc5d185131baa2e9c22c840d06a63c7c5d244c797562e1c27b81e3038607940e584c50ad20dfc263854b1ace2eb400780331aae29cc5cb81a50096063a7a0c5ab11513a5e7a08be71d2e2a6a7a0cf41035a06cc5ed4f198a8a171a47ccfaf11f134fe02b805b040d08ce167823303c5337e2d58cc197422bde15088f9854623e22d5c851032e2bdc2d582fd037e3c642bb85891d1a199c1528637197a1f0410d8cc11a9a34fc6a14cc1832e2bdc2d582fd037e18dc66080cd041235b40308ffd19bd3ece3028bb09e3318dc7b345ab95ee0a940cb8f1911ba23cc7d98667122e18142cf8bb10b562eb27d9c2e9016d32ce17a8cb29e332bdc7d98f19032e18dc1748cdf1f8a3ed432487c1006a3f3c5cf4fc59e32337c7da8179006607927dac0cd1a0e3fd27d9cf191fd53e2e1748f470ca608f46b34f79954a30540d28bf08f830ba411587c09e832a1c0d38a8a9e332bdc18a8bb29ae70d1c718803f03c132e626c84df0b512e7e17481791fd92bde1748fe8950700440cc494d8c0a31fa0cbcfc505fe3f940cb88a88f4f2e7c1298bc0832f1e9c541894d054a06fc06688511972065c66f82e91ffa2bda65ccd2d1f0e054a5b2c60312fd2bde78c807a950725343d38ce705d20c7c33681bf0b7e279c7b3494d9bf21e9a49dc21704ed1e9e49d87a71f860a947f3414b8d36052a3d3c7a71f8924de59d812116f51f060eb82d48f4f24ec15287a70f6e12a430a894d126e08ac3e0494d819a2d9249bc05900be2bdc46e8937129a01cc3038a8295ef2bdc65c8f8b1e812bde47989151216181c0598af68f831edc23982e905aa0a942548615019a07543e08b659fea337c47989150c0e043c5b247c180be2bba3dbc15700be05623d3c2e9019a1e9c3db81530f823de40f047b78f4e24ec15287b7172e29cc5c381a510a11ede17480cd00f63ff400581e1023a12a47d947a78f6e24ec15287a705d205e411d89e705aa35846b980f708de055a6b9c7b705d2279c16a81d515de054406687b705d2279c7da47b792760a9417480cd059e086411581e10f6e1f066b981528f6f033408e84a91f711e9e3db87c119721e9a7fec03300f53fee4dc89fb036a280a7e9c9fb13de06a44dc4f73859e078249dcfe512760ba418c80cd11f22e847b982171fa609ec29b819d00c23bea7e9cba11ee6085c032819d0a5a2ea40da8fd29ee7061c0cd8f730a5a06d45d4493b85d20c6449d82e90632033447c8cb917422e5c4b881a9042e09dc7e9cfd314e53fe61f1847a9fef0be474949ab8b4626aa118c23105a93fd60a98de580ae37927e9c2e900b201ec0bc8fd29fe706241468a8c9fe3016408e4fef8d7e096a7f6c03303c13fae174831e9fd30bfc18c4fe783323b6c03281529fcb0c1c7e24fe380e6242a7f0c4a11d4d3f7e1828cbc9eb315fc7ac4fdd800e06627edcee51a0a066403284349fb30bbc144830c9faf043c305825a9fab04640aa4fd3806a09127e8c21901da09127e7c2cf04993f3616d864493d718644f54efd85b2219a32ec8671dfa22fa2b6cca9117d15ae3398bb2898b15b4262856a83df) (ReplayFast.packedGroup 6 0x3052856c251196a36aa855c5250e5105960188164a11f11d423584009a9306bc5f4433d9a920cf281ac01320693eae05081e49e6f0bfc7d54c178cd219523aac2131fc5188616d8f511a661c243888ca30d0a3f34310830c8deb1cc47e6464d85ce199c08545e9895619ca2bac47f0ffa1d543ac90ad215611f42ba87fb076e200c2c0833f211e0e6c64b847506f617a42048ccf1e6d15d685690ab0aea16042e2c803076e1fea2bac575095a11fc3fe87550eb242b4855845b1fd21fcc3fd83b710063be419f85450ffe423c1b9839b06f600cc0528f470cce1fdc30182d7182e41122bac7fb08fe1ff43aa8759215a42ac23e83b71006160477c833f0736325c2ba85310bd2342466790be8aeb160484784750736021464b857505da42fc0528d09007614ac204864d0b8915d62c087550eb21b042f4852b0b8d15662ba85588bdf161c2f786588887126422184b08bcb39dc2f286f49e2b018478a50cd8c061072865c2f91a6539d617c8e749d07404c74141cf85ba073a3a3c4a10e8d2e4e02f8b928a4701542914e8985e63a2269ac49d1a6a12c2864d0c50155431e1708644a18b006408240118022001c05550c38f16177c3d050c18a1a0d1a85fc011000e029285ec53909cd14261c98508a1770bac32c50b9893a3ad285bc2c90582091a85ac0ef0209428e0b490a29f770ba40f18fbb03cd42ce74b8f65140626e40d689eea1633ffc6b150af810e0b52856c4831009384e16782171f250f6e1ed8e12a15712043fc50a994e62ea40d68b969a63086c69850a78b063fa2852c33309c61364309842ea14705b40f150a18a16165a84fc44b105942763a48cef1a81208e78288229b2b141c6ca8596a13714042828246982f0c4c75a4b7d99ea191212acb7d18ee095460b5099890211fc45850978c0a2262119c2e90465425678287f4a1270bac78386589f070b2c0ab4d33893a34ca523cf8301b60364523509197ca30240d28a98a11f124c1cb4ff984323fe2791c4cf1e453fe6168821b1ff1423604f80209c270864709508b8a16390a78bc4cb1e2d42262418481117134c62f68d30906f120c240883687f3040403d43f787f20fda843c24b04920ba40c05085890611fc4655083859203da7bac0ab01c939be1748e6e8a1314247ba5081806a093255dc2d905b621aa525c2c10489291652580cf01a62912525cabb01ae292a7b2c2351ec941fe25581610cae1fda83ec50d0be9145628a8542a0f70b3c162824c885b10b40ab4f839f0629ca83cd0791806302c0da8a8aa0f341e454d81ab152541e60d681a918513e7666b8f9d05a941de65d8310a0eb135c26585f4999b3d2416d8ccc9f632b440e68be49e833d047d85073889e18ca65bc011196d41c617986d11d2540868108ceca0df167c39f41f5837607d2766cd271d9a17f41cd4d779a9a149c6bb4d6984b235a465949338bba24ca836c213057d26be16a825f040d25a628785f692cb25944d7896892cb17844b241858a160612835cd89030a142c1cb495985360a844ac4fed80123fb2110c1830026133c1104f6f925a3fc2748c03700f53a1e0c4828f1ede3a1a231c4631d213f862238fe10c061504731ce630c653eae2548faaa0d309440c84a49835a3052331c2f70cc5267e2548d9292cb177c4b2422982e62e1a0bec5fd02fa00dc52441f18ac6267a0e9c1f1182906f616b8228812306f404881d2a0cf0b5c16c891e88c70b7c0f7cca103de118c72c4d9b87ba11ea2eac5350ba9268607e820e857f06ec16e82be933f1784321493589ae366a499c0f9045124ae49589a1126a15944da492b926615844954933933e24ca7a3c2ed1e8d419617682d4a0c7142c2c750618032004c065505f88b639c282ec28504b1416e247847b071610224d7c5e3135d17662ec83df044140f6176858d0cba333a4b8c971207a25624b8c295050e25c282cc21f04f1334e1798cd2a0af0bdc331860b021e35aa053c0190016029a82ac019014d1ae62f2848501fa1ae2829c66d1d19414616b90448cc7128433141ef842607ba827c0fd118d26ae4d58951209b16744a349ab8b3e26aa825c033014d3f8e0878fe2a0930bfc823c2e5063d07be30281eea08b0bcc81350438d8e41066508e92a07f14ac273503d85162552350c3030d4140ee2e88f010c2540a617f8d00a04f0a541864e2d83fa38b27f5c2c506313f8e17b860b1ad6397a6bac50b1ae93f2610e82d49ea700f47a94f87836630a26bac037030533062968f8695df084c3a5874d0d6e1afc340822904b204943184ac5808a36ea4c4c5010bed24b6005801300f519760f381e30ad700f470e41978d8219ca016c02d032e1974152856a8cbb00b472488a9032e0a847e4456d807a00ec12241978cba00b457790390ada0a0c45482f306221b1c6508e93032d15b6577865d20723302016d02711f200b44548311062615b2016cfe315de0bac016892d0d8235d4562492da04e40a47f588f91fc62bbc01685dd0be6192411e898906222b145d58b870d960734340892c9fd73f8c7f58aee8adb0bcc2b688d2a04f2bbc32e9039203f234c1dd88be9fc73f8c15590271fc719745779039019a00b47f38a73203e0eec7f14b658c0a2d9281cc2fd1a0140de1798ca8931b0b640e8492d924a18144964989931a26244b8844d1cb6181473245b185de)) (q (ReplayFast.packedGroup 6 0x2894513850b0c3a175451443a5865e43d431d863908da11dc0b483a50c121d2450c8a2d070214c4273850f145e0d8c511840107ce288c239846d13d212e425789988e930cbc31d863902d2281c29884e70a1e28243148363140118261d2832f0c7618e40b489c1138614c4273850f138a119630e8629138e43b44df43a5937243d4232850f0b6e166c2ad846d08ee27f42e38a0907020d8c1d28a0088cb00dc2db859b0ab643d41668169217a06044fe85c719ce0e044a185a313290e9620083e713350e1e51b861d21da3182107ca0f142d06ae31d86372141011e31d80470356149c2d485c1141906ae02389fd03560e041c1820f070e3ce42df89d6870f27f40d583811409083e87a83371456083c1c341ab940643d40d58337008e0d2416982c7070e083c04781e706e600dc6718180870f18ec16982cd0b5216bc29982068357280c02381ab13fa43d431b84ef041e27641d48253132e1b7c67c8d41066a00bc2ef90f8841f2e444e689ef041e06b44dc805701be3a420d5c04713fa083c23285b5074a18e45028a0313b213d41c38b910da627bc6a281ad035642ac4dc89fb081a0c8c6f38d5288cb011c2df8a0c874b01441d480cf16b5011e50390f513fa0e9c02383a508c9180606f8ffc88cb43d450283378c7618dc8314047a1ea27f419b85b508ca27f479c80470abb0e0c4e6404793fa280c277834906e6157419c8cf9008d157679c802b1399011e1d3851d0dbe1bac1a783c9008e03347484465a1ea27f42e38337874e18ec31c81690a0a119427387cf07020e0c2ae83371409157631d86370b1e2812232c505074e18ec31b85450b1e28141d2c3810b6e265219bcf390749083e10789fc84a701441d48c00841f43d4193863b0c7218dc0b4820f005e094c27a83370a0a0e0448387a50f460ce427386d30a26149c2948545120a16dc2ae8a3f0c0219da19bc253041e00bc07c90f508da11dc19b850f081211942b4ce1b19de1d22232ca2f07020fac47f433784a613d4107802f21ea0c9c31d86390c6e05a419b84650702241c3d287a3067224142ae84e70da616dc2898cb5145a19dc6ab852f13e228c43048daa88cb0cdc12990f5070216ec482433784a613d4107802f0b6a280c28c85430e3233e470d425384a643dc1298349066e14f41b74337841e03e4129856921ea23ba129c20f21ea094c19b846511df0e8c1c188ff07d628dc4778db1145d119687a8253066e083c232838311fe0fac5044465841e43d412983370a3203e4163863705a2274c70783eb0c3a1b4c48988ff198e35142f085b50766239c8718d5b04923c6c4f743378c7218dc8734253841e03e487a846d08ee1024287896904a6114c19b84650c06115c48a83b1121111963018900866f282c6d68a0284a70f9431d86370a32331c2da85b90b1e28e45088a350cda18946c88e1118c1083e87a846d08ee277c719820f07ca1004129802b07061e9419b845308ae1b4c67c8901120632d438c860308ca27dc4db8519171a0edc47e49f78c7618e431b81690a0a139c29485450b1e3182232c74908ca26de5188dcd0c2a434c4f8425393be38cc23b846d041e10041f290f50c7218dc4db89f704a6156c1c0833508a6115c67c89010e32180c3a48a33146219b46f385c68e9314642dd874884a7094c713850b1409094e71989d3136e285479c8252942b28443158a2a93a728dc79c89d293ef13bc27c8a2e936f0e8c232c5050c7618e431b816907021e94229845709ce240429485450c0619b4521438780560e1a107c20f07020e0c1d143a58b86275a1d1c9cd1e722812129c9cf13a618ac4e8420f93be43d447f820f0476041a107d0f50c6e241c2ef89df21ea18dc48384851c6618ec4db8253145e14641078a371e72142c2c789d30b6a2e32107c4ef0a3216ec2a187190e2e33e46a28e1b21b600041d283a306a20f44232820e91df28ec1d388fc84a728543d2863b0c720b3416881690a0a139c296852904f227dc520825311dd3c6e31c85371e3543de28790f69c4f010471350f993be38cc50450f78c7218dc71985690be943d623c846d07323ce41cb50f38cae41fc4004a1b943a280a507c6250c3a283c4b48a1aa1e318744e24a1d82d2141450e4d178c7214d468b50ef8052386a85ec63b0c720cbc85e4dcd8c723732876c63921d927e6239832d02d21444236863b08f217544fc89690c3a27da876c53508461842871c63b0c6e31844ea81dd2019288686e8511065a18ec23c847308da05a487184ed1442289c2ea86231481438e871854292d318e431b8968a1d7437402586390c6e27fc8758969141143ae276861d141614bc6cc8a068b9f282c2e78a089b3f1a246a28d9f215540fe7dc8a4692d308f44b44a1d8c7618e4197903e942f18ec23c847308da287450b832f0ba92726011802513910e1e1c38338a1d30fec2fa4725858e0b3431b83190cdd1a9639286a4a1cf143c2fa50e58b72281a871c5b913fe43862988a06a1bf14bc2d950dd8c7618e40b4832d0a22139a279c4f307ce0e0419a4f31870213d479883cc982f0b9c60b41a184d6068286dc38109ea0d3c0008338831b146c0c64b8594de06cc0d68b848c430bcc2418620a1b3112423f8f50a1af16142e450d5894e0bfc0ab433d89fa0cf22b5c23d0ad5434e1288daaa1a30de41ce50cf8346) (ReplayFast.packedGroup 6 0x24061378320863b0a9418e47c592021f124e4c4810f01194e17685830ca5271e1768e80938b124c3ea49c38922199c2c18ede9383160c7ab49bd85fe19b418f49bb8cce196a4cdc2f313350c6e152831a92d30b8c4b449b78bbe265a4cdc2d7208641124ccc28f031230624cbc2db199525a610b82a50491250e16d8fd8921b05843be490985f234d2483c71b0f3524163848ca31ced24061d887c68fab0cc41968ef28f6b3a4c33087b50b461f723b3cd6509121f5425f86650cd624043be87670f2124061978d6508ce3c0c85247678f421d9c3c582db0c060a7c72848fd853e41c2382c48d0c6e1c123eacf7f0f5f134426c85488f571eac3ea85670f5d1eae2b085630f5511962328c3e91df0bfc71b480d8c6e19ba3f0cc4317c6073456744c185ca13023efc2fd1aa11f4624684a5096d0cf6018833c8f4b124c3d047a3887611f4258849b0f091d2618281588e370edc3c2470586620ccc253847a8d13122c2bd4625994239d2304c30502ad175625a84b31985173e171831e8abb0ee43e7454b8bbe1f42264c4c90f9e0ef43f044c987620edc3ea42d1874e0b42257c4750db111de0198f8e88cb313c20a8b76880b09946f443e7899613542c943a581fa2132068caff153203445d343a3891212e21c3c32106320b9c3364337975206c45d042d18e0a2932107c0310675063e2468c16822b3c4c023c047022a0da40c7820f13f618bc500418f85a20454023851108da11dc191818e85a3011c08a83691402011c288820f0c7218dc2fa86291411083e08a804706d6280a08ac20f0746083c4ff8169008e144485e838713f2011c86e8ac5074a05a428890bd0a7a0b441f38473065a11b431d84790baa0e1c11e820f022a144c025833700ea09fc38e835b14410e960238ac5070e08f410789bd138a287423289c0870f083c1c383a3943627fa1c3c20f13fe011c288832d0c7611e4239846d02d217544fd86251415083e1a4804721ba083c29683751372011c86e820f0a6e18ec19686390a22355c29683a31ff60e941c38a3f0c4a284a1c3c3a521ca0f9c02383a7070e1b744868e3307f6272428485c6874b04545158a2d1e72388c4e843a3808e14447138ac5047a26e410790dd0a6e14b46a989e1026227a21c3c04d022a388c6cc84ed13a5083e08a804721ba083c4dc8a0514063ce429389cd140e388c7e98e2913be04e41b38a00841f083c4dc853d0692011c86e853b022a2b1402682d1070e0e941f3807500460e8a1f3c11501ae0e8a1d2c689215a367a1c3c11513e627d479c8e231395083e10789ef008e2b1429e82d121ba14bc1a48a0b0c4a43ac4fd43378a7a011c2888025066e3ce463089e30c4a389c5084337808e144401189c91c4e0cda107c04721ba14bc56289c70c4a26ec11e90f0822b04544dc80471a4e156c16982c703ce11cc1668159008e011402b80df00f506ae1d483a713b904562ad8115041e06aa19bc9d113aa18944e7420f808e43741078a1d1c31083e02390dd0a8a01ac1ba41ab822a01ac02390dd0356286c107837508e611dc2938529085e281c50089ff14160e9c20789a6841f16dc5018527140d06ae08a847308da12e42dd853d022a01ac0238ac50a22349c0b48375217a06ac1688917121a0ec41dc8905014220320d5c0470ab60cdc693418f9c4e101208ac115008e43740d5853306b60d9c2898ac5031e0e1c2dd84eb05a2150c48b87171a8a083c1dc89ff1ab627ba107c3870b76011c86e8ac506ce06ac29982d1022a349c2ad82d3058e083c0f34387808e0d9c50142d180d60b4c16690b31ff5063e023811521ba06ac299835b06ce11cc23684bd070e1c9208ac04721ba06ac29983670b6a045425584571c620dfc501818f0e361bb44f380db0799045602381151b96011c86e81ab0a660d6c1b38ac5058e0b4471883fb07fa09241c3ca0313de011c0d690ea866f0b4c16381e6841f011c693880d121a0284718890508ae0ec448b41ab808e0d9c2ad85c71a4e0b4c16381e706b601ac86e8513158a0b344ff8a0714060c9c02683a70a9616dc2758d99069e1f7c7fd90b30dbe15ac29b85cf099104560238d27035611e4236855b073a026c05090dd008a0cb4239847702d20d6c08a8387041e14dc19b420f85a611cc16682090f6e032a08ac04703560d6c1b38d2708f211b42ad839d01364374022832d08e611dc0b48115041e0e1e29783379e1610e2107c473059a14ec213815a822b011c86e8511065a18ec169863908e60b3423b8d570a6e083421c80651a3a04540cc41ab88a638c2023c3a5143a280c0b483a5008e42f42878a1d035601ac504861d06ee43b4505404793fa011c0d583a5143a280c2dd90ef19f21c640c7cf2f13dd011e502818f1e7215740b483a50a162874023820f1431063e4fe83a5143a280c0d5802900d60e9450e837721ea13bc6a086d319f232d438c84af031e0cdc1f385b50a29063e25783a503560e1c4f9851b0096063c12886051a2e31821c3c3a502d242f42878386895f0e9450e81ab02d2280c50281ad0a1642f44f741ab808e06ac50e89fe835706ac1d24401875a276a1d2c04713fd06ae1d28a03035626e21f3c32f0c7618e40b4850b21c2139a0d5c363065e43d431c816921ee0f9c3148623146e290419b81ab0a6a3aea1f3c32f0c7611e4239846d02d2)))) (q (q (ReplayFast.packedGroup 6 0x168c2ce894e8c2725142cf89a68bab14a430845d1859e0b14122457b808a349c7068dba89bf003c04c908c89b313645af8a7502422c7a26ccb1514ae047c53243a585360a844714331874a2112196c00f0a163c7205bc5d120b1006e00d838507022b8200dcae70706320200bc6031d11003e26c80b70f2e005c0078331065a006c3c283bb076a1e0467f8689014a16143cd40b7889e02dc3be857b09b20a8426f83c30f35137e31087a109be1c44271c6850621137e3ea8f5089b3005c3ac44d1818a0c1468744c385ae409a197c2f90b4634d20d5c3051ca9007e2548748802f130c00b832f0ece0db400f85cb003e1d9c2ea84d103561e12268c6650ece12cc25a836d003e137c2688331065a037c2e387d319fe165a261c32f0ed602dc382866e865f02dc2618673002e1e5c05b84c30ce227143b8832f06da10ec30c89c5139202dc00f800f0036171c3278583198602ac24b80e509621c1c650877d05e612a406287b4865f0cbc196836f0b86007c197832d089e2f3c5e18bc7179a0e9c1c087ce89871e5c2bd875c802f1e8c3cb857b002e136427186111e06184a00bc7a30f160cbc19687a5002e2f145e58a850e4e00a4026801f17ae03342da83a70dba2d6c26181af15920e045ca8f3917a9005e3c587a3002e1e943af80b7065e0cb4339867106e60dc42e187908f4b02dc066801f065e0cb45da8bb714ea2f045de8029009a19cc2da83730b860e9c5dd838109851d7e05b82a105361ef200bcbb1016e1e8c3cb878b09b20cbc00b832d06e61ebc6db875f0ce2271405b801f065e1f141508bb71e6a2ef23afc75f0f4e1efa3d1c705065e0cb41b987a30ed71d9c22a876a8f471d9c05b800f00361754163866f0b8603a44ee868901551e2e05b84d1065e138c19682ad0556085c393837306e210ec3c585c30f46115c22a8665096617d418181570baa04341638047049a03e43d287c70fba1f6c3f282f31e96177c3a347a5803e0cbc50383a713fd1e8e05b86710f233fa478184588f170cb41978371016e0aac781875d0ed61dc62bd87968ed7115c38287908ebb007c1978bd71e6a2f2a393c4d909a20cbc196854906e515ee48680b7816e15ea36cc2fb0db11c961528d228e37127475341d3960e074c634454b85fa339a05bc0b70a96272c3cb40b78a9602dc7948331065a028468146d9854a388234ecc2b1a922a72200c60319110e5e393839703461a7205bc76b080202dc2a589d90f2d02de05b857b8a96241c3cb40b7816e152c3cb8331065a19343d082e10db2120c2bd8ca10e721c943eb86448db30bfc00f84d9018a0834703820b058a1eaa2bdc7851cea1dc2200c0b70a961e5c198832d08020e641cd8d3b08fa124c2ad849d0f1611243ae84b088033fd438d879b065e0cb43c2857b06e2037c200457b8a961e5c05b87850af6100600f8401074e0ea457a457b865e0cc419680df06e61d7c2e1857b0db21e943d1878b0e120b847c5475f803e0cbc5e583a717ad1c6e2a5871b0f2d1d763848ca30f421c9632382e10ed5132633f8646880b113c258410383f2101205bc54b0f2e02dc3ae875f077e1f3a05bc54b0f2e132405b872506da040c0744725803e137c26885cb0b8e199c2cb40b78a961e5c39282e70992199c05b472589be13442cb832f0a961e5c00f844f18961c9462683a7187d1eae69683188ebb0ec41dc875c8e4b1f943e785670f59152e26f84d10ece152c3358669096a12cc39285910d121eac5028cc28e4b278400f87670a9612cc25a866b09b2006c66182cd0e4a43547bb8d2d19cd278617287670a9612cc25a86690cd6137c26887d30142163c2ea89dd85a627722a5d04913be123424484d109c617d400f832f0916137c007832d0036165c05585c90f56321c5768c8f190a32441d383830a961f923c8c4d109c617d426c86110f22430c3018c948803007c1978af1075a2f220d5c1ab003e0cbc2008a1e93bf129c25e49d381420e624e7ccdd1a711fae24283d101fa1792199c30302ad007e65c8333003e1e5c3448585065a0cc424583990fd63fd2199c3330fd7007c3cb84df09b2395c2d947d399860b1c169855d808e07821cbcc03034e30a2199c7590f020ed43c2419f85ca067a0a3c0c50d41040e007801b0155007e0a3839702c21f142ae8cb909b2137c2d980c5002e007c1cb83051c6e054c08e87eb08ce12ac268832f001e138c19683332072274c72485c10bee0dbc22c81030811051e1cb855d0b36136426f8cb90b660c14062844f1c6e127425584d1065e007c00b84e3065a0ccc3f5815301ce119c086811d00d61f4c3e2903913a639244e785c10bee12c41b7870b08b21a6c20480f9028d1f4e1798d3509023d2c3e9455d872e15743ae83b10ebd15761cb83bf0ab90c6e171831a8faf156c36c90c2872f137c26c8331065a1f5c1cb8467139616cc3a4c0c50e911fae06281588faf32e42de85bf0b0a156c4e2859b09be1364197801f065a272c3d0876b0b66127424182e1018a0c14323873906e6328433082f30efa054c47783211cc23fc43d8c2c504d6081a3d5c7ab0fd61ec42b287d693bb011c0f1419f8fbe067c6fc49db808e0b4c16381e293b3057c3ac49d785b63b4a4eac67b06191f5623e87d51391274e007801b208e3dd24e8ce710e11273e24184810fad272e3ac83b90f09) (q (ReplayFast.packedGroup 6 0x350c38ac23702de3cb2272c23702de0aaa134c76502d605a46298be9034e303211bc7650546003400a8765159201ec066816b02d20e5c26d84d306ca0dac00e85490b82170c5ef8c2b185a308c38a820f874e290a0b7c01d0eca136c0b782e5133e007418a89e083a71d940b58169170e2e5c0d28a72803b00743b284db09a6282a00ec76503a628240b7800d003a27b410782ad0cb604120e9c23702de0b948518af10eca05ac006801502d227a47bc807b141e037c3b685bd03a508de3b2816b02da05a410784e5162e0ab41558237141a27a47bc8269045a0db41b2826708691396107876509b605ac2728169162e0ab411f89e91ef231ac3088c6d06da187c6284b1793da1d9238ac76502d605a45f18c0703463092107cb3b0eca05ac0b48f7913da27a460a8bf1002a00741b5836d06ca30f46288c47041e015429286d31a8a2e2c1a88da116f6103438a8c6c962b0be46564aff8c0e2ec257ac4a70e812bc60b681691b8605ba4dbc1bb03ed12de2448457096d0a7e14f89b695df180c5d84ae79e921ce46508eb895c30a544cb4acf860a2842564c16b02d2279a54cc4930cb12a162e5854d0b991b4617986d1195129be22a8d8e94cf180c74984471cc529960bc87b484e709cc13882d494b300f46b14a578a66080c6c34a51807a3cea526c6491b5d164e26e85929483017c5204a43870229342db8bfa8a2314447134a418196053c8574a3b890617843988cec947308f470e4a378016001c08e425f84d6097c07b4a3585c241dc3234a3383ca28c6562839a91c70c040df8207032618dc17688e31f921e12471c2ed0c6e0c040df8d2511c528be25090cc83af011c0eb47d589221f52516c49d1d6d1d5614287549457011c6e74a29806a341a1efc4a907bd1c9617d87248bdf124c2f7416589fa0592027c2cb009d02161c68084944f15e47b14a25850e2bba511c7b71f4526be18089ae94430bd47434a1f8592384a50ec2f520dd07c616e81f094370a4472e45b1851616c23e0c0470f81286686e8dc8942f011c7b2404f85a6013a502cd4b10a5176e10f85da93ab38cc0f2490f890621523e4c3b9121d1e964ea84b08ec30bb42c68e788eb71d843ad815f0f911db6006801d0eda398417e87a514092856335904894130bb45044a1381423f2a3bcc7750ef1284631b9064941f1384269816d02d2078479f90a28d1713f43454a0b8a9227a60b589e9182a069c62d49e193c205ba504c5832145270617689c0940b0bf44f04a0185d63c7a4ffc3131e9d27f62468d64933f428c79585f68f3b3abc36347938236267a3c6c4a31d691cf61d4873c8f0f129c0ab47758f3a0b6c150877520e21e323bac7931b221e7415082db0f0e39443028f030ee91e4e3ce83071e5a27bc3c949f988aa12fa3b0c15d02c21d8235cc2130d7127de2418fcc93eb113c78249f3888e181c31849f1890612c23e7c44b0f9d27be227862082df0bfc0b749ed82d605a45f890cf18651d662de8bea85a3120c863416f93de1d940b784db09a6152431b84e102d605a44f68689141a0dac1b285c10eb20b424f7c16f0eca17de0b58169140627b40d389ee82df05b40b785f705ce0b524f1c4db09a615222fbc5f719ad1dce5f68c11034a2a823b4c0c5040d17de27284d305c617dc3b487650ee6278c0b4817317d927a60b48bf08ee70b8c3b949e797be2a4c0d28c0293c717843ce49e182da05bc17282d48287050c09a813f0282295a0a1c143154e04cc52c4143828604c459e49dd93ba27840938131162d27864ee8a59023e299a4eec135027e04ac52849d99cea0c4c39d49cd89163a124e5cb8514de2e6c0d28b8e939305ac5cb8169170e003400a81a500f629ca4e2c21320b925ae2958dd292bf08343d1820692bb083480987aa8f4b011c16989dd03c216fc3d2494f85fe3b724a2c489067e33fc22b84750805250e25387c492470c146bf4559838e1562490c305018a054a48ec5e30e8d10ce24c87ce87bf0f7c0898432921b43543eb8ed4920f0b6c74f830e8cff127423f867f1ced21160df884491c706fc6878845840e335419681e08dff129c37f47e5894e35fc00781568fbb0bac32a41db85e634ca0ebc1d703b60b523edc3c51aaa3002345c02900961a2a3ebc0810076003a3eac5f31fc91f4e693908b07350fa61568ba0841f13f41f4820e8f9f11fc25847c785b639ac65d89428f8b122c25e46a38a5e1b4c65a8d451aba1374351450d807e14241a3850d0cb102162a7808506f9003e0078ca48f7f003c79b47bd801e424a3dac00f1f811ebe0078f9c8f5b003c80147ab801e3e923d3c00f1f35013e007804e8f4b003c74147a3801e3c7212ec00f04b91e860078eba8b4b003c2d2479b801e3c2a2b7c00f0add1e5e0078ef88f23003c787478b801e3c1a3c2c00f1d491e060078b928efb003c6b044e7801e139a010c00f00411cf639e82528ee3034c717476b8906127469984b1055e2df2264c483093a13222f2c4850bc902e61d480b884f702ec13d81988ecf1d9c3b5891d0ac224823b5c5670ac625723b3c95f124615944b5475f89fe1d623aec04713da27340e68a0485a30b444ff47598b861642393c04713d91c1631c86370a1a43a236ec04705a611e4163846d0c6e0e6479342d193de281450382d113f91a2602389ef13da06944dc46138c26) (ReplayFast.packedGroup 6 0x1b361a1839a8d571d9444c46998c2a425c5d845618a820a6431a42b990f222640c4884e836f0b843bf41458ac2158c49440dd91a21f0c0db848b0fc61f5c3ff82db094e0ae436386c90d9a1b2c6508ca30d321a6c17987131cd6231422b82db1cd6231415088bd02ba0514064833f1dfe01ac06e808f1f5a0e642ad908f0bba351a0a2c8bd060a056c086884f00e603740a2833f011e03e46ff42b982ba3d3a0dbc1b70fae1ffc0ae82b8836f1ffc3eb87e30f661e340ae81b70b360b6c45e84a319a60a7442741b786020b6c0ae88bd109e01cc14e8c9b0622233c3668bf30d56339c29e81b68f1b1e342cd87d70ffe057416d88bd0fd22262389c71311791fa614484a319a51e363f187b3060a1f5c17981bf0f1a2fcc6738cc104191e363ff87d702ba0b6c18786c7194222643f489a70c0a1e323f4c2db0ffe057418786c719421f9e81b88bc8fcb18e469247b38fc61f5c3ff815d116622f424382f30b621ecc48388991116156c4ed82008fc71f5c43c87ff02ba34843638ca1056b39d445e4005856a001233bc2b50ced19e615a8678857322cc15c88648fb302bc0868bf48faf1f5c45346e385fa0b940df86e31bf11f5e3e187d90f1e1ffc3eb88b28fb3233c3ff83bb11791f5e1da88bc8f9b0c142c282e9037e3d647068f8113b6028c1348fbf12b91f0e3e188cc8f970a6c51d47c38ffe0ee445e47bd8f7a19123dfc44f08b22e9a3ddc55b1ed91ee6227848306491ece2f08ae08f5b3b6c0cc80651c0d1ea61818775010235fa3a1c4d30e851e7e762865e8f333374756479588b22f423c7c48b1e9909c6138877b81e21dea3c4c5a319a51e0e17982d9193239d23bfce6b19ea1f3a3bdc06502391dbe36387070e720c344f8862d13ed0c4e16d8e5906263f623abc6151f651ba62a385cc8dcf1b0c0ac43af8c3e191215ac2b50f590ca6254823702b50ad622782b4864f158c51a432593a212c215dc6c302a90ad61928795056a120c3cf847f0f1212043bf82bb0f1e1e0c1db81d70f310ad615d878f056a1b9c3ab877b064a1e5424e8327065212a417f878302b2007c05783af0edd1b9e3c1832507721e5215ac3250f2a127437382a105691b9e19281610f290ebe2d18e750dce0eba361c0c1017a008220bc30509b6054a195c0c11df50aee3d687a90ef60c9c20b84610df61d343d942b586560ca425882bb0e0e0ad436143ff8b1a333c1ff8e0885770cac19487a505761ba23d0c6030f411ece24084830efe1e7c32687990c06336c3c147ad864a1e52378c18904b50fc607e83f0882f105c15d86f08f430a6c318441786560c9c19484a1082d12ee246866909750fc62f183f08eef17cc66746838916359233ec48d0cca12ea1f6c2510f410c961f685b5064a0c1c312878f064a111c3d4462588aa29bc6be84be87db0fb419284a70eee17e43f187d9089a19f21f6c77707da129c3a48325064e0ca417984a30c4a1eec73a85a30e9a1d3c3a986bf0d061a141d780af1afe2fd4181810d0f861814145825905620c2a312c3ed094e17e43a483250c4a3c0c3d6874b1cea396c3d947ad99463d243c44777891a0fb425387491aca29bc57a87b908761fa417c86f087db0fb43bb89fd0f3d1ea617986f08f43185457f4777864a0bcc22a843b0f1e1bc619583270eed0fb6192832b064e0fb421d845508ae0bcc37887e70eef180c74984a11f9d1bc6192843b0cf90fb61f687568c4b0c943c78789087e19f21f6c3ed064a057417982db0542410c18643ed8f1e0c940ae82f307da0c941508ccd0f110fb6252832502ba0bcc16d83ed08b60a8418686c71942396475a85ff0eee364a1f6c32502ba0bcc16d82a1061a1b2465186450bba0f5c1f287a1076a1e0a192c77b064a253c3cf43258ef61ea4192832b1daa1d5c06287830ede1eb4242844d0bbe0fb431286f08f7b1774323855b1f311ea63d4877a8f5b129c2fc87888f531ea43c1477782361dda3d5c66b208d1ea61dd87991e9a0ed4245877e8f431dfc80487888cfb0c9419585df090a353c7a444178cfa1be420b479b80e60a5c0a643f385c635621f8c3f108ba0fca3cbc1d5142d1e4626d815a8f17085c71d824c8f0b24dc5524743837e0b0c10e81e319aa00f4010446188ba116c20bc603082d112e2258e770bca1d0c23086c50f9d1e0624686588ef300ec82a81048eeb129c3b6c4e102ad1d962418e731d59189e17982db0c42120c18686270c5a399c85c475b8b0a33c238acaa50352305234bc0c5041517de283854f0089003600688e28b4b00343eb4591801a1f922b7c00d1219137e00684de801f003400744e7801a1efa272c00d0f79138600687ac89b700343d544d3801a1e82134c00d0b4908de006879a841f00342b741d7801a1e5a0e9c00d0f2105be006878a82db00343c2416b801a1e020b4c00d0d2d011600684e680430034010401d83ae060200ac045147100360b48015001a05ac3b2801d046e05bc0b6807b1d2e278c4e4875b0cca134c11b416d82da007426d8f2b02d209a438a89e30b8203345c381d317562eb41b583651746083c5d244d382de1de2134c23702de00740b6826913c505b611b816f003a1db40b682698cca1de20b6c7650bee08dc0b782ad09ca05b478f823702de0ab427084d305d20bac3ba85910f521f2c3e6856304d11db63b2816902d6))) (q (q (ReplayFast.packedGroup 6 0x20dc179908913c212744e849e185b622e24ecc2db13a3113c69b49ad906e05844c588af106e0edc45b82f3093621cc2d1878305422d6c42f8cd32132429c564498b906e058441b848109c7113c271483b877a0ec446047998f3234e241bc8a1106b0ec4451483391560edc451482985260b5c66948258382070c1be4823a06e21f240ac23702ad1df616d89d88eb70b6439d464f9076167c40a45d98b3e262a20fc8330ace2042197c9e110510a562f9840880c30a543be80611d19087e0df821e80c30a5420f86670efa06fc17280610eb6161405181e3065e37e47248a3917050cbe14a877d083e01840df85850c9d0186781832f052a107c3be82fd037e0b944d688230bb2408c7ac8f81142e09a468c81e30a96170c0308cf70c022962411c6671ada166c4114221844229ea411c837089e34d441182f70762209220fc2950efa20d481182a5083d20d63be81bf065e12ac336903d1069176614a85d90ef9107e14a877d05fa0b945dc841e8efb2e1414a82ff13a212a417288ef0f6e0c647dc8fed0efa1122541cedb1505206e2d1881a970b0a541728b848e2b1c546194b9f9c3e378c135843496bf00e41a34b47968e100c03d4a838d422a0c5af49098b3e24225c1c32f135a402c51a8107170516b65cf85ac9707207459249818a5a0dca307c981170515ce1a18372865f15cc19742638c1a183c1314afb95f22c040d38afa973f070c7d44a5986e60dd42298d72843f064c10f82d48ae73c0c2b98295175212ac3a181bf0c9f0b940f182fd1bf2285c2ec45739e062ea414a8df905fa06fc17288ef13fe107c2ec8a171f763e045cf8f591a3216fc2b985c3008a00fc2a5853906e517661548df8883f0a5447780c713fe12a417e8157037e0b94255866d0c6e284432785770b120f5c21485d9083e35cc5cf83708c9f06fc1728a588aef193c2bb8e4c977306fc4ff80a308920aa23a1c5851ae1087e10f81950e852ede0c987de8893285c0f0426384c611225dace91072d2ea614a8ba909520bfc6f2903e975323bc14a4b9b88ce36725cac05b00f52e4e83c8e1f06e92e3e16780f70ef927562c689d5199d140e1ba83710a0635325c5c0891de92e1617f8f0316fb0aa418c4b7783ce171c0e190de96bf1a847ee832891c30a4414d88e096b7113c69a4403807200d42014b4780b2017474545db87ba176a218cd6f0861176e30685da94b333c452c81e293d72f9460481a71891274600c800b20c20ca24cacc1518b6069c5f8472380724302353cbb914a629d409d8a788c330ee41e188c08bd3132c35344499f12011219ec2df11590a5614a832f935a2eca14ac29509560cbc4e885e8865f0cf4391882d089212ac30c832f0aea0a544d68f0504022082391c32f052a12ac2f48f590e4619c466785eb04d2289c022854517e51c8e19e8984865f0a542f48995067a26b439185751026427c197882a8e470cf44d6844f0772261c23f8f051e0625b2377c831076e20aa1e4c5450b950cf61e4833d052a26b425589eb0aea26b4100844f212919ee2348f5e87930f2421d833d0aea26b4271c49d0962131638882a109c50f2633d833d168e2d6c2558671135a113c31e81cb06fe16d42c28bcd098a1c8c377857505e60f2469a85a30fe12d6e2f48b47935a113c5e849d1a14e19c24cad0a7132919ee19e89d10ff50cf633d833d135a0a5425590a71f8526562558670867b19ec14a89950eee0dfc1eb83e5052a088c4d681cb095619d4805833f178a0cf42298d7b04862e524bacead12e92cf61db88d68cf70ee433d87110d0a26b47ae884a96773c0c44b4b179e0621ba272c49309c919ee4d690d911750a5633d87f70cf626b43fd849b162e0b5c2ba844f052a2c7e17987a4962f1fcc33dcaff135a0ee41e183bf110e230445790510d9219ec65188bb1dc6075c461467b889211fc33d4aff8772228a578c48311592b8623f88a4959f06fc5674ac985ae2212521cf03112528ce0518a329477178c3f94a359e7a1ff241aca35076e0ec441a4a3590760ef441941e989a601140bd81e89443154c4c7c08906f9254e150829112a5256e1538bc092a70a6c4a94957931e256c2ef895691db0a444764a0f8b3634d22c5c217050115e62c58579008926561e183b9077e2652118c04704611e461828790889703f42254a0d8b063352505c21d1421282616587b70ef927fe254830502b2055c08984da930b0ee41df898493fb200c3fc83b30ff527de3028a2093e31d943fa49ed8bbe27a61488e7e93c73ab430282871cc927861d8882a8d730a1435c49df80c600824d6cf03095226b4182815902ae031c11b815f095643cc6fc82e5037e1fec1548a1703c2028c4e8c3b10ff127263028d6b1d5926b683f8f0309520bfc0ab810d05ca057c18c82830fe21fb43fa86051d5a06243c649a78fce41244cfc0dd0fce19a43ff88cd0cce0f0c4674593899e164a4c0c121168d257622789ac8fcf1ffc4ae87e692df0ecc459495d82ba229a49bc2690b911f9e06e87c3091a1f9c33289de8fcf233c3f388a692530cfc22b83708c6b178c31a47e793fe1f9a486c77b040d1e5622787948cf719ec7a84907919e0edc45e48f18bc603f476348e3890222ca3f4c5890aee01120dec5e301fa06f23f1c60512dd1f5e30289808f671814478478d9fde1d32389c4cf1bf9) (ReplayFast.packedGroup 6 0x28b248fc91f027a04a4534491f9556049c5bf479d978639241d84725854a085c84d85491e4a14a439243b197861e741738d5f05521e7449080c507620cac48dc11109be03923cecbc30f3a247c48d82ff17f60be4635892504260a1482b89310952055c08686051ad125061428c008f3b2f0c1d8849305ce3b24446885102e633ac6bb8bfb17d518d6226863487632504062801f12420ec44a080c517860b9c31b83bf0f3925064a08bc305fe0b9c5be49419e0626744a383b31281267617c89f7120630fc4ce4c6d944a197a635cf03126230fc46c4c519f7a226a624c9470312242a61fc2a3183315045334c17888e2c12604c61516ca2ec2600c29b12a92fee2cf904c97872f0c454468785621a1a4aec44712b92f0e5e188d2979b0cfc1b94bc5838e33a25e1cefd117e0bcc65487530d0a0a8475e44c785d6131a5cfc39b073a0d141bd802089cb161c2724b839b7a0a02582c6031cca3fda10dc2c9059e086c4af4a83a0e223323adc75b0d8e328473a88be9417282c45a4a2d90a221ec44d859f116632ca505c9f711a526ee2d789ba93ef0ecc45f49bb8b3e31a24d7cf011a5125ee1088f9688c70a1c2314969891a19a425e48e3939e3a4a3ecc4a70bf109660b68ac9004107de1458cb30ea61a143a786b30e9a1afc302873b05660ac40fb87d904b12056254881491671d3c359874d0d7e27da107c5eb041d1abe3578eb490e7180c250831d1fed1e7e6728ce117611976119865c8b130bb42c485010cb11dbe1568bc50555166e0df83011415067e0cf8d6c88bb150442443bd888a127417b860b07ba11746994177822e05dc1de43dd9cbe043c3b7431d8e9a1bec760425b8c06313a123c4450b35076e2278324822f05dc197811702c2076c471908921320bcc12390a707ba0a843578a2c848f05844cd888483b7045c0b08177065e076c459411782ee0cbc08b847d08b6238c84490991142111417389bb1386199c32a888510be1774301829b05ba18c4396872f1092328435b81730f3d08c6171831c822f25ec0bb832f170626bc2228117150622843018e49115e185444a8e5f021e1d3435f86fb04b628bc43983a9018a2c1208bc9af1142110c3838ca1088a0bfc17188b91cbe180c7fb876b112a21cc2ee85df042e0a944b488b1048e045c81880ff04622e160e28020935f26bc5c1d029114126be22288b90b3622124bdc32f02ee22ca470c03b2191210e087860b1d8120ee152824e8f2b12ac3ca48358692107240cc88b01fa23122aec29b1031120617481bf0aba3f7a0bbc17702c2120419781db02c220d40b08f5d109d20d624086cf0d8a2f020edc4450c06076a3e5c157060620823cec2fb135e0e1a3b7c60b1d6105de0bb8bc28c4f177475180f90d76210a20dc10f0c0e106a0bbc1771075166e30187ca82ef05dc41a41d18376074224ac0c5200224820bbc32f0c4e12540628473124205dc1d8ccb70e7d05de81c84811c921dbc2cd81770e960ec44bd476f924206ac34b82c504d6357a313c49520520bfc3b7862705c6392418c82830f3a1d3435f83b110ea212c44b881183123f5a3cece5f1fee21ba3b7c73919423fdc5c1462789020ec447046219f0209a22d3c61515dd11ce490874908e6031418287df1a1e1b8c03285a71b6d12561d888bc875f0b6c179849d0c42189c3b786c91942328c1d790b8883f1e747ec43dd85b2217a1dfc1c50e7d0ef65c288ae865f0f74197801f173d07460b981d0865f0cbc5e6881105b212040b08bc8865f2f34197815f09290cbe5e68811077e0ec4030832f077a107a408c3bf076220425e6c4a90e920f725e5c16d14192f2624e82f313a12f161808d5897870ec41df87fa8793169c1e44bc1889e3d4210fc047043d0e9615183a4906f0edc44b473f81ca039c01980aa85eb0bd439f43dd87ba20dc4394a8382be1fe241bc83705fe12a40ab810d1e060f7444a88af1cea1d3435f825b8522181412d8189109127ae7e2802087bb0f7441d479982be1fc224ac3b10ff50f7641b902907b910ae33382e70ca6160c0f3856b03c50f761ee8f030762230c4308799112d0fde18b82d487bb20dc8248061106e0b942558f0307ee125417f84a90f6e055c477831902261b0c0b682a9150605e40f081e505a620942df85c308f60f74214842b0a76134a1fbc8371e06018417282ff09521edc0ab88ef0632044c361816d089e0aa45418179020207840f282cf05a620942e1824d07ee27ac1d8884a8de31594727428d851a1bc25dcc2f920d92ea61658d00973f1fe41dc88ae8db317fc08d86d8970b0edc45b483d88a62f3a20fc83d083e0b8422784c8902301844084b83876221d2564c07901d1272605e84e6930b15fc7bd497b994623864618ced110d10c6470837c80230044070442f886210ba1dec3bd07621204814844f1e063c144bd48e18aae0b52197c985065d1a9e17b89c8837b0a840de468b834a1a2a00ec50b003910f65cf8fda8287050c353424185462382118c241046110ce21e843287e311341f843f385f60fca3bac3030ee90fb620683ec8fd711043f54a5982c2414219ec2d7067928361768a0c934f01844d3460180ae1802224cdf9037e0bf4172844893e7276c7b349e1852227ca4ecc0af162926b617685830cb1262e24189d88f4b120c16d87a4906f20dc0b089ad1316)) (q (ReplayFast.packedGroup 6 0x70e24d82f1112205844c5411782c6045c0bb81c302c20c1c25582f3032e21dc23f8bc905b2215c0f482ba8387058424b4117822e058a0cdc8c9076e22ea08bc11702ed055630187d6822f092418384ab022e19cc32d8f47061d045e08b859b0492160c0cd90a705d612ac0508493199e284c73d8ea1073a26142f58155046608f416581c308ea0114110854508b22ddc697459b822e09242c08fe9061f12740b0830f08fe218c3c188ba861f058417889d116b60b642d1886084930c3c1788161093a09244c58b3c861f0c1c2558671061e045c273c2e90b0a435c73d85cd0386369a187cabb02c21274178830f0d8e328473a824889c70edc46144c781821b0c26f86cc898b04441ed41e985d602846678a131cf627542f5823d038607a42a2844f141e2fca24bc9ef10fd058e0b187f302c610e61dc888682c7058c183907f0aea138a15dc4930b1a131a12ac0331b09058e12a8177060e12ac0cb81630872131415d443988fe10ae1dc88ba8577058c5e0419785d617cc0cb865a84f7110c820870684ab09540b088050aea0eba131c6712049095618384ab0ce2058c5d942499316230a122c0a10b0a28c450942158bc218c4396872f0dee328c81041ef86061db2007c157001e05620ecc1d915122ffc0d68bdc83cf2aa45dd8131167d07660ec81a703662a420eccc21034a2aca097cb21162204bc529410580f201dc010406588e2055a003c215000e23e40038493042a333c2c680a10ec2079416782cb038201947f4819b047a090c57b8ea1073a11d40de822109c207ba032c215000e0036050858d03ca2b147044007842a0bb431b800d000e06fc0d580c5060a2b3c7c08845040e3efc04e816d0a6601943f487910cba119c85d4007801a0854176800705fe40a418c85af1c920a0c08289ab03b2079c3ea86150c0a319a0f3c7ad135616bc1228b2b173a04c409a8a8f183e116403c89c911dd076610a82ed000e0bfc18c800d1c9240a431b822d0382079c7f480ff0202076436184e701c23d1470341e7a06a06640f342459356041462482f7094619843a68681048a25444a588dd0a8218142268632848b06244a3891683cf26ac2d78c0f1f7a04164b988f3130502ee24b86fd0cc5001e10a800d05da18dc57b81050cb6001c2c18653138e08cc2348467033602ec155815503de088416581e7012e08dc07b82ba844328440de81c1046d07be30a845912ba09144bf860318ed06f607b86c302b5055671980ad1f06078a05dc19b1e3e070405d8154833702747b4415583820c0c233846909c22e3c060815a81770c0c71981e5013a138405d4007801a041432d8af702aa0aac44d8c51048a306c2548d051dca06647b880650872001c55890b50c1d05567818af70379041657b8215001a19cc2c190a703de0aac44d81550c9608cc08281791c66088474c819b0a5a171a110c2450952003410a823305da088416581e7012e08dc77082ba8443091410a8a11038208dc11042458c2a181422c895d18ed088640a8220820b085400682ed0c6e078c0f28245104a027408290b5015a004c23d81990952088630a845912ba09520aac21515ee003433981ef11360aac2c182ed135a39b4233817902aa092416482cf0432079c361809702b60ca47de877b1805055600682150ce62bdc85381ef0556160c7368179135a119c44d82ed020a02b4009819904420b2c0f38fbd16e2098c093815501be2a32131caf71731088610a89ad08ce055a0f7c00d042a0bb431b821706063c7c7c481c103de05bc110817914721384710853704ed08860068303042a0bb410b8f8903de05bc2f885eb0c6e3c7c0e090a70b06079404e84e101760884127858b04c6379c6d685c6844314b429985c68177085c11f81051c4202ec13b41ef8c6e0bb478f81c10606085c8538583135a11a423381ef02f213840ad80c1171e08ec13d827683df0794737809d015a055a05dc0130175003600681ef1416223433382150ca6270c81d8107128208544e1904f113618142158b4483df085400682fb1416199c82341bd91a621ec4288fe11199003610a81bd001a28344e0803d0b3606fc062830504422b3a006c1bd12b200341538673113608540df81ab19ca33844a6400d842a031400641bd9152223410a88431f0a246c16b887b037a12444d685dd113622fc3028a251ce906f6421887b05260b5c44d88c7042606f40f786b492370a4c16b884311a621ec39d86c7194232cc44d491589c2056a421c8a9042a24542c182ed1e06223446684a1088e180c4218e890bba3c2446349158ce6234c4dd887a8b370034061859b1795242e11e838691f3163405081e5199e34f419180e891e70ecc4bc442b975210aa421c2f3119a180c2238e93054239923adc09f01d1085610a8866892f12844214215842a40a445488f311f2125c00f875b10f523ce16c8f03119a1e7615090708bcf12442f346a58c3a2fba2f3c58109be2e7a29fc3030656246c0a944979dfa2a0a10ac21511a50ec62948f2a842b2f0c173863d0762088c3ce81ed1abe1d2400f89211c920a0c24b8615021a1a5c10a8b650a82316210ac8f3121624545b282f71962111c7f183dd14ce1d3410a83d10a7e1afc37d86811fae28bc3188e410d4a179a34bcb691b521a5a4a3c9030766242a498cc61124b16dc633479d8f3a) (ReplayFast.packedGroup 6 0x2d433882eb0d8217c42f58269041a082c0278195012902d6255844f08b239243338f6f01a206da03fc07f1765025615582f080ff05dc25586730446003c255807f016a0c1404a848f07b6136c080834502ae11bc14a866c875f397c40340b59c0e01fe111800f016a0b8c030840d0446003c18284ab00fe1ac4724866d146e046404a85f31fd23b5c1268f4501cd054617187af07e628da05ac0c902a2018420683050956392468f811d012a19b424786370be6166c662409580c2103425587be80ff0b8c0308499081a088c0078305095601fc1d78283054a1c84703846f0cda18540868a37196e3dbc2f98fe90eee17bc0528ed71f42139c4af8a45059e15d412684b101f23ed4385407f80c2103422784ab08b20dfc111800f060a07b41d782a51c0e2bcc3368f6f14f2034403f81bf0b1a27ca03fc049081a32dc51b80ad014a2c84563802500fe025405a43af8446408c00742f1946e40cc08cc2cf1219018603081191c921a62030c32f00c2088c00782f1018e032419440618446003c08c801f00c20ebc197864d1e0615641dc849b036d1566227864d210a0ac47a843af8232088c00786532046007c4908e490d2e18545d887d71f8e1eca194c453202e196c07f802085e323bc08c42b18e0e32844ba847f0c8d04660bb8223001e0bc415880c5023205bc26483af114d05be17585810d8217c42f582690ab2082c2e3852d02dd04660628305193e1a8408c811309be19740718329006e00d415585d114f50ac6178864b0cc60ac445e46b1818a0c140df82e909a202847c088448cc7088c00f800e8563126c1db899105e60ac2325c2f10446003c00f864a8cc300e41cc465d838a369224bc6c10be217ac13485591e3205ba178c7e70ca6113c255865d0ce22f442298f03065e421424e84b10e0e32841789085093a12c43848ca300c2125a32ec32f05d61b04111800f0be217ac134855902de160478c465b87ae3432329c6530c32200a329c3b707861fea271c4e311ad192e25586730cb61e52323c9f5112d06de40287fd036e1fba1d7c3af11a110be682842e8c8b020401046278b66149c2e644c989062342168c47f11910ac64c589b282c719340bb411785d6042a007c00f022e04a643e83b710e9045e0078129022e21b40bb902910fe113c16888791c9221bc24182ff05c60c64141849d1d5a27b47f1874b10ee08441588ca302c608843dd86468887137c08280e88253003c08b886d02ee193443f84ab02521f0c241879908861c2c34d844505c61fc41de860310de1dac15286268253193417f887f0f3201841718483093a215c170844f13ea1dfc264886f10ee156c10b82211ed9045e007811710e1003e09481e90c9604a4007824502ed003e325865320520bfc09488591122221c73a817709060b843a58ca30c8e1914735855b0bba22247b68fad08e20dec2cd809f001d194e09481171105192e094860f087215d417c881b16b518ce1cb8bfd20f1183e0af87f28b3711d42cd45d9851e3a6a2cdc48f2031139e21d900885eb20d41b942498b461762119c6030fc507d673a824883e70ed44514129822e07cc0bb812905fe12ac0fa864d0466392432684e70b4639d43a786b30b36183c17a83b71139183e32684ab1409166e1db886889cf0be4460884b0546167c38d85411166299c15dc8971e0622f20fac2e3095626f424e817705fe0b8c724831905060aec2d18e750e9e1acc27381f510aa21ac17a889e89cf0b8c73d80a10372276407241f59cea1d3435f82ff06320a0c0bb849d05a218540fa88651082204442d41f59cea1d3c35985a305f207d422282f90b4639d43a786b303ea120c3a58ca305c2191c2ad81bb0956139c58a80af067e2e6c39044e788b2096a15cc5df109907d615c81f485a30bfc25488ef02ae1edc05e8113046e137c56442bb85e2212c44b874d0c0a062435f828d1fae043471f88bc825305dc25582bb05d6065c452844f106611fc17c849d0d82177445185a31cea2d6c3a686fb0d020c3c4498f03114e305c0948eee857705dc25588ad0ce220cc24184e710ba0b8415d88a71fee1d2c6518e6b05a2191c45285dd0ab63eb419f8f6d01322e6c23a847920b603fc263810501cd0aee15d88a5114639d43a58ca305a2177480542bb889e12744f68a4283e7045c15d81f302ee19342e281770c9a18620f9c2bb095605dc0cb844f05f2127417581f30fce166c416882b0c063fdc23f874d21960edc37d88311dde1b0408f85dd0e8d166e17c815f0772261c301847f1a6507ce2558177032e113c17581f30dde1b042ee882b1cea1d343408f0310420c3e1488eaa83e7018422783b902be0be424e8927130e06ec23f87cf219627d438385ff12da1ac418182170d42046c05781f305010aee15d8aff0fed0aee0bb82bb00c20c3a15dc2e305fe037415d8e750e9a1afc1dc8e4906321fb43fa828310210aee15d815f0ff50aee06e84450c060aec865430f861e39d42c1c74b1946125e1dc88050fde0b841688e6b0bba402c3fe430f8ff6113c0af88c3090627d486586d9112d0bc672c88968577120c46142498e362302119cccf0b1a242c7d5422188f2359a0b1c0a10b0a3eb208bc11710da058c08b81e9910e070e1db888e82c7045c0b1817705e2221c0e1858102c21e0c2d1885916b6028423f8fad1111))))) (q (q (q (ReplayFast.packedGroup 6 0x10762d1882887ff112c45d41db890612740ed43bd85be1ef21a5c7fd08de1fb2197c2a906410b3e3019096857f0bfc71f427b81fa2292112c3b7037907462c68e08837b023400788c1048e003c0468177037a235c455887d05ce39d43a586ad10a60a6c60b85dd199e2a64434855b05ba07420dec49905260b5c0b0878910f906ee0bb86b1002106de050858d05da33520c6c0c50a7d02360bb808d001e124400880c503da11142da8499081a1d24490853f01ce06dc443846708e2043451b88810e9a41ac30586bf0df61a04001841d052227a47eb84fb069641cc0d3818c811b091c0de81bb02ee02340b183bd0b5102360de81bb02ee02342c08224813f12643e7847f04f502360bb80c5060a023424c83bd1336224c04f88a515c21f3c13dc5e31bc226820dec1bb044611140bb81bd02c621fc3018ff705f2432c3a6874f0df61acc23088c3048a0ea41d38d8b10d506f60dd81bd044b266c45641bd844610340bb83bd0382089416781bd1336224a112c2f904f611fc22f82f9088a05dc14d8c1713363fdc53388a50e961d3429e82bf0d361bec1128461029a0d240358bcc859f266c42e41c1865e21c20dec303092616040508a330ec23a841ce82cf038211d427081bd07fe041a0ddc1770376166c32687550b53031429f889e8b3705840bb80c50eaa14fc44941bb844605dc24c859b0c9a091443f886b0eaa06ec44f88c30a7e168c4ec459b82c222b40b081770b0221c414d8c170eaa178c0ba8893114a0b0419585e70222055c2388f6c813f3eb419f809f173624522c1c0a1089113960608e0700b2039a248c585142613940508e0c82eb17742f186590922229208cc60b0231005e21f8016804f009c0ba441b888e106a097c9dd025d15de14d86348ac30c04778455985c61c921eec4a107b9139e2508eee89cb091476644d18446003a257c6370aed12b614a885a87ab17f45fe80e8839f3ec462540fb8bc60f5407d8ec682e70a640b981ce8937127458f446f8bc61582219c905086510e61068195009d0cbe007899b10f10bd60868295850e084c35342758c06324a12dc64f0b46167440b42318b4e1ffa0dbce5f1101062e4f8880482df10e43f9414b82962012068c1f5104621d2008c061095a0044068907f00c103460bb8223001e004403084ab003e03140c5853f0c2a03440b78d3102a1062e030801102c220ca0b7c61502de0584119415382ae09d40a940118446003c0db801f1c92248417e80c5146e185424a8cb7021a0b8c6af82830e9211c4233846f093a3984008902901ce3d1439f844f0316180c12d8f6d052a16fc83d820b0bba061c08c8231113d096e30184ab08b2313a118c49710b5062e43288d1212e22644f68497118a177480c41198f1a397a008c223001e06dc72482fd003e248430a80c505c63984255866d0022113c12d8615212e313a008c119146e32dc22c85f31fd2007412680ff1e8a347c0c58010836f0184111800f0956127424d9039204608c4141832f0f86057c2228177036e20143fd87f513da396c30382f7021e1ff43a68a670df614f419f82f4865f12ac0308223001e126c81c8231065e057c3fd87f50b06396a24dc06102be171224bc731218d0fb64e78e5884630bf415283ed0461105e50f8eec87f312c41e182d087e7120c43543eda04619c21edc05f20290f6663a841518fd02fe6088aa1035a315a04cc3010326162a046c1c5017e0dec04c808c8317041407380e90186137a0bac04b034a05d40c543af815a3a8a1a2c4cb099a1392178cc970b510ac6805823f202d0a56773848f045608ec00e8d27095e10220a9c15302ae361475042759d4200fc5cd41b7860a24b47f38f6f02ae105c23384710cc10406300902c816b00dc840407f954a292462d4065859e0b14818406180fe01842068223001e01943ca8177016a131419f848f060a05442f683d91a621024080841709b6138413a8dc6832f0c140df8f5905d21884268416f895611642278c8a82a30f240e986e9126d01960328176816b10342d34095970a29ea032c0950956019472480b480cb025425580650169052e1dc88c2816b065c3384065812a01fc111800f0f9a0184206830505c60c643338283029603140648065067e3bfc7f383f91c010196111800f012a01fc333830505c60c64141814b018a1f34030840d016a3f9c7b780651a7502d603f8061081a10ec111800f012a199c18282e306320a0c0a580c9018e03143e68499016a361426d8a471f5a34ec1ed85750b8611e40a884b103f21c1c8548ca1075d02d604a8061081a0cfc03f843b0446003c333830505c60c64141814b018a123c51b810102ae11bc5cd84090ab6170c2ee83731bb642a405a414b80c21034111800f00fe1f3424c830502b2054c2378471021a05bc073806b1e8a35ec21d814b0962120c1f6889e8297052c385416f881a32dc51b80a51a750346062816f0ce102d624c890f09621c1c3848ca119460ebc32087c8812b025472480b4812b025405ac223001e12ac03f867105d6160424b409580c2088c0078095018a113c03f87cd0932199c84284b105620ee40db409580c2103422784ab08b201fc111800f09320c1404a816f210a19c42588e490562054c0738af3075a0ea402c8bcf1ba22f1a04ac223001e01fc3e680610932103418284ab02a6) (q (ReplayFast.packedGroup 6 0x1a20ec0051811101e00287da880b001439e4403800a3cc21ffc00512e10fe6002896487e70014495402d800a00b21f8c00515ed0f4e0028826878f00141e343cd800a26d21e5c005105d0f1600283cc878700141e543bd800a25521dcc00511990ede00288e88697001446c433d800a2462192c00510cd0bd600288b485a3001446342b5800a200214ac00512210a160028850849300144814247800a0f12122c005117d08a60028838844b00144b0421f88ae101a0fac06700b20dca0d9ca03036626e20f4c37506e6115c71841db877622ba0ebc08101be412a0e1c57f033506f622a8ee88377013c10641b78c7218ec022418d800a226a0c5c00511a905de00288d282eb001443d416f800a22a20b1c3b310c105860318dd082bf122c4e9414d800a223200bc01710c9052e24284968253001483340918122244c2f088e68123177c2f188ea811b2bf406a8ba080db164c1f14011800a407a007c00516c900361e8843f0bc900160028161001a01b400780910252004400f8887111602340e1401182ee160c0084129801e0244062801f02ee04a4046853f0d5504a6062892105fa18f4255866d070e398416281ab040e14cc6964091801e0bf400284ab0122183c00881bf1bf23a344f9874302ed02461118090801f003c123812910f23c0c3b2886e82531d94771873919420ad473a8b3a812300140af863d02523c0c0a5406d801a001483f8091110601b4438801f048e229a036c00d0c7a001483f809111060cf40bb814d011a229c7818893050a084c35c88a5114601b473a414d801a001483f80911106127424188ab1ce63a9a0a5c24701b904a60c587f2801b00140af800c81a309240fa400d801a04a440288ad011a23440488f03057e03444484129801a058c00687f702ee02342278581114e024478184a91106224c4f1829502ea0434160815681f71e84396872f19421adc761865e801b003427140d185ea227a006c8330b8a00342e28177036e00441738d5f055206340bb400d81a2003c07d800d113a04a4467400d81a203ec2d7800f09a20034437887902530bd415f400d8e361d2c2cf800d0252226430a909710ca28f45dc41298e361d3c35988ef057e02bc08689b709590036006817681f7003c0de8755106d03467818907025206f400784ab05f2352c14b8c18812306ec2684061837e0ba42408a6503c10016030809101a2001407d808d003e222a07dc00503d1027e4ed809e812305bc002c44f000901b60ed874a800b01b400280d1003e1d5c00f85a7113101b60028177031a0342002c0050906127419240058296001406890390c3200140b185c4800b00140bb809100da266c0eb87e680db2bfc03640918c3201b62ba82250fed001624e806d000a1ee4465400580da02444d39085093a12c438586810d361c2437986ad02ee0dfc33f8005100902460368091048e232a04fc301037e0b9467882d50146026c10e84db176e0082048d085093a12c4385869b0cfe201407e879b043d01c66508ca9117501b6036822508fe10ac2ba406d813e12740bb807115c215d432683f90e121c2c35686f30d361a040364071813e12740bb84b10e121c2c35686f30d361a0411482d10c9a01b60bb837f048a269c002c0fd0f360a6c2bb85e311e20fc407d814d0c62145c27783d300da01c484e8d410ec6210436986db000a0b7433b855f01210b4624e84b10e161a6c13d879b108d08a60bb87f70c9a200c38586810695027e4cd809e844b0b5c149849a813f05dc04f864d044a0b441e18574844b05dc3268107093a12c438486f3044a10342558459045209161e188c8845303f459042258ffa28ec4d0409f813e229210fc84d086621520edc6b70383405c499900a833706fc18087e504d206fc18087e519ce065410f84d303c50346068819b001e076c43f40d181a2058c0cd812881a305dc0cd800f093a089416b829305e6296436486cf19461b143e7887701a221fc24187a508761ef2068c19b001e089452c849d0d9e1b143e788770d8e3284068817703ae0702112c19b10e107d649e859d1271066e0fa822502c6066c1dc8445001d089630c819a83eb066c1dc80cd02ee1274007846704520edc22784b10906228c0a581d7133622f20cdc177093a003c111819b044a058c0fa808d048a13941de848f07fe101473a874b19460fcc258843b083a0afc1eb88ef0226100a20ec86511a20b743de43f388be120c1f984c917723c0c44f44038d86137c20180e8880b003c0cd822502c611121ffc00f033608940b18707194239d422243bd82c6127484284050e0e328473a83ff118507d60bb849d0aea112c0fa84b108761fec73a874b19460ef440241f58e0e32840fa4225833612740078225083a0b5c1498cd30b46107a222c1db1185107e04688bd083e2cea20ec3b7045205dc046849d089e12c457881d7114d0ede24e82290f9e229420e88ba84531c1c3888ca10d0a39d452c88a2844b003c0fa87530d0a29643fb41f59cea1fea0cdc5af08ce11840cd81f5089e089446088cf0b4620f2112c59f076e2f3c22988bc83eb05dc0cd848f001e088c2558445037a2424241822511860b9c00688611d9208a46a5419b893a07d43a886c50f9e066a230c2f90aea11845ad4467801e07d43a9868514b220ca225c80508961ff2230c5a30c9d) (ReplayFast.packedGroup 6 0x9d613a816e864b001c0c54275800e062c2da82750b5e107c003866d18d109d613a82ff000e16d41924275892e16d400f8275029a0ee43aa818c864b03141928920892f16d431e866d209209140068175031a39d43a786b3143a0a12249c55307391246024848787522dac222429d853a0b6c368824488fb11a46f8446b854223b2231c24d042e0aaa09cc139070a0e0456e413998de0e0c56f412f93ba04bc231812102722d82231ca79024a298214fc485053d110670f8f1506e910fe3618bf4883711ac705440988d637720b1c8ab02c6233a200c15d1dd50f362488e9282470bcc749874d0df6139c21f84a10c061d1c0918ece8423223c07e88c882c705dc0b187d91191058e2208ae70c06058c108810d113a0c0c3c3800707990f7617986ae87330a6c08b4387891a1f72197c921018a0bfc00383258cda0e1c3d8831e84eb0c1400382418cda173a0a2cc630b76316a057c4bf1afa12e200dc5cf065d005e3ec8ed5017a02bc4a790d5002e395c25385b50b5e006c13a824102221dd408283990b2a0c9445d859f05f20f7425e831b156e323c5eb847d028a04c448e876687bb005c4a7801b04ea16d486a824102223b5405e8775073202bc3ec8e570b5e041419288bb0b3e030417f83dd039203a4724856f08020c5c1308a0705a910062ca81e70ece0a6c07e8b4087bb16d426684d50a92374c1e7c1f706e50e6676a80bd020a03044a7848b1286131c26f834308fe0e646e983790ebe0dca13ac01b1cae16d42d787d91daa02bc00b845504ea0c9673a874f0d6626dc0064275917611342cf8c4c8483395c2da85af0fb2435408680170482250c19286150b4209d44b7424180361f6486a810d002e0904192896f05f20ecc16b8c3f11fd0c9645d88731179090676a80bd05fe435451b85910182047472b85b50b5e005c253848b0b3e03c417f8325048208845038a2284830b8c18b824110322d02192c61505fe0c94662822105c60c5c120860318f50c9630a8603147d0c3677f81f7807e03a200dc5b50fb23b5405e80c1015e4354086894f05fe005c25382e506320a0c00d8a6f0972098421d8325014203a40fb810500f20da423c811101da0e6c16a82a9003a06e483d85dd061a2c144d489a3092625da192c2ff05ca435476a80c1063229bc1308f89094e12e482487d9017a0df40fb816d0ade044466282a9008e276c526824c83ef03a40828369198a1b744ed401b85fe0b948248e570b6a16bc3ec8ed5017a02bc4a790d5002e11b424584b503ee1804082807901e2044c08882d50c2a06e4192801b0bd2346c7958dee80370794718801a864b167c2008993061b128c5d7401b8036113422383b3134507de82484b5091611b417f82e506321f6476a80c121aa395c074816d013a15bc078811302220b5477f82a916da07548608e6e828b16d42ca85af0c2623440a28c8e802f1f6472b81f7064a005c18683cf076624fa1e7c4a31cf90c9619283ce861b21bc1868f0310f10f3e2458e57061a29bc4a443259cae21d40fb8e57061a128c73e8b1710f107de0fb894f1cae21fa186c30d1cae21da189c36901d107de72b81f70fb221da0fbc30d03ee16d4312430d802e129c189830d02ad0c4e72b83030b3a02ec437430d821a0b5e30184e70dfa336a10ac291092508461e883dc83ef395c43c40179cae21d2006c0ff064a0034253801710ba12ec43582df21aa043414d85e1022e2194781885b05ee18144e28a250cbe417c35e41178942180c2238214802f03fc17982d70526005c434830b0d8e32846548860802f0bcc00680ff064a129c33e8ea910d6217c2438ced0e721d1465086851d26130c432815d1e061fbc42d8e5708c6215a006c32508aa03fc00b800d10c5005e22b8324801b03f443284a101fe0c9400b800d10ba253c43540ff822e21ac19280ff10ca364410840ff81fe217408b8abb0f39045e4308117064a199443481f71cae0eec3f7421190c6121410841f790ae045c07f885d05e6216419284a70c6e0bac332886903ee216c1818f031e3e004c7b581588517177c24286f4822f2184186886b064a045c3f78e5710ae03fc42e84a71cea1d2c6518f4905150c3619284a7091a12f208bc0ff10ba057443084a301fe21741798325022e21ac55d831310b60a841868ccd0d8e218c6508eb91d6a21942ff831d88a21e4a08bc861077621a442c8117076a217a145c4b710c5084607f885d05e62b9c2ef8865132e0a2c781885a82c7128418e8eb481ff216407f8e4910b503fe192885902c6219430184a11daa435402f810d05ee397c3a686bf0df61a04760886309120944171841b1436278408e83cf0422177407f824d1a4e1022249c60505ee177c1878e510d0e1cb20b1c325094e1154754885f092619ac0b1449393f20c920b1c16310d1124637e84e6891f3db423885f88907111c3d04481836e11ea23fc4cb20090bc668982f088df217c2b188b888cf21a437888b688c32cd45d581311539117e30a8aae889f247c5de4401888e10020f3c1e7089e29f40998a5a889f04dc09e8b22889743cc016444587520f1a219c2e905aa1ebc532809d05863dca0cec0a10b0a0e6a009c63705d63c7c18184a7091a137426a85510aae184485d8fe908f61c0c1f1858b00260672215c94f11550016002904e883f00144d54007800a))) (q (q (ReplayFast.packedGroup 6 0xa74164814f03c619640ee84af01de0934153895309b1078e12482ed0c6e19240f1850f048611ec2e980ef0bf608f405c84d8848711d41be80f7048638aa14ec007142203c43c34287859620946624097850e025c1fd80e904920bb4050850c850f09246b28006812f092417686590caa333c00384b301d2025c28683f5095d095e49d80b884532a7c103c1a5181d074e23085b7032f2eb454f8131166d061e2dc8c2c82a7001c14e41298492123414e40ff9bb6374c1034001848e101c37580010e69027e2c2809e81472d0c5df81311559025630187fe80c7166419880911685001607f801f01661854007801f0b6a089431e80dd056a0c140c68197157a397c17b80c90e9a1afc340800505c63a44205830a800b18f40028f6f02ad00162388d3b0009003e00f80630b02161404a80a301ba04a425382b50ce2003c30a8153005a0fba0a9c0db01aa2ae412a8b0e8253028c0318585003e0c1413181568147018c1c683950952028c2a28353076d028e2be828703a50256031838d072a16142be801f060a1e3c15a80950952028c2e180b313fe055c1de80331e1a109c12b40a387920a1c0a84095803e42fc18280a30066095405280190129028e30a800f003e046415a4063803e054c0518ddb02520a2403187df217d04a609480a302a61bfc1444129814603fe2da801f056a061c07f40a382a60d5400f8ffd07f2028c1f983530952122c22a83df08ee0ddc3c88341071610a424040a387f2007c0a983551ffa0d8400f80a30f1e0fca002c2a9020e0012051c4a9003e0aac4ff8ea9014643cc114812902dd0fe60a984a9060a10b2144cdd11e3234220a9c289003e0c141fc83ff02a61f9c05c841d094e35fc24787410c2a031c30080a50f9a0c94225c6030231054e00f83051bf2054a20ec5b501ff089431e80fe845316d4112801f204608a21ffc289003e0c1415487cd02a7098c0a943f98512007c18280a3146e054a07fc3f101fd0a2600f830509520a244ff815706860dc422a842707e70ad41de8118800b16641fc82c3000a2d0a1dbc2890ae627fa144c03313fd0a1e0db8d9a84c732dc51b80a4838b1f840064197877a095a0c3c44b054d046612b8bb0822f4044006410b9016203c573880881ff003c13140c58af6079205cc2a308d501f617586650215019e0338dd0803f395c00f807d022e003c30a80b908b2257462740b981720a0c72b827500fa045c00f80c502ee11cc182815908e224840868cb70e7e006c7b685bf0416061c0c68119077102e672b807d022e0c1418c82c5051101f600f80c5124202e451b807c8173395c13a8177018a14fc05c81970446007c00381c503160bd41dc828701fd071672b816e8173395c0a68e57000e062c72b8921021a007c1cc83b880fb039c4908059003e395c13a8177000e19c41f883c91a1201f427082ab001e409203ec01f12420314066830503da01f465b81c5040e0edc1358c7f161a31d429080b887df05344cd816e853b0ad41f7863d053a08921f7c2b5005a392487943d38112277a1e5c4a10c06111c767430f85ee31b207dc29b088e180c25080fa85230bdc14842b38c061f9a148c2910c0a0c3c767872f08b60fba147cb5716b218745a640938fe6024c4424005800a0532143c2f311c5095e06d8aa284270a7415a41c1851e0a12059c18d01660ad400885b5044a18f433883f1056a00b44ad40b3856a00b40a683bd05ee0a1c059841d048a128c32f874b144a178435b8225048a0a1c10982f707960ecc51282f50bc6070416840b3805a053415982df044a0f2c3a6874f0d7e1acc12b8175016609121e5ccb10489095e016814d05ba003416f82250b6a084c17b83bd04ae061c3cf854a861727844bd8a1a86130b8c41d42ef8cca1f42149c3f3111d0a2617e8494831306340c481748453112c1e983cb05de0a2416d830b0d8e328472d822882530bcc1ff812906121b1c650818d0c0a0a4a1dec605031904a6094816e8527197c2518244844b062c27d855102de195c0168293077a16c411242938cae00b41498cc88117022c16a455f895203047ea45518aa2062a2abc02d05691546814817689f7001c15a44e786063c7c0ab81111411138e3ae800c89b7051c269c2fd003513462f084cd8bc6232a264cb19024e2972261c35917cd12ee083814287e717842f189b0877f081c5e2820a865f315c2dc8c64828f395c08bc32f022e0bf40a38feb076f2484688876885cf0cdc5c442c385360a8c1db41179cae001c08b818a84f3314c2db8c54849312340034147818a051c239853f077d06ae31e9052828f0c040628e0704d61da208bce57022e0434490411783560a0c72481470772045c0a641ab8492357c16281aa84930c841808d5f058609e4101853f1cae0a146af82e505ce09241a583f3097509266af82e705ca0d2c18082c304f2080c2da85c104920a1425dc2a31855092612480e7054603346148afd1a5e10141b18c2483f707ec6fb434b8b7e1652124c33d0696159c12444b186022e0a24ec383093a1a52256c02b0706035c255c339093b2fe41e2449b8a9a3c5c2d944998c0a224a092cad1157e049456144978126228213dc27b110508564528893042a22b220fc81d16ad0c962cc8107146a20745a1408381060082049c09300190a762da801084eb09d4192829d0509) (ReplayFast.packedGroup 6 0xac2dd8be900920dcc2848acb00462fc45f18519170e036c26185b50ee22be47908bef14ae148c5ed404980062a1c012846500562e1c261845506b6049c5b381f51ba100ae0018a87004a11542328be700562be40698049080a2f8c1ad8be109de00a46ed8a8708ca2f9c5ed8e970a361c7a015c02b00ea2f8a015c46517ce000c0258e97172200ac6d98d1517d62a1c02683a7069e10c43704075800611940258e97004a11546ed404b80062a1c012845500962f6c03a8be31bbe11cc5b3407582062b2c0258bdb00062a1c012845708ca2f9c1a4804d06e614245f484eb1b3201d2081c04b17b6000c543846517ce035c24e8be106b62f8c711807597222faa025c003150e11945f3851b0096040c56580d700462e3403a8be10d1a09fc1ad86ed0e3a2f8c1e285431c460e14276852317d62fa45f68bef0a9a05a2081c003150e012c2328be70a36040c5f1835b17c213bc01485430e3a09fc21541038102000c2328a8717ce146c015802508ae0d241b9850917d213ac2a18717196a0e846d581ed04a20aac21380d58196017c86a4003804a11542328be706d20d8c0018be117c6146406a8103171a03aa081c0d5004a1154001836317c60da45f0846517ce16d426185bb17e22fa43008b9115962f6c34a86a3045e11aa06ac46517ce009422a800306d22f843008acb01aa038e2a0849c81ab180456580d9170d00ae012845508ca2f9c06a836906c6000c5f08be300560e5c3008b9115960d645f5838301c500ae2328be701aa0d8c5f1851906d22f84012845500062f7c3008acb00562e342b484c30c561a4a06acbdf085a2a1a058c3a7080d00960128be101622f8c1b18a87005211945f384ef01aa1c6467c833b07ca0d8c543847316ce109422c40d5820603540588be308ca2f9c0128be109de04245f7842302c20d6428a8bea821311945f3802517c213bc06a85170a86187426185bb0d25040e0588be306c6040c54340d581622f8c1b18a8708ca2f9c3938e97036a2f7c06a810395f2034c17140d599ee387c5c8810306b205dc2e585c7062e194433840b1804a2f84232834906e602c4001828501aa03ae3008aca81ab11945f3838301aa2e441ac8beb01c70e9c00040d588ca2f9c34a86d3196a14645ed839700aa035424e80cd01b237942ab81ed20d20aa206ac4650a822f9a058c453081a0094232834906e62f9c28c8be101c62be402882531c061b7c3728acb0d5200cc0a98bdb016203340cf8359080902c60b382b500f624b406a802d00b204241618b67164e2f7c01780eb055219e412880b10321067e012846506920dcc2068be117ce038c57c80511c062b2c12986e10dda0ea439380cd000e10141e385b50b760dfc20e8bf117d20d2c2f481df033e16b20a9cbe700b62e5406684050b6a130c20e870f028e29c2071c40d08ca2f9c28c860115961a5470186d300aa35145ed834d17220e9c5f5402586d22a1c012842d17bd00961b48a8706b62f8c026846517ce14641fe840d08a60d4437286a90d22116c0718a87009a11945c88bdb1d2e0a546d582510552054c19e85df17da08fc5938025026200b403a40e3950e2be406982b5080a038c2dd850917d1116e1b48a8706b62f8c026846517ce146420683510dc21bb4229835917d605dc1d385c70786142406b8aca87fb0da4543845907fa116c5934473824e2e1a235c6a517d91196214836d150d116e0988b86888b158c006442d827a2e1a215c42b00e910a62168acb01ae0d845f1836717c20e0c21484451a9a15245f58513074e3d54227cd55078d11162168acb06ce2f8421484e909fe12b45f485b719c62faa216c42d170d10c63768073078510b62168457024e04c45b38da3164d10b60358b8701b6109c15a442986c22f8c1b38be1085210ae06d8b86885316d41ff842917d214743ac44298b6a0ffc5f485bd17d60e9c1e18d551ea908b6133822c884f2e1c54380e701d204c40938b270b4a2d9a20ec0070cea2fc2096c91f089e29fc0968b62873b3e44347839c8827349c70a8f3919fd0bbe22a82ee86270c4c70442e185c200320b4c52f02d1104662e81cd15ad103e2a087ec87bb128430183dc830f061c61440ff995e03fa009c01302a5100e069844487ff00a420143cd85e60f3212ac0df04a909d62968e3c80fb01f40a94017802e09d21c3c38702a50fee57a8006825304a485d43f9836e1e9a1facc2b0b7630a21f9c99f0fce3b7c06e43df88ca10442078b78876f2dd4232841318890e56068815d04b50c2e218847a85eb0bd41da824485ef171c13c880285c7039c15a427985c609e2176ca9b0b722a7a171c5b90b763172165cb0101a62a6a034c53900d21294684429d8b4a050a143c2a10ab909263958ff081c302141be808901c1090e0b686c301c9025e003894f000e092404b8d6483a302e45d0409785da001c31b8e95012e074403c836d003e16bc14e84a704860a1c0c3429d894e090c61482878172139c1d24243855a139c155423d817208041d241d1800e3a5411e81d1000e0c1c215423d800e3a5412484b9097e1294334816283c7022407241d188aa058a04bc1d10492025c1bb8589000e3a540f1852b0a91078e04b837103a3074407341dd8a7226020e8c00708ae025c0e8800704920bb431b894f094e02f406080e9097a05b404e8775050e)) (q (ReplayFast.packedGroup 6 0x38e071818908c112e655a8b4f02622f520c4c34f020d038e07183e5055a0e9461540e3869e0db41b480e306da0d8c1a780cd18a6310c58184050b6a06240a240e38b32037c62f8091019a30e462980e315a906260c48c5f0b320c9c15683a51db106262ee8188896f0c041df44b5855a162c15544b386520c5a257c2d11a2512b61a78316884311ec21080f309531b0c12444a79e8a00d4252c30302221b9a0cfc7f3033e201224ac131023e29aa0f1c08503c63bd2249c1ab0ff106360f2818c891f30340d28a9c891b0f14245cbf91c49122616f8cd0838b025c175900e80eb07940e2400580ea001218ec31d0009089611280048317062c002402d805a00120c4c1890009121667e80048427084c002441388260012177c2ef0009035606a800480d301a400241bd837a0012124c2490009120e70a80048903253c002447d9d7e001221fc43f000911de6f9800488e727e4002441b88360012237c47d00091026204800488d71f6400240af815e0012233c7870009087e10f800483d307a400244658d0600120afc15f0009118e4b4800488b7285400244598f1e001222bc7ab000911563d4800488a719f400244518eea0012227cea90009110e5378004886312dc002442d939a0012215c9450009109e2b78004884b1bfc00244239286001220ec7c500091056491800487470e8c00243fda1aa00120c7c18f00090fc676e800487df3b5400243e79e9a00121f2cecb00090f7e74a800487a735fc00243c79b1a00121e1cbf500090ef639980048773364400243b79b0200121d8cd6500090e863a08004873f17e4002438599fe00121acc4a500090d462598004869f115c002434d88aa00121a5c48900090cf633280048677129c00243298cd60012193c66900090c5e25f8004861f12f4002430b8972001217ac4b500090b8e246800485bf122c00242d187ce025c2f440e18a9e038201bc99500fe00dc7478217003905861b1816101cd0b0e1d282ad030d0afe002853309161e8c2498044857303345c38ba314e61a2c5cb42b7874e147411342b58042205411b908285632a5c545829d80aa14940c8422d800a122c29382f0810703b4116803b01050a6631d863720350a5e3f386150c0630c214ac9290009012600284a508a20122148c5b918d10a3628f83a700aa089a0d1c02313ce068c0d78a8a850b0e5c6ba907884ff189c2e44253874e0ea46168b9115f909161c0838515c5090660281a5152908fe729823e83ef00e40fb423f9a0a3dc41ba422f81b22b62113c44f069d01d60448074844b240486a421386060cac29f8787017a0444221420f81ce14240ba41f184961c8c0a1408b81160c2a0b4c11f02d107ae56680cf15f907361ef83b683333ccc19981988383070409e813314a907065498131165906ae0ae88a083370a6c441418d839e00320c5c48b01aa0224040839e83133b546c087810cdd05de5398a63023e29520bac5cb02c20dca0b9c485064d05be23182ac829b0e14642400f8542003c8384141899a2242045c08b08f504fe13d810712ae2d0a091c3770086050a059ccb7146e02aa04fc84710aa213442782b9090a048a016c4a7060635fc0ab8111098d0046233800d0aca11ba007c2d90019001e06f829c800b0914007801f02ea39d4003818b000a05bc16d87530d0a0fc439d400f801e02cc00282b5001e00b41f7819a801f43cc002c011031a070400281750022063412284a3077a39643a686bf050a06241468fd7021a0afc1dc4005801e001439c8ca10022063472d8244801f0044112818b000e084a002c005001a004404f813f0892007c0078140827f004409f409f800a06ac00640058c7a0bf4002817703e209040a64005803e0ad417a82fd002200146ea84a913fe0b443db8009065204fa008c2850022001c0a38f03031639240ba83b9029a0a640cf4011848a0ad4008809f077605da04fc2b50c9a0bd2008c18b056a00440a0819b1c9205342f082df050a0a5c0cf8483079605d439782b7013e1ab435b8ca3044e00340b981cd0c85067e2f08c1683373c0c1dc4169889a0a420b3c2c11b71054e1d383a91615050617a82b4827f0ef4122818d029a178425182df061d034e0698aa2821313743478f8082070c040df8d3e818b03141cd4063820e018a075c2e91eb2066a06dc8f50bbe23ea03ac08119fd012e1078386809312241eb8e8b07a611ea015ca61082a29da011c025150e000c0118be4804b000c5f28049005600941b58be700062f94314862317da36d45f7402b80062f940158bde804b000c5f2802506ca2f9c3148bed0c462fbc3178bdf03d62d9c0958b86804b2f84012800317ca2f8c1b7807500962fac1d3834d0dbe33e406d8bed0c3e13cc5f78bf107622fa206dcbe300060dbc03a802500962fac1d3834d0dc21bb45c38be10a02036c5ef80eb0b6a16dc6948bf117d2135c26a86490b1e26242fa837f05620f1c06680dc81d7091c1e1838301d61c3206dc00302822f92025cbe300060dbc03a8be1004a2f946d88be900962fb4316861f09e62f7c5f786d31bda35143948bda8097000c025836e80eb000c5f285210a3a14945f78beb17b637b45ef862d17da012e6e08bf080932c9c09a8b86805705045c340258006111c5f24023827e2e1a001c46517ce00ac2a08003150e009422b846517ce) (ReplayFast.packedGroup 6 0x5ee02d840b1d2205ec12585d10a0e257c10d8a4a82f70aac180826b02b501f600f805b1ffa0e14238840b1d220084065836f069a0d3c5c881f903fe057c03e82ab032a068203ec4790496141c2fb8dd70bea14dc05c807d030e0554618415f869e0ab41d282c302be01dc173415f84222cb20a5c2e1157622b2097cc41053a302a065c36b0196026c097820b1a5614b418081ba825f18041c28471050d032e27f8b9b050d026e134822c80cf30dc033802480d330dc033c1a71809017641688ad0bbe180c0a5402180ce008402e836308c9017602e80670042113c0348e96808b0b7c022406786ba14ac16f8067008b011464b85710a91019e1b0835d09fe2e6c227405d869a376c74b402185be011c06583431a4e00841c5809b00ba0d641aa89ea80bb032c693802103aa0e4c0af805d002a2b1411a851106860d041ad835f008e05ec2428067025d05ee04d8ccf0a620d5c2e387af05fe0f1a010c0cb1a4e0d040bd835306ae00820bdc2df008a15e486840218196057c02e835b004105c6337807e804310b42888ac504560d0c19f80470712008400c83e306761222010c02105be05c4079833b08f505c623780f68197057c02e817b08ca132c1a9835703063ce471385390a6a14c408a804702e20d241b180cb1e223b3411a81b9031e0e6480641b9870a11c4215855b05560c2c15d807d087603a452387fd01ba00341e8849f0606055c78f810d0372106437c86ad131a1fda185c0e90fce291c40185410c063162065cf39070a0dec23a80cb055a0aac0bc87c104ce381401040cb9d3a152c06583ee8307389c1cd84830cf600f41bd818303020084115879701ee099c17f82aa82f70b7c0af805d022a0114285839b17360c2c1a68dd31a120d8c0bd80e7217d05ee0bd83ef0559045616f811482bf0b7c295835d0a0a011408ac379192e3ce41c2405d892a01740af80a1022a2e4c1af847682bf1024209411580ba125405080c50af214e483c840902bd017608a805d1d21045624a8377022a41e224ac363069a376c83c415f882601741af815f1d2112160228a27030106ce0d980028363121401181af03622a6a242c0231f0e2a4a23ec18f07aa1dca1f2c3e51c2e3a7423f43fb820e129208fc3d5092a1322040c11f0101076e22d81da83e338c40f842918522316a1dec1f70d850d1e2cc881d18ad0af6734859d0b3e21d215dc2bb06760d1c18782df05790ee616f847c8577121445d82bb07f60ee421d83471146230c1de84db0bbe0a0c43a8b05069a22f215dc3fb077210ec15084ab11860a2c5738605057512ae45d8485868e12b21dcc317068f0d1c19483b9090a2b9c451448588d622ea22fc8a302ba1fea1dcc3470652228c16d82a1117a0ee478188bb1ec2225a1a3c33d11850bbe223861282572e840958b72856b113c22f425b812a096c633428786da113a107c5c116d1047e093811f14bd020653681311635017e1b9833b01d2039c1e7808100be169436187b5041e03cc1c8834f068d083e163820e805b0cec0168ff901ce053c51182c7008e083e382824c83370ca423985cd041e03a203bc2ad06760e7c1d08077027f166409f828702ba066a09fc599027e05741924077867601dc15680e900f203941d280bd03de18541678c3080ef0ab41a682ef077211bc25d8599020e3c0c4a9848502ba0c9403c807701ca02f415a43ad875a2c22252c09106622ce224bc2a1092d123643f886f10e21f1c43b448592a604fa0cdc19b027d0e6619485ca84ef185429786110bae09da15ec45f0ff60cec15e83a111850af615e83fd05fe04342e78473110e0e6445e42bd9146057445182f3067610c415e88ba8097012c242445f88be1fe40edc1db116d117e22f88c107821fea22fc3b3076a200a122c24518c11116076804100410cce19d833287ff0c0c252815681fb0844222889101fa232a1fbc15d108d0f9670b85e91e02063a1eac4d11112177c44843c5865217220b2ce2519e6059219ac809079a202a17bca4705ed08764ca833083a70a8c653418986760ff40ab8303055602e422f4147855a0e9453a414186760c3a071c54f0b2d00be017836d01c605041f282ad074a0fd20a0c1450b6a005c33740e3805e0da41b680e3069a0d3c0a385cd067a0ca42cc82ad074a06246178957012205044b389630c7e23f20a0c5df028106261d282ad0b32062407e85e3020e2d0a0c4c599031217840a04189819a31c427a8381078a2fe419a4147911e0a6c1a7834d005e058c1f282930b320da403b80e303120aa40a388b7020e08441c08b48828f051c17d82df073638242418c971736137c20e839d08f208741fb4189819a31c40f4838117ee22dc70483d4805f0d3c0838189005e038c1a780cd03a608441ff80cd165e0d6c1b38ac507d22ccc278802283a7005c15683a503822e820c4c02f01c60d341a78189091a074c5b484aa891b0844246859905262972255ca55153616ec108412182422c4c0988b5c824304840938b1c891b0f940b143e9974a04c459841e98702123209bca81014604cc52e402f869e041c2da80e3019a00bc52a83ff165e0d6c1b38b31166613c401184bd03d100be2da80e3019a04dc2e68367005e0ffc0988ba2805f033454a838109ea00bc2554137865204dc53982ad038104de1948131026e0fa225ece9d1b11)))) (q (q (ReplayFast.packedGroup 6 0x407440378ab6141402283670a92353401b839b069a14a46fd892505be0e6c050860307e501161b38044806f141400083670a9209d46a6839b069a14a40418f531bf615642a580a102aa062c03e880301a6293a014c367008a0e6c13a8dfb0142005602a807d00aa00841bf85b5002a015c01b8c43181a314c02683670a0a35341cd8c3918ba15ac01482b718be13e471c4057800200841bf809b00e601bc08a81a9180e0adc60740379e72142c00086890042389c01b817f1a4e3c4411583731c2e0e1423f818f070e00141558f9100ae048201bc50b0002163403f8db11b7e0d3401b8e9d0a9601cc12d40378a16389c15582ad0cde00dc3e0407f8af2144c79c800100420dfc1b98c1d18822b4c56287c101ae0adc2488c551e8608142d740158b6a015400080210a7a06b483c8373181a00546938ac5199e01fc3e04055869e0004010837f152e2a2c54e80550a163ce404c8d2706ce16342bc8a9b0bea02fc058852f0c3a2a8a03fc07f062a05c2058ca9b153e0bb405840998042000454b8373008a2a2c02a837f02062a7c52382b6806316d41b883730206000c065824109fa389401886d31a8a123c70b851301322a5c5458e39051902660d28c0701323d52081cdb11a9a2a746068505034a10a2061c02100020dcc02283710b6e00045b480ca81070b7c64b839b004200041b9800506e21a2400e82ad04460aac1bf8083000609040b281cb073a3de4500866e811b04840bb40838ad614146fd8e27199e1e5c337803784ce1e12002c01d0556000401082ad06fe00141cd803706021a2410b8cbd06e637ec0f6837101ce030c15c868904a2000c1208e250da632d415881a5024e04c45b78083165100de000801d055a0aac1808689042e32f40108373000a0e6c6fd81ed06e209441bf8003048238943698cb5056201f40d28c0d0b6e08b46074005803a0ab415583010002085c0108371069a0dcc27f8db1006e36fc002828107b6023407487e7148e2bbc22f8103153e065c22282070045040e2ce8802819708a4001408d8002008414a8371003a0aac156821706020dcc27f8dbf050220fc3448cbd05be37ec1c6847b06a23de200ec0cb003a0004010837f024a02340a8812f032a064c0ad8275004606bc037810282a30004010837f013614cc0c9815b01362e44281827506ce008c2d581af184a308c2458402811b00040a8809b172202340d781b5004609d41654151819a01f40008021025e06540c9815102b70dcc50c81b082a309d470b869d004606bc817412f860241e40d1856104121414294804e824b032c03985af019600841bf82a3022b30940268103984a0adc61640cb8546032a067ca9f074e2a5a065c0011525026e83c8e35034501f6039880280cf00040108373036241e41a08d2701420afa00ec0b900ce0004010837f15263094026807d003a30b203ec021184a0004549837f0a060d3403e83670136308c27485051efa00a419c81a318621b4c12985211a8a3d5203eca93009a06c483c8c29065a094c1fa840680cf02e40008021152630940338c2d1af23a646a6907880cf01341bf801d874e1474039822680030b7c00e892d0002379422182490785007619d800100420b7c1d88067069a01e41b6836900f600640f78f7100fa03c400e82ab1bea0fbc17f86150b5e180429d839b070a15e4110401d85be0ec41a6807900f603c419d84a706d20db41cb801d0c0202841db902b0c650076072839b029e007203ec42307fa0f0c33782ab0c02025c3e9839680f712a421f40678002016e22c82df0762084c1b683691ee20aac0ce8397022a390c84584cb1b0501661a8834f0c6e194423d85af216a03d412682c302c5015e7958267086e11fa022c5450a8e011201bc20b060210e2000c01f006e000401c8021172a01ec66f83690682082c02c8269037a1f9c0e684b70c3500de00f82fd000200e401080cb05be24b45ca807b19be0da419f834100b61f7c02c818115f60efc21a81cd0ffe0fcc067839319f60492000c02101960b7c1b7834f069a007c000805b006e180402b839b070a1b7420583fd09023dbc20d86e31c92365c23f82f100ce01a61ea832e80cf08441498b3880b70ca40a8403787de000600f802101960dbc1a6837f006e0e6c01986011ffa2e5410581f50002379c2584001855602e46148c23184a2bf41fa83a9000100de00f802101960dbc1a681ed00b601f401b80571d220c141cb82ab04a2019c1628239041201a42df815080d30dfc01280691c4a1b4c65a812f034e304439b861d1825019e01080cb06de016c00f803700ae3a441cb82ab04a218041c28479000a01f4030840b069e07b41bf816f0ede141c2fb85f51c5a144c3248067004a0a4471286d30dae32d437682470132069c0c880551881026660383a7181d00de01080cb06de016c03e801f069e059c08182ab0602085c04c807b016a141c2fa8649006d026601080cb06de0d3402d81030556082c03e81f51bce0262081c05b003e0084065836f069a0e5c8458e91020602e414b407d855a0a1202dc02101960dbc00f834f00b63ff41c2847100fa05ec15683a50306056c162820d12be09742c38c2f03d620720adc02101960dbc00f805b03060ab41a68e911ffa0e1423c84710816056c0af8f6f1a2207ec1394183874a0ab41a68301052d) (q (ReplayFast.packedGroup 6 0x58a02cc5c90aaa09fa02bcb6d197d015623383030556004c00382f500420d342338303017200ec5d080458c2a0b3c0938b8080770b3c0c4402b80420d341ad836102e9001e003801901720aac0958c26800f001c00cc32b002a3c0c03c830c800f0cec057801305c611a400f846b0032044c2af842f055602e4003806b00f233ec361824301ca0f4c1db808f059240ac0be8063072e0d9401d400781ce001c074401988d628dc05682ab03a20b3c30a80b9003204d463b40198c2a00aa009c3b1028211ac19d8013005e041c0f1801900ae019c02c809707fa005c5268e4b107e084414989e508f50066009846b0282110c00580150c2a0064194833d054e254c2cc82cf07aa31f200cc3b10886002c00a8013005e078c2358141149a006404b832700a900ae1678b448033185423581070cde005c108829302aa2d52009c1410676004c00c800b043200ac07480ab012e0ba4022806d0cde0bfc34f8427198a3e243cb8dc51d66276a036c0450026002c00c802b01d202ac174801502820ca40368a5105563f44037406d8676276c23d80f300dd0116009800b003200ac07480ab05d2025c073801504320504221833b08ea11e4070837d144220940458c9d09aa0bfc0a780451ba602e4337812d05760e9c612402b8026002c00a80190762110c1b6836900da078c1be85530c2e00ac2e3827901be055412288b680db002c1d8833b00de108403682cd01be0f4a037c00b002a0864235833b08ce0ff416082cd055611ec85a83e1038a3d02036c3b10016086419d80ed08420b1c1698047049a078414c84e28027110c009807900f5004e0a08013057616d4221805f00ce11ac07380e901820ef4361816d11c200f414483cf041e03342308197004607a41d38c348027110c02f81410cde110c02f806700da0ec400f846b012e16bc01580bd0d86263c082801301d228dc470808c80db110c02f814108d60cec3378637025211ec2f583e280cf050402b809700b219ba02fc3fd1c92139408e40598762050422185bf005602f4060825880af078c1d88141088611ac19d8057067a170c2df8f17005602f46e986c3020a0f3a02bc5950c6e01b423d4055867618dc23d846b020e0ec401781410886007c00580f3030a02341b6805880a73914693837080a30a844234033802e214a015c0e501ce00cc015801900f500ae073802106a20bd41b1834f06da03940198105015601442e383990afe3ce40f181df005611ec16683d28057025c07a83e101de17d46e2816f0055014607280e7006602ac1f7809701ce19bc0104045845608ec07b403b80420ca42e082ad00570e9401540378652214a018c329095900ae15d8153075a31ca014c2ad05520bec18f83f105ca1652010c31706d230f4018836d0052037c62d8519019a00ac0108b0680570db4018802901be316c1bf8381160e03341d4840505760a442578c62805300a41b4834f069a0db403c841b01ca12a41c2816b0056320c5e98ae9169a0e0c09988b1109231e41f58037191a0c8c4ca402b88360e1456d802b187900de079825f0e0100ae066838308ba1272014c03106d20db45bd83c301be2b6c62d841b070a00a461e851900a6033424e86950056380c2da86d31722043c1688d87196a30540f68190805303342e68145116e00dc1c18029190500de572838115d900c61b18c4680570a4424e4029873622dc24e814c80430144243401d80764314052400589460aea001c3a5028e01cc192400188ca0004010800306e600040018029003a0014015834f06760ff41f7883f17220e3c1c882f6805700040018029003a001474b90791a4e2b1411a822b07fa0fbc7ef8a408053011c0d9401d8676000400180210ae60d3c16f830f0052007440682ab060611440ab883f091100a619d83410002000c0108573069e00a42c28d27036206cc155838f060620fc0ab40298006000416f85c704d200a483c82ab08aa37ac2284029972214cc7db83c2800b000c1a78001000a066c07483930426171c1558066802b0cec1ff4005802a0d34001800101d2039c1c980a11a4e00140b140158682000c00080211d3a349c0748393005e017c1fe40059d2e2e4413c4003808a0d3c00083670052007415682ab00060014344808309fe36fc00a83030b15005641f833b05be11ec04280e8800b00a400e82ab1b520994233400386ce00a400e82ab002a00040158b69000a01f4001826d03ba385c4984003800200841bf80030ab600c2001c003091e16dc065402b869a00a4159400596d20d3401487e7003a0ab41118367002a00041bf802b068a3c940028003153e2a54068816505b2034400e8283072a0f72015c66f154900a61a68367002a0004010837f0052156430a8b69005600dc66083ee806f015401b8073154501560aa809500e62a7c2db803080570d3401485590c2a0d9c00a800106fe033474e80e7198200dc0aa802b200e0c9c7bc40378006304c551868b187500ae00080c3091e2fa2014c34f000226bc0c7802907ca00ba014c34f135e063c01b834d01ba00a400a80010042041c23e80551b5201cc08c811f005501561a7881d009b28d459c403786ce005400081a303ba385c2608367000200540d181dd1c2e1a741a789af031e0d3c08380fd03822c72014c34d0ba9005601b80291e72011413a8037002a) (ReplayFast.packedGroup 6 0x4e00580291e0625aa008c00b005211cc4b5400b8576004c2e085c300160ab400285470a8a06dc15582010022014c014802d001a01d41d38411004500b6003860119560dc2008c00700160aac19d8005069a0db43f38609004209bc225400b80261704014833b05760014005834d06da18240108a47019e169403583e88017001c00985c3000a00a406484650022002c748840b031a0794013813b0056125c55f400b8052001406484650022002c00985c306e228ac0f28027148e00aa008c0070c02029c00883708017004c2e08005060a0cec2a3854519ce0824029804f0016113c013c0070b8602a408b400b800a0e9405c80b70015004e0038547000a004c13485bd005207f410183050a8a06dc01682ab055a285c3b782510446012c11c85db0fce0c5c003833b086200140f6836d1ef2042c1fb8a7318c630540138022805b001c00280290026080c19d8431060a0c5c1a6836d0fce1c54016810d066a0fdc5d9402d800e1f9c5bd802d04ee0f62013c4f7004d004e00982ba805b0a0c12b83a48053105400240179bb6342c6e88560802701646344005800e0cec002845b08b20f9c240832906420bfc054834b0f6e066418b82830036173c1128f03020e166406e800f148e067c3f8400f86da2ff410e828e800b001c00b83030052003c15083110d8e32840098eeb0fce046c00285ff086a00b470f84b4800b001475a402d84fa387c21a40178052003c15083110d8e328419d801308a6005c016848c802f004c017400f8026003c19d884710e201cc01b88a5002e0aac11f849911263fcc4cc80330c29005e0038037114a211c0078017088e1f9c18e860d057600041da88a0802f001c01b88a5108e0a8c00780730026005c49684c5055a2a9a00bc007006e229443882f9108e0a8c0078073002600a401d87e707963a4c2ee874d0d361aec07c821f067e005c450403b800e0cec019811b0d4226fc7f68048806f001c43882f9108e0a8c19d801308a622b422685df182e1f9c01b83030236309c156843d0b1617fc0028ece806f21c442382ab047e3d6c4494029800e0cec009800f089e124c00bc3b50575004e003843b069e005c4238871114a0a8c17c801300520cf445685df182e1f9c781821502d2224a014c007108e0a8c19d847307421f9c45685df0795004e0038017108e0a8c1a788a510e2004c45685df182e005200bc007002a1004007c007002e0d3c1a680290fce043408780370ffa003c57383df100900de003833b0f95005e00387f7000e0cec229801705e61fb4402829f05b61ff447e87e70067001c1a583d7168d005e00b80070fed00be19d83a2802f001c01580170676114c3f888050efa0aea016ce75057500ae00381d2802f0d34014810d002d00a6003834d0fce0d3c00f8007102621cc4164021800e1f9c1a78017021a1fdc00fc007079a1ff200cc21706760c0c0ac834f015a07bc044847b0e0620fc2679086802f001c19d815706060aac05c8231008a00ea00ac34d0fcd004e19e8bb2802300fc322400ba16e3e9c1044007800e007c2d782bd0015001e0098307000e108c19e8011002a052c3ce4015800e11940508585062500460038423067a004c23281bd0022005421d846b059e0a84468828b1189004e0038465037a004400a86150846007c00b85af126a17042df8161065200041198019002623da00ccbb1000e00440de82df0676039c07483730d860e2c00c846701020b346ec401988ca00bc16f846b015a00b200bc007003e002c00b84590579005e00381bd0022005430a823301720aac618401388460cf400f846b00b602e406d8c1711b5002e00381bd00220054005401180f21d6a005c615059e319a003c01305c6007c00382ff001616bc2598329208e126c2e7802e8017001c17f801305c611ac0058011002e03a4213801906520f1482385cf1b2a02441988b508033001c0058032802f005c01b80208023002c0038017003e0044010832911bd00460058007002e007c07480110966237a008c007084e0bfc1f7801305c611ac17a85cf209200bc2cc8595057600ac0488331074e2d2a005c00707de004c01e805501d2109c02b800b00220d3417a805f064200bc01482bb00560e9c033401180aa03a402b809d000e004400b83ef00260b8c00f846b003212cc2209091116e11344d2897d136224bc1d583ec80af001c02a801101d20fbc05e82ff07fa004c00f8015046e02ac3d6801b08ae0bd4177909080ab001c00f802106520af201ec00707de02f400b83fd002611ac01e802100f20bd41948015046e02b40aa861517622d4c09a8c88807b03a42138196802303a41f780bd09ca0bfc1fe846b007a38c479c823701563bfc017879719b1001e00982e3003e001c17a802101ce03a402a85a500ae005404e80110b2a0aec015849b00ce01ae1d3819680cf0fa454b4059874e311a008c013000e0bd401080e900ae005401e8055069a0b8c235802f00223ffc13580211ef2027a008c007005e015c009846d08d6007c17182f5004203a407380bd00aa053c2d28015007a027402c8f1f03ee0d3483a82391ba6079c1b9901d0bea137413f801080b30b140e4907b02123eba02bc013000e0bd401080e701d201542d2814f018202f41a6846d003e02cc08e80f100ae00bc21980590b5e185425c82cf124a))) (q (q (ReplayFast.packedGroup 6 0x17c6e2804500b201940f2802b001601bc02b801b115a177c0ec405f85d2011c0bc805e80cb0a0c00380f9008a016411d814903ca1a6c02b801b0d96272c18888468043085c81883ae801f003c003802b0016220c3f588ac801f001c1ea802317b1001e003800f000b0014450400f854200ac007802f05e60c4403886c6801f1134150802b06221b1c6508eb900960d345d34007800e06f4232804b0876003c0158eea801f2294441827b0942180c14d85e301f60abc767400780e606f4025807506060ccc01083d3010e003c1378451000e040400cc60300d5001e10b834505d6163432480b5007e001c3c5400f842e00841998465037a0bac31b82e300320d0c2b6800f00c901d602582cf0c2a2ec4015800b1f3e224a039c07500e601dc13d407380ea3d1c006807300ef0e1c2f58001108d01ce452888305ba178c07d807280eb00ac77580738772012a007c649073500160f980048007000c0078004803b076c0024007800e0072037c3f7000901b600380d480d704640024067800e024a030c0030525017e19d84e680bb000c108405b800611fa02cc0070815015e00185e880ab001c66f4053800e3792028c0030e25013e19d8a08809b001c7f6404b800e1f9a024c00701b9011600387788087001c514404180061d9a01fca47000900f60038e908077001c7b7403786761eda01ac0031b5d00ce1e080048063000c2ca402f80062322016c003111d00ae0ae8004805303640024027800622aa012c00311ad007e1dd8004802b000c003833b056900460018d12800b000c00389fd0676113c012801f069e001c1838015000a000c00383071006117c2ce80bb079a00443fa401f869a001c3ff834f004a08c4199810d003d009600180071006009401381bd0ffe11941a7882d0666043416b882a804f0cec227833b000e0d3c2318027054a20742cc8007020e0132013c003000e200c207833b08c6001c1a78e49103a16640138325020e28d4592836d027a04da013c007068d009600387f50676000c00382df1006113c221839f08761ffc04a8e5f1f3e1d3434085d91015008e001866e804318dc500401b8006385a00bc0031a51004e001885280230434199400f801e22e41e088d6801f003c45883c11191003e003800f0fd63c0c06e400f8d7222541e0889c8017001c3fe815d1149001600387fc8007000c22c80070026003c00183290016001418d8107146a00442cc841e800b0014001832909a5004e003800308b602a2008c0052072000a007c00500060ca4005800f09023b442cc400f80060014194800b05fa0ff422d83211da20c5c00d8a4704d609bc083800e801700c4001c003095a000c19d841d000e0014005800300260ab41558301042e005c19d8011004202a43048473021a09ac3f38029132a0cd2010c2350daa42842e64017800a004c15680030792012a009c01300a20a8c009c003186500467ac83c9150a0fe2001c007067a001419d84250c1210541cf810d000600440158013001a005c1558f030fce111c0164017800e000c19e8005084a105419d839f002200ac00980a90ff218241928017004604e40218b5f03e20d340104023802e009416382c5067a0014212841506760e7c00180110056004c0638609060a002c2df8f1701c63c8c1048f93004607bc0888f9507c60bd423d4017800e0094162833d06760e7c008802b064a000c0028425082a004c05487f9018e1824182800b099e132c01381390b7e365428582091f26092c01181ef002e00d41b94025800e0cf419d839f002200ac1928003000a109420a801301521fe43048025099e132c01381390b7e365420b40279a4e010c83e824a804b001c19e833b073e00440158325000600142128415002618240058005004a071c0fe8ef6804b0014182800b1f0209a42fa85c704123bb401182708027001c00280c7060a06fc00983251eb20ba40308f810bea42c2009c025000900460028415018e004c0088025855603ac1564011800e001400981bf00060cec1cf8415067a00444ed8fbb047a04fc5d04011800a004c0df8003082a031c19d8609084a0c142df8b8b19ce008c07f801105ea00940e182c705d2077c11e80771741009619d80b913f6288a011c34d023633dc0084013800e000c19d839f000a1824212800b0046004c3f3834d023600441558cf7176a048a009c003067a1034009402385760ed44244013800e02a419d839f000a109400582bb148e027c748802500520cdc1da81aa8007001c0028415018e0cec1cf8609084a0c1419e800b037a1f9c001801300461f4c019802f004a027c1cb83371a22009a017c007067a000c0de87e70676113c21d80050c1204341cf802b005d00ce003833d0006001418284250676182420a839f018e06f400980230fa61f9c227843b021a0a0c014802f801a00b600f805c8053001c155800506761824137826b0fce0e7c005809f1a86009e301822e80470cf40028305084a0cec3048415073e031c0de80030026008c2274013800e00141318f8d003a004c07f8d09002e0b1483a816e8047291c0104013800e002c0528fe70ae5000e003833b073e00142128585018a1f347fe82ad074a04fc00180628023001c005881f06e9002e0088005060a1704005801319ee339c05c82ab005225ac1b28361037a27fc0a18041004d) (ReplayFast.packedGroup 4 0xf5405140098b32000c000833100c6024452e813d1649001e724800480070014213803f00030004111800507fa0fbc24080430c02000c235859900ba018456080291649000e00280010902001c2358002800f00141f7805300aa00e4300800104460ff40de8385007611e43718008800300141fe810d07de1204003846b00aa18040de834302020e14024803b00a611e472486e3005a014400088e505ae239a004c46b000a12042cc846506d20db41f782550736016c0088068800f11ac00283ef03ae120402a8007006200242cc804100ce0f545754009800a0fbc0eb83fd0086015417f8037007a001c1848a37069a00142408031001a002422681ce801300bc45883b31175001e004800507de001c224806c800f00140168033003900162358005001a002c003801f11860014006800b003e003c150802b02e622ea007c005001a002c00f88a28017001c013802f004a00ac15090771ba9001600282df000e008c0a04005801600ac002400b800e0014150800f11961134005834d00462f42007c00f116200bc83b89d6801f3d243a286851eba004a005c04b000e01d4181833307a6002c2cc9075006a0ba402f800f049e09ac00b81e503ae3a5c009c01300662122007c04503c9002e199810d060600dc2238007001e0ba410b802104d6)) (q (ReplayFast.packedGroup 2 0x62001c46b000a1204003800b0012000a005c00d000a120400385991e060bec01b83fd000209ac0058001158a05fc72384cb1a120dca006c007000a120478182fb006e0ff408883ef05ca0c641358261001a011c16a86e3009a013a006c599000a0004005c47d07f5002614182a30011000e2cc80030002) (ReplayFast.packedGroup 0 0x541a68003000a185424080490002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25343 : (runProg 6 (evenMask 217) (s25343,get4 s25343 0) p25343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h40 h60 h63 h64 h76 h78 h79 h80 h84 h88 h100 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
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
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s25343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4763 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1192,(R (R Z6468 u24 24) u88 88),Z1192,Z1192⟩,⟨Z2183,Z7555,Z2183,Z2183⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u65 Z221 65),(R (R Z5115 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z6790 u80 80),Z1412,Z1412⟩,⟨(R u45 Z2331 45),Z7749,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3333⟩,⟨⟨Z505,(R Z5384 u84 84),Z505,Z505⟩,⟨(R u93 Z1590 93),(R (R Z7112 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2550 113),Z3735⟩,⟨⟨(R Z932 u84 84),Z5694,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u40 Z1936 40),Z7351,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2774,(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4838,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1304,Z6592,Z1304,Z1304⟩,⟨Z2222,Z7620,Z2222,Z2222⟩,(R u60 Z3056 60)⟩,⟨⟨Z289,(R (R Z5139 u14 14) u78 78),Z289,Z289⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z6826 u24 24) u88 88),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R u63 (R u45 Z2394 45) 63),Z3495⟩,⟨⟨(R u12 Z567 12),Z5439,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7195 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2589 49),Z3813⟩,⟨⟨Z988,Z5809,Z988,Z988⟩,⟨(R Z1976 u104 104),(R (R (R Z7423 u24 24) u80 80) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2797,(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5073 u14 14) u78 78) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1350,Z6704,Z1350,Z1350⟩,⟨(R u12 Z2246 12),(R (R Z7654 u24 24) u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u93 Z1484 93),Z6914,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2487 u80 80) u104 104),Z3589⟩,⟨⟨(R u12 Z584 12),Z5554,(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u100 Z1750 100),Z7244,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u60 Z2646 60),Z3877⟩,⟨⟨(R u93 Z1076 93),Z6008,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z2046 40),(R (R Z7443 u64 64) u80 80),(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2871,Z4496⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1389,(R Z6764 u80 80),Z1389,Z1389⟩,⟨(R u45 Z2302 45),(R (R Z7680 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5340 u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1509 29),Z6994,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2517 113),Z3645⟩,⟨⟨(R u12 Z796 12),(R Z5627 u103 103),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u100 Z1852 100),(R Z7300 u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2748,Z4030⟩,⟨⟨(R Z1142 u88 88),Z6212,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z7502 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z2959 60),(R Z4636 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4788 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1196 u88 88),(R (R Z6484 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2187,(R (R Z7571 u24 24) u88 88),Z2187,Z2187⟩,(R u63 Z3012 63)⟩,⟨⟨(R u65 Z233 65),(R (R Z5120 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1419 12),Z6803,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2356 109),Z7828,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3351⟩,⟨⟨(R Z509 u76 76),(R (R Z5391 u84 84) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1627 u24 24),Z7119,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2554 113),Z3759⟩,⟨⟨Z941,(R Z5727 u103 103),Z941,Z941⟩,⟨Z1956,(R Z7400 u80 80),Z1956,Z1956⟩,Z2778,(R (R Z4163 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4850,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1330,Z6648,Z1330,Z1330⟩,⟨Z2230,(R (R Z7637 u24 24) u88 88),Z2230,Z2230⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z297 u78 78),(R (R Z5143 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6834,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R u109 (R u79 Z2421 79) 109),Z3506⟩,⟨⟨(R u12 Z571 12),Z5475,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7215 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2603 113),Z3847⟩,⟨⟨Z997,(R Z5826 u103 103),Z997,Z997⟩,⟨(R u40 Z1984 40),(R (R (R Z7428 u24 24) u80 80) u88 88),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R (R Z2834 u103 103) u127 127),Z4326⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1356,Z6720,Z1356,Z1356⟩,⟨(R u60 Z2254 60),(R (R Z7667 u24 24) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3195⟩,⟨⟨(R u79 Z343 79),(R (R Z5174 u14 14) u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1489 93),(R (R Z6945 u64 64) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2505 49),Z3615⟩,⟨⟨(R u12 Z588 12),Z5566,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1765,Z7254,Z1765,Z1765⟩,(R (R Z2676 u84 84) u124 124),Z3881⟩,⟨⟨Z1091,Z6036,Z1091,Z1091⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z7457 u80 80),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,(R (R Z2890 u88 88) u104 104),Z4534⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5098 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1393,Z6775,Z1393,Z1393⟩,⟨(R u109 Z2314 109),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3306⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5347 u84 84),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1531 93),(R Z7026 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2522,Z3689⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5645,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1859 100),Z7309,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2756,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z1146,(R Z6328 u80 80),Z1146,Z1146⟩,⟨Z2151,(R (R Z7507 u24 24) u88 88),Z2151,Z2151⟩,Z2978,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4805 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,Z6516,Z1254,Z1254⟩,⟨Z2198,(R (R Z7575 u24 24) u88 88),Z2198,Z2198⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z250,(R (R Z5125 u14 14) u78 78),Z250,Z250⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6815,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2361 109),(R Z7847 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3359⟩,⟨⟨(R u79 Z550 79),(R Z5398 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z7173 u80 80),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R u113 Z2558 113),Z3764⟩,⟨⟨Z962,Z5739,Z962,Z962⟩,⟨Z1968,(R Z7408 u80 80),Z1968,Z1968⟩,Z2782,(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4855,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,Z6668,Z1341,Z1341⟩,⟨Z2237,(R (R Z7641 u24 24) u88 88),Z2237,Z2237⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z303,(R (R Z5158 u14 14) u78 78),Z303,Z303⟩,⟨(R u29 Z1469 29),(R Z6838 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R Z2458 u64 64),Z3536⟩,⟨⟨(R u12 Z576 12),Z5494,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7229 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2613 113),Z3860⟩,⟨⟨Z1004,Z5848,Z1004,Z1004⟩,⟨(R u40 Z2032 40),(R (R (R Z7432 u24 24) u80 80) u88 88),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R (R Z2838 u103 103) u127 127),Z4364⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,Z6748,Z1360,Z1360⟩,⟨Z2269,(R (R (R Z7672 u24 24) u64 64) u88 88),Z2269,Z2269⟩,Z3199⟩,⟨⟨Z358,(R (R Z5181 u14 14) u78 78),Z358,Z358⟩,⟨(R u93 Z1495 93),(R (R Z6975 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2509 113),Z3619⟩,⟨⟨(R u79 Z768 79),Z5577,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R Z1789 u36 36),Z7287,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2714 113),Z3885⟩,⟨⟨(R Z1117 u24 24),Z6080,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z7473 u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2921 113),Z4596⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z5104 u14 14) u78 78),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1400,(R Z6780 u80 80),Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z7694,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u65 Z446 65),(R Z5357 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1555 29),(R Z7073 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2526 49),Z3707⟩,⟨⟨Z883,Z5658,Z883,Z883⟩,⟨(R (R u100 Z1866 100) u104 104),Z7321,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z2763,(R (R Z4136 u14 14) u78 78)⟩,⟨⟨Z1167,Z6428,Z1167,Z1167⟩,⟨Z2160,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2160,Z2160⟩,Z2990,(R (R Z4754 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),Z6548,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,Z7586,Z2211,Z2211⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z277,(R (R Z5132 u14 14) u78 78),Z277,Z277⟩,⟨(R u60 Z1428 60),(R (R Z6822 u24 24) u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2383 45),Z3395⟩,⟨⟨(R u79 Z556 79),(R Z5410 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7185,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2578 49),Z3794⟩,⟨⟨(R Z983 u84 84),Z5797,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1972 u104 104),(R Z7412 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2786,(R (R Z4175 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4878 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1346,(R Z6688 u64 64),Z1346,Z1346⟩,⟨Z2241,(R (R Z7647 u24 24) u88 88),Z2241,Z2241⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z323,(R (R Z5163 u14 14) u78 78),Z323,Z323⟩,⟨(R u29 Z1474 29),(R Z6883 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2483 u80 80) u104 104),Z3566⟩,⟨⟨(R u12 Z580 12),(R Z5534 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1735 u36 36),(R (R Z7235 u24 24) u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u113 Z2617 113),Z3873⟩,⟨⟨Z1042,(R (R Z5984 u24 24) u88 88),Z1042,Z1042⟩,⟨(R u40 Z2039 40),(R Z7437 u80 80),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u40 Z2846 40),Z4407⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5089 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1383,Z6757,Z1383,Z1383⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7676 u24 24) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3209⟩,⟨⟨(R u40 Z368 40),(R Z5322 u84 84),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u29 Z1502 29),(R (R Z6980 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2513 113),Z3639⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z5603,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R Z1817 u103 103),(R Z7292 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2731,(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z1131,(R (R Z6124 u24 24) u88 88),Z1131,Z1131⟩,⟨(R u109 Z2115 109),(R (R Z7487 u64 64) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2939 113),(R Z4623 u103 103)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5109 u14 14) u78 78),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1408,(R Z6786 u80 80),Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R Z7722 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3319⟩,⟨⟨Z459,(R Z5368 u84 84),Z459,Z459⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7083 u24 24) u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2530 49),Z3718⟩,⟨⟨Z926,(R Z5682 u103 103),Z926,Z926⟩,⟨(R u109 Z1905 109),(R (R Z7341 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2770,(R (R Z4146 u14 14) u78 78)⟩,⟨⟨Z1186,Z6444,Z1186,Z1186⟩,⟨Z2174,Z7520,Z2174,Z2174⟩,(R Z2995 u124 124),(R (R Z4759 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4764 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1193,(R (R Z6472 u24 24) u88 88),Z1193,Z1193⟩,⟨Z2184,(R (R Z7567 u24 24) u88 88),Z2184,Z2184⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u65 Z226 65),(R (R Z5116 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,(R Z6791 u80 80),Z1413,Z1413⟩,⟨(R u45 Z2332 45),(R Z7758 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3335⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5385 u84 84),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z7113 u24 24) u88 88),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u113 Z2551 113),Z3737⟩,⟨⟨(R Z933 u84 84),Z5698,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u40 Z1937 40),(R Z7352 u64 64),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2775,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4840,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,Z6632,Z1307,Z1307⟩,⟨Z2223,(R (R Z7633 u24 24) u88 88),Z2223,Z2223⟩,(R u60 Z3060 60)⟩,⟨⟨Z292,(R (R (R Z5140 u14 14) u78 78) u103 103),Z292,Z292⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z6827 u24 24) u88 88),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,(R u63 (R u45 Z2396 45) 63),Z3498⟩,⟨⟨(R u12 Z568 12),Z5441,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7197 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2590 49),Z3816⟩,⟨⟨Z991,(R Z5817 u103 103),Z991,Z991⟩,⟨(R u40 Z1978 40),(R (R (R Z7424 u24 24) u80 80) u88 88),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u63 Z2807 63),(R Z4277 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1353,(R Z6712 u64 64),Z1353,Z1353⟩,⟨(R u60 Z2248 60),(R (R Z7655 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z332,(R (R (R Z5170 u14 14) u78 78) u103 103),Z332,Z332⟩,⟨(R u93 Z1485 93),(R (R Z6920 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2490 49),Z3591⟩,⟨⟨(R u12 Z585 12),Z5555,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u100 Z1751 100),Z7245,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2651 u36 36),Z3878⟩,⟨⟨(R u93 Z1077 93),Z6016,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2050 40),(R Z7446 u80 80),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2877,Z4507⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5095 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1390,(R (R Z6767 u24 24) u88 88),Z1390,Z1390⟩,⟨(R u45 Z2305 45),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5341 u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1527 93),Z6999,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2518 113),Z3649⟩,⟨⟨Z797,Z5632,Z797,Z797⟩,⟨(R u100 Z1853 100),(R Z7303 u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2749,(R (R (R Z4125 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z1143 u88 88),Z6216,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2133,(R (R Z7503 u24 24) u88 88),Z2133,Z2133⟩,(R u60 Z2962 60),(R Z4643 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4792 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1197 u88 88),(R (R Z6488 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2188,(R (R Z7572 u24 24) u88 88),Z2188,Z2188⟩,(R u63 Z3018 63)⟩,⟨⟨(R u65 Z239 65),(R (R Z5121 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u60 Z1420 60),(R (R Z6806 u24 24) u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2357 109),(R Z7832 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3352⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5392 u84 84) u103 103),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7124,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2555 113),Z3760⟩,⟨⟨Z957,(R Z5728 u103 103),Z957,Z957⟩,⟨Z1957,(R Z7402 u80 80),Z1957,Z1957⟩,Z2779,(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4851 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1335,Z6656,Z1335,Z1335⟩,⟨Z2231,(R (R Z7638 u24 24) u88 88),Z2231,Z2231⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z298 u78 78),(R (R Z5144 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6835,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,Z2435,Z3512⟩,⟨⟨(R u12 Z572 12),Z5476,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7223,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2604 113),Z3854⟩,⟨⟨Z998,(R Z5828 u103 103),Z998,Z998⟩,⟨(R u40 Z1985 40),(R (R (R Z7429 u24 24) u80 80) u88 88),(R u40 Z1985 40),(R u40 Z1985 40)⟩,(R Z2835 u127 127),Z4336⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1357,(R Z6733 u80 80),Z1357,Z1357⟩,⟨(R u12 Z2255 12),(R (R Z7668 u24 24) u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3196⟩,⟨⟨(R Z349 u103 103),(R (R Z5176 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1490 93),(R (R Z6947 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2506 113),Z3616⟩,⟨⟨(R u12 Z590 12),Z5567,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1783,Z7262,Z1783,Z1783⟩,(R u49 Z2682 49),Z3882⟩,⟨⟨Z1095,Z6052,Z1095,Z1095⟩,⟨(R u40 (R Z2055 u36 36) 40),(R (R Z7460 u64 64) u80 80),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,(R (R Z2891 u88 88) u104 104),Z4538⟩⟩,⟨⟨⟨Z141,(R (R Z5100 u14 14) u78 78),Z141,Z141⟩,⟨Z1394,Z6776,Z1394,Z1394⟩,⟨(R u109 Z2315 109),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3310⟩,⟨⟨(R u1 Z408 1),(R Z5350 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1533 93),Z7028,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2523 49),Z3690⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5648,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1860 100),Z7311,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2758,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R Z1147 u88 88),(R (R Z6348 u64 64) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,(R (R Z7508 u24 24) u88 88),Z2156,Z2156⟩,Z2979,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4815,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1255 29),Z6520,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,(R (R Z7576 u24 24) u88 88),Z2199,Z2199⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z263,(R (R Z5127 u14 14) u78 78),Z263,Z263⟩,⟨(R u12 Z1425 12),(R (R Z6818 u24 24) u88 88),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2363 109),(R Z7851 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3373⟩,⟨⟨(R u79 Z551 79),(R Z5401 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z7176 u24 24) u88 88),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,Z2575,Z3765⟩,⟨⟨Z979,(R Z5790 u103 103),Z979,Z979⟩,⟨Z1969,(R Z7409 u80 80),Z1969,Z1969⟩,Z2783,(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4868 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1342,(R Z6672 u64 64),Z1342,Z1342⟩,⟨Z2238,(R (R (R Z7642 u24 24) u64 64) u88 88),Z2238,Z2238⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z310,(R (R Z5159 u14 14) u78 78),Z310,Z310⟩,⟨(R u29 Z1470 29),Z6871,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2467,Z3540⟩,⟨⟨(R u12 Z577 12),Z5499,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7232 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2614 113),Z3861⟩,⟨⟨Z1005,Z5858,Z1005,Z1005⟩,⟨(R u40 Z2033 40),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R (R Z2839 u103 103) u127 127),Z4375⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1369,(R Z6749 u80 80),Z1369,Z1369⟩,⟨(R u100 Z2270 100),(R (R Z7673 u24 24) u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3206⟩,⟨⟨(R u40 Z360 40),(R (R Z5183 u14 14) u78 78),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u93 Z1497 93),(R (R Z6976 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2510 113),Z3632⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z5587,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u100 Z1799 100),Z7288,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u113 Z2719 113),Z3886⟩,⟨⟨(R Z1119 u24 24),Z6092,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z2089 45),(R (R Z7478 u64 64) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u113 Z2927 113),Z4600⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5106 u14 14) u78 78),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1403,(R (R (R Z6781 u24 24) u80 80) u88 88),Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z7701,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u65 Z447 65),(R Z5358 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7075 u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2527 49),Z3708⟩,⟨⟨Z894,Z5675,Z894,Z894⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7332 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,Z2764,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R Z1169 u24 24),Z6432,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2162,Z7513,Z2162,Z2162⟩,Z2991,(R (R Z4755 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4830 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1287 93),Z6560,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,(R Z7587 u64 64),Z2212,Z2212⟩,(R Z3051 u127 127)⟩,⟨⟨Z283,(R (R Z5133 u14 14) u78 78),Z283,Z283⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z6823 u24 24) u88 88),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R u45 Z2384 45),Z3434⟩,⟨⟨(R u79 Z557 79),Z5426,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1654 u88 88),Z7186,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2579 49),Z3795⟩,⟨⟨(R Z984 u84 84),Z5798,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1973 u104 104),(R Z7417 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2787,(R (R Z4176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4879 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1347,Z6692,Z1347,Z1347⟩,⟨Z2242,(R (R Z7650 u24 24) u88 88),Z2242,Z2242⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z325 u15 15),(R (R (R Z5165 u14 14) u78 78) u103 103),(R Z325 u15 15),(R Z325 u15 15)⟩,⟨(R u29 Z1475 29),(R Z6886 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R Z2484 u80 80),Z3572⟩,⟨⟨(R u12 Z581 12),Z5537,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R Z1736 u36 36),(R (R (R Z7237 u24 24) u64 64) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2626,Z3874⟩,⟨⟨(R u29 Z1044 29),Z5988,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2040 40),(R Z7439 u80 80),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u40 Z2852 40),Z4415⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5090 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1384,Z6759,Z1384,Z1384⟩,⟨(R u45 Z2297 45),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u40 Z371 40),(R Z5329 u84 84),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u29 Z1504 29),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2514 113),Z3641⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5606,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u100 Z1846 100),(R Z7293 u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2734,Z4006⟩,⟨⟨Z1139,Z6136,Z1139,Z1139⟩,⟨(R u109 Z2116 109),(R (R Z7489 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2942,(R Z4624 u103 103)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5110 u14 14) u78 78),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1409,(R Z6787 u80 80),Z1409,Z1409⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7728,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3320⟩,⟨⟨Z469,(R Z5371 u84 84),Z469,Z469⟩,⟨(R u93 Z1580 93),(R (R Z7095 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2531 49),Z3719⟩,⟨⟨Z927,(R Z5683 u103 103),Z927,Z927⟩,⟨(R u109 Z1906 109),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2771,(R (R Z4147 u14 14) u78 78)⟩,⟨⟨Z1187,(R (R Z6452 u24 24) u88 88),Z1187,Z1187⟩,⟨Z2176,Z7532,Z2176,Z2176⟩,(R Z2996 u124 124),(R (R (R Z4760 u14 14) u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4766 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1194,(R (R Z6476 u24 24) u88 88),Z1194,Z1194⟩,⟨Z2185,(R (R Z7568 u24 24) u88 88),Z2185,Z2185⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u65 Z227 65),(R (R Z5118 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u12 Z1416 12),(R (R Z6792 u64 64) u80 80),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2335 45),(R Z7762 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3339⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5386 u84 84),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z7116 u24 24) u88 88),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u113 Z2552 113),Z3756⟩,⟨⟨Z934,(R Z5717 u103 103),Z934,Z934⟩,⟨(R u40 Z1940 40),(R Z7398 u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2776,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4841 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1317,Z6636,Z1317,Z1317⟩,⟨Z2224,(R (R Z7634 u24 24) u88 88),Z2224,Z2224⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z294 u78 78),(R (R Z5141 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1440,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1440,Z1440⟩,(R u109 Z2409 109),Z3503⟩,⟨⟨(R u12 Z569 12),Z5449,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7199 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2591 49),Z3823⟩,⟨⟨Z992,(R Z5819 u103 103),Z992,Z992⟩,⟨(R u40 Z1982 40),(R (R (R Z7425 u24 24) u80 80) u88 88),(R u40 Z1982 40),(R u40 Z1982 40)⟩,Z2817,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1354,(R Z6716 u80 80),Z1354,Z1354⟩,⟨(R u12 Z2249 12),(R (R Z7658 u24 24) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u79 Z334 79),(R (R Z5172 u14 14) u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u93 Z1486 93),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2491 49),Z3613⟩,⟨⟨(R u12 Z586 12),(R Z5560 u103 103),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1756,Z7246,Z1756,Z1756⟩,(R u100 Z2660 100),Z3879⟩,⟨⟨(R u93 Z1082 93),Z6020,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 (R Z2051 u36 36) 40),(R (R Z7452 u64 64) u80 80),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,(R Z2887 u104 104),Z4520⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5096 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1391,Z6768,Z1391,Z1391⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7682 u24 24) u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3304⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5344 u84 84) u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1528 93),(R Z7000 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2519 113),Z3651⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5633,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1854 100),(R Z7305 u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2750,(R (R (R Z4126 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z1144 u88 88),Z6224,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2136,(R (R Z7505 u24 24) u88 88),Z2136,Z2136⟩,Z2965,(R Z4644 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4795 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,(R (R Z7573 u24 24) u88 88),Z2189,Z2189⟩,Z3041⟩,⟨⟨(R Z244 u77 77),(R (R Z5122 u14 14) u78 78),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u12 Z1421 12),Z6807,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2358 109),(R Z7841 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3353⟩,⟨⟨Z512,(R (R Z5393 u84 84) u103 103),Z512,Z512⟩,⟨(R Z1629 u64 64),(R Z7127 u64 64),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2556 113),Z3762⟩,⟨⟨Z959,Z5733,Z959,Z959⟩,⟨Z1960,(R Z7404 u80 80),Z1960,Z1960⟩,Z2780,(R (R Z4166 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4852,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1336,Z6660,Z1336,Z1336⟩,⟨Z2235,(R (R Z7639 u24 24) u88 88),Z2235,Z2235⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z299 u78 78),(R (R Z5146 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6836,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,(R u40 Z2450 40),Z3528⟩,⟨⟨(R u12 Z573 12),Z5489,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7227 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2605 113),Z3858⟩,⟨⟨Z999,Z5838,Z999,Z999⟩,⟨(R u40 Z1987 40),(R (R (R Z7430 u24 24) u80 80) u88 88),(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R Z2836 u103 103),(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1358,(R (R Z6736 u24 24) u88 88),Z1358,Z1358⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z7669 u24 24) u88 88),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3197⟩,⟨⟨Z353,(R (R Z5178 u14 14) u78 78),Z353,Z353⟩,⟨(R u93 Z1492 93),(R (R Z6971 u24 24) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2507 113),Z3617⟩,⟨⟨(R u12 Z591 12),Z5572,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R Z1786 u36 36),(R Z7282 u64 64),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2708 113),Z3883⟩,⟨⟨Z1114,(R (R Z6056 u24 24) u88 88),Z1114,Z1114⟩,⟨(R u40 (R Z2056 u36 36) 40),(R Z7469 u80 80),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,(R (R Z2892 u88 88) u104 104),Z4546⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5102 u14 14) u78 78),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1395,Z6777,Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R u65 Z434 65),(R Z5352 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1535 93),(R Z7030 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2524 49),Z3691⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1864 100),Z7314,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2760,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z1148,(R (R Z6356 u24 24) u88 88),Z1148,Z1148⟩,⟨Z2157,(R (R Z7509 u24 24) u88 88),Z2157,Z2157⟩,Z2982,(R (R (R Z4752 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4818 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1267 29),Z6524,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2209,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2209,Z2209⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z269 u14 14),(R (R Z5129 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u60 Z1426 60),(R (R Z6819 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2381 u78 78),(R Z7852 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3384⟩,⟨⟨Z554,(R Z5403 u84 84),Z554,Z554⟩,⟨Z1639,Z7177,Z1639,Z1639⟩,(R u49 Z2576 49),Z3767⟩,⟨⟨Z980,(R Z5792 u103 103),Z980,Z980⟩,⟨Z1970,(R (R Z7410 u64 64) u80 80),Z1970,Z1970⟩,Z2784,(R (R Z4171 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4872,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1344,Z6676,Z1344,Z1344⟩,⟨Z2239,(R (R Z7643 u24 24) u88 88),Z2239,Z2239⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z321 u15 15),(R (R Z5160 u14 14) u78 78),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u29 Z1471 29),(R Z6877 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2473,Z3563⟩,⟨⟨(R u12 Z578 12),Z5501,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R Z1733 u36 36),(R (R Z7233 u24 24) u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u113 Z2615 113),Z3866⟩,⟨⟨Z1009,Z5864,Z1009,Z1009⟩,⟨(R u40 Z2034 40),(R Z7434 u80 80),(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z2840,Z4400⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1380,(R (R Z6752 u24 24) u88 88),Z1380,Z1380⟩,⟨(R u100 Z2273 100),(R (R Z7674 u24 24) u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3207⟩,⟨⟨(R u40 Z362 40),(R (R Z5185 u14 14) u78 78),(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z6977 u24 24) u88 88),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u113 Z2511 113),Z3633⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5593,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u100 Z1800 100),Z7290,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u113 Z2720 113),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨Z1127,Z6096,Z1127,Z1127⟩,⟨(R u45 Z2090 45),(R (R Z7482 u64 64) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u113 Z2933 113),Z4608⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5107 u14 14) u78 78) u103 103),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1406,(R Z6782 u80 80),Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R Z7704 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u65 Z452 65),(R Z5366 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1564 29),(R Z7078 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2528 49),Z3710⟩,⟨⟨Z907,(R Z5680 u103 103),Z907,Z907⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z7334 u24 24) u88 88),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,Z2768,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R Z1170 u24 24),Z6436,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2164,Z7516,Z2164,Z2164⟩,(R Z2993 u124 124),(R (R Z4756 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4831,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1292 93),Z6564,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2214,Z7599,Z2214,Z2214⟩,(R u60 Z3054 60)⟩,⟨⟨Z285,(R (R Z5134 u14 14) u78 78),Z285,Z285⟩,⟨(R u12 Z1430 12),(R (R Z6824 u24 24) u88 88),(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u63 (R u45 Z2385 45) 63),Z3488⟩,⟨⟨(R Z562 u76 76),Z5434,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1655 u80 80),(R (R (R Z7190 u24 24) u80 80) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2587 49),Z3799⟩,⟨⟨(R Z985 u84 84),Z5802,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1974 u104 104),(R Z7419 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 Z2795 63),(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4881 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1348,Z6693,Z1348,Z1348⟩,⟨Z2243,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2243,Z2243⟩,Z3158⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u29 Z1477 29),(R (R Z6889 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2485 u80 80) u104 104),Z3574⟩,⟨⟨(R u12 Z582 12),Z5538,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨Z1737,Z7241,Z1737,Z1737⟩,Z2628,Z3875⟩,⟨⟨(R u29 Z1050 29),Z5996,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u40 Z2044 40),(R Z7440 u80 80),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2867,Z4428⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5091 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1385,Z6761,Z1385,Z1385⟩,⟨(R u45 Z2298 45),(R (R Z7678 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z374 u24 24),(R Z5335 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u29 Z1505 29),Z6982,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2515 113),Z3642⟩,⟨⟨(R u12 Z794 12),Z5621,(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R u100 Z1847 100),(R (R (R Z7295 u24 24) u80 80) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2736,Z4016⟩,⟨⟨Z1140,Z6156,Z1140,Z1140⟩,⟨(R u109 Z2121 109),Z7498,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2946,(R Z4628 u103 103)⟩⟩,⟨⟨⟨Z194,(R (R Z5111 u14 14) u78 78),Z194,Z194⟩,⟨Z1410,(R Z6788 u80 80),Z1410,Z1410⟩,⟨Z2329,Z7730,Z2329,Z2329⟩,Z3327⟩,⟨⟨(R u12 Z475 12),(R (R Z5382 u84 84) u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1581 93),(R (R Z7107 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2532 49),Z3722⟩,⟨⟨(R Z930 u84 84),Z5689,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1920 u103 103),Z7346,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2772,(R (R Z4148 u14 14) u78 78)⟩,⟨⟨Z1190,(R (R Z6456 u24 24) u88 88),Z1190,Z1190⟩,⟨Z2177,Z7533,Z2177,Z2177⟩,(R Z2998 u124 124),(R (R Z4761 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4787 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1195 u88 88),(R (R Z6480 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2186,(R (R Z7569 u24 24) u88 88),Z2186,Z2186⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u60 Z1417 60),(R (R Z6794 u24 24) u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2337 45),(R Z7790 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3341⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5388 u84 84),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1606,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1606,Z1606⟩,(R u113 Z2553 113),Z3758⟩,⟨⟨Z936,(R Z5725 u103 103),Z936,Z936⟩,⟨Z1943,(R (R (R Z7399 u24 24) u80 80) u88 88),Z1943,Z1943⟩,Z2777,(R (R Z4162 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4844,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1329,Z6644,Z1329,Z1329⟩,⟨Z2225,(R (R Z7636 u24 24) u88 88),Z2225,Z2225⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z295 u78 78),(R (R Z5142 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6832,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 (R u79 Z2412 79) 109),Z3505⟩,⟨⟨(R u12 Z570 12),(R Z5456 u103 103),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7203 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2602 113),Z3830⟩,⟨⟨Z993,(R Z5824 u103 103),Z993,Z993⟩,⟨(R u40 Z1983 40),(R (R (R Z7427 u24 24) u80 80) u88 88),(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z2820,(R Z4296 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5077 u14 14) u78 78) u84 84),Z88,Z88⟩,⟨Z1355,(R (R Z6719 u24 24) u88 88),Z1355,Z1355⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u79 Z340 79),(R (R Z5173 u14 14) u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1488 93),(R Z6939 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2495 49),Z3614⟩,⟨⟨(R u12 Z587 12),(R Z5561 u103 103),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1763,(R Z7247 u64 64),Z1763,Z1763⟩,(R u100 Z2666 100),Z3880⟩,⟨⟨(R u93 Z1083 93),Z6024,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z7454 u80 80),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,(R (R Z2889 u88 88) u104 104),(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5097 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1392,Z6772,Z1392,Z1392⟩,⟨(R u109 Z2313 109),(R (R Z7683 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3305⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5345 u84 84),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1530 93),Z7017,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2521 113),Z3684⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5636,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1858 100),(R (R Z7308 u24 24) u88 88),(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2754,(R (R (R Z4128 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z6304 u24 24) u80 80) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2150,(R (R Z7506 u24 24) u88 88),Z2150,Z2150⟩,Z2971,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4797 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),Z6496,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2197,(R (R Z7574 u24 24) u88 88),Z2197,Z2197⟩,Z3045⟩,⟨⟨Z247,(R (R Z5123 u14 14) u78 78),Z247,Z247⟩,⟨(R u60 Z1422 60),Z6814,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2360 109),(R Z7845 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3357⟩,⟨⟨(R u12 Z522 12),(R (R Z5395 u84 84) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z7172 u64 64),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u113 Z2557 113),Z3763⟩,⟨⟨Z960,Z5736,Z960,Z960⟩,⟨Z1967,(R Z7405 u80 80),Z1967,Z1967⟩,Z2781,(R (R Z4167 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1337,Z6664,Z1337,Z1337⟩,⟨Z2236,(R (R Z7640 u24 24) u88 88),Z2236,Z2236⟩,(R u60 Z3072 60)⟩,⟨⟨Z300,(R (R (R Z5157 u14 14) u78 78) u103 103),Z300,Z300⟩,⟨(R u29 Z1468 29),Z6837,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u40 Z2453 40),Z3531⟩,⟨⟨(R u12 Z574 12),Z5490,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7228 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2612 113),Z3859⟩,⟨⟨Z1003,Z5845,Z1003,Z1003⟩,⟨Z2003,(R (R (R Z7431 u24 24) u80 80) u88 88),Z2003,Z2003⟩,(R (R Z2837 u103 103) u127 127),Z4356⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1359,Z6746,Z1359,Z1359⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z7671 u24 24) u88 88),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3198⟩,⟨⟨(R u40 Z357 40),(R (R Z5179 u14 14) u78 78),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1493 93),(R (R Z6973 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2508 113),Z3618⟩,⟨⟨(R u79 Z767 79),Z5573,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R Z1788 u36 36),(R Z7286 u64 64),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2713 113),Z3884⟩,⟨⟨(R Z1116 u24 24),Z6060,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2083,(R Z7470 u80 80),Z2083,Z2083⟩,(R u49 Z2895 49),(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z5103 u14 14) u78 78),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1396,(R Z6779 u80 80),Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z7692,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u65 Z441 65),(R Z5354 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1554 29),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2525 49),Z3694⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5657,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z7320 u24 24) u88 88),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,Z2762,(R (R Z4135 u14 14) u78 78)⟩,⟨⟨Z1161,(R (R Z6404 u24 24) u88 88),Z1161,Z1161⟩,⟨Z2159,(R (R Z7510 u24 24) u88 88),Z2159,Z2159⟩,Z2989,(R (R Z4753 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4822,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),Z6536,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,Z7581,Z2210,Z2210⟩,(R Z3049 u124 124)⟩,⟨⟨Z276,(R (R (R Z5130 u14 14) u78 78) u103 103),Z276,Z276⟩,⟨(R u12 Z1427 12),(R (R Z6820 u24 24) u88 88),(R u12 Z1427 12),(R u12 Z1427 12)⟩,Z2382,Z3385⟩,⟨⟨(R u79 Z555 79),(R Z5408 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1645,Z7181,Z1645,Z1645⟩,(R u49 Z2577 49),Z3793⟩,⟨⟨Z981,(R Z5794 u103 103),Z981,Z981⟩,⟨(R Z1971 u104 104),(R (R (R Z7411 u24 24) u80 80) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2785,(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1345,Z6680,Z1345,Z1345⟩,⟨Z2240,(R (R Z7646 u24 24) u88 88),Z2240,Z2240⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z322 u15 15),(R (R Z5161 u14 14) u78 78),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨(R u29 Z1473 29),(R Z6880 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2482 u104 104),Z3564⟩,⟨⟨(R u12 Z579 12),Z5527,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1734 u36 36),(R (R Z7234 u24 24) u88 88),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u113 Z2616 113),Z3868⟩,⟨⟨(R Z1014 u24 24),Z5942,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u40 Z2038 40),(R Z7435 u80 80),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u40 Z2843 40),Z4404⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5088 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1382,Z6753,Z1382,Z1382⟩,⟨(R u100 Z2279 100),(R (R Z7675 u24 24) u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3208⟩,⟨⟨(R u40 Z366 40),(R (R Z5188 u14 14) u78 78),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u29 Z1501 29),(R (R Z6978 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2512 113),Z3635⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z5601,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u100 Z1801 100),(R Z7291 u64 64),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u113 Z2726 113),(R (R Z3979 u14 14) u78 78)⟩,⟨⟨Z1128,(R Z6100 u64 64),Z1128,Z1128⟩,⟨(R u109 Z2110 109),(R (R Z7485 u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2934 113),Z4616⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5108 u14 14) u78 78),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1407,(R Z6784 u80 80),Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z7716,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩,⟨⟨(R Z455 u77 77),(R Z5367 u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z7080 u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2529 49),Z3716⟩,⟨⟨Z908,(R Z5681 u103 103),Z908,Z908⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z7336 u24 24) u88 88),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,Z2769,(R (R Z4143 u14 14) u78 78)⟩,⟨⟨(R Z1172 u24 24),Z6440,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2165,Z7519,Z2165,Z2165⟩,(R Z2994 u124 124),(R (R Z4757 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4836,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1293 93),Z6588,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2219,Z7614,Z2219,Z2219⟩,(R u60 Z3055 60)⟩,⟨⟨Z286,(R (R Z5136 u14 14) u78 78),Z286,Z286⟩,⟨(R u60 Z1431 60),(R (R Z6825 u24 24) u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 Z2393 45),Z3491⟩,⟨⟨(R u12 Z566 12),Z5438,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7191 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2588 49),Z3800⟩,⟨⟨(R Z986 u84 84),Z5807,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1975,(R (R Z7422 u64 64) u80 80),Z1975,Z1975⟩,(R u63 Z2796 63),(R (R Z4183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4887,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1349,Z6696,Z1349,Z1349⟩,⟨(R u60 Z2245 60),(R (R Z7653 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3176⟩,⟨⟨Z329,(R (R (R Z5167 u14 14) u78 78) u103 103),Z329,Z329⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6905 u24 24) u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R (R Z2486 u80 80) u104 104),Z3575⟩,⟨⟨(R u12 Z583 12),Z5552,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u100 Z1749 100),Z7243,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u60 Z2639 60),Z3876⟩,⟨⟨(R u93 Z1070 93),Z6004,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2045 40),(R Z7441 u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2868,(R Z4484 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5093 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1388,Z6762,Z1388,Z1388⟩,⟨(R u45 Z2301 45),(R (R Z7679 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z380,(R Z5336 u84 84),Z380,Z380⟩,⟨(R u29 Z1507 29),Z6987,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2516 113),Z3644⟩,⟨⟨(R u12 Z795 12),Z5623,(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R u100 Z1848 100),(R Z7296 u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2738,(R Z4020 u103 103)⟩,⟨⟨Z1141,(R (R Z6188 u24 24) u88 88),Z1141,Z1141⟩,⟨(R u109 Z2122 109),(R (R Z7501 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z2958 60),(R Z4633 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5113 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1411,(R Z6789 u80 80),Z1411,Z1411⟩,⟨(R u45 Z2330 45),(R Z7732 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3331⟩,⟨⟨Z495,(R Z5383 u84 84),Z495,Z495⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z7111 u24 24) u88 88),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u113 Z2549 113),Z3733⟩,⟨⟨(R Z931 u84 84),Z5693,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1924,Z7349,Z1924,Z1924⟩,Z2773,(R (R Z4155 u14 14) u78 78)⟩,⟨⟨Z1191,(R (R Z6460 u24 24) u88 88),Z1191,Z1191⟩,⟨Z2182,Z7554,Z2182,Z2182⟩,Z2999,(R (R Z4762 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25343 ok25343)
