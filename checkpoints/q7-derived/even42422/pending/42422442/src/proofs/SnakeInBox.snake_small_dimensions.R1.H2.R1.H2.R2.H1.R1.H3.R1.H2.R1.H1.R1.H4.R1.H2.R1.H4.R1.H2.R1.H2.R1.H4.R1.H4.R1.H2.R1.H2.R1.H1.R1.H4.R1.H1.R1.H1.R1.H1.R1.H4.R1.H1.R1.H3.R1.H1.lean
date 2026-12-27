import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s39165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 108861718052886) (lf 57349)) (node (lf 31339370061863) (lf 13690830915) (lf 31339370061863) (lf 31339370061863)) (node (lf 5839069255) (lf 8265042159511796252716) (lf 5839069255) (lf 5839069255)) (node (lf 1876069) (lf 1130500274633703462) (lf 1876069) (lf 1876069))) (node (node (lf 4899282953) (lf 3539315) (lf 114362497499206) (lf 4899282953)) (node (lf 11476983951) (lf 7527082313574408159256) (lf 11476983951) (lf 11476983951)) (node (lf 114912724082885) (lf 9371900858127027437632) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 1071971070926241872) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 900827138327379996) (lf 8560172052492199690288) (lf 12013723795)) (node (lf 135801968418967) (lf 7527136358968959959068) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 1153059502443986952) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 792708304966385672) (lf 16577650871) (lf 16577650871))) (node (node (lf 253979) (lf 11543085091) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 116558836432926) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 138004279394324) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 7305793435686459179020) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3375437) (lf 9076734915458884042774) (lf 1204363)) (node (lf 89464347826477860678565896) (lf 14362001475) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436416071) (lf 7084369478396991160372) (lf 5436416071) (lf 5436416071)) (node (lf 15906676933) (lf 882802294390292528) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 135255768875116) (lf 7453250302387237781643)) (node (lf 1369129474381414440) (lf 105563317338136) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7449747527) (lf 8265105227498765598796) (lf 7449747527) (lf 7449747527)) (node (lf 8523735143) (lf 6493884492663606050824) (lf 8523735143) (lf 8523735143))) (node (node (lf 30238650343447) (lf 810734798842003486) (lf 1062958370958917688) (lf 30238650343447)) (node (lf 35737953542169) (lf 7896161312436369653788) (lf 35737953542169) (lf 35737953542169)) (node (lf 122609976533143) (lf 1130512367516958732) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056435) (lf 1152996279987929096) (lf 2056435) (lf 2056435))) (node (node (lf 990895282651873420) (lf 963869282075697204) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 900818886352863272) (lf 1581121) (lf 1581121)) (node (lf 8523620447) (lf 11007123492) (lf 8523620447) (lf 8523620447)) (node (lf 3424537) (lf 107761669537806) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 107763280150566) (lf 9463472261)) (node (lf 59926672416805) (lf 6346382606463792283672) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 9371900851529957670964) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 108862053597240) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 774708756306296856) (lf 1062939679261130788) (lf 112711552966797)) (node (lf 31339638579221) (lf 6346391615862070296604) (lf 31339638579221) (lf 31339638579221)) (node (lf 794705) (lf 698136016694919176) (lf 794705) (lf 794705)) (node (lf 7852679221) (lf 6493929528659879837704) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985488019) (lf 1144021518340046878) (lf 9445840965605423759440) (lf 100615985488019)) (node (lf 1548443) (lf 1144001175226744862) (lf 1548443) (lf 1548443)) (node (lf 6510157849) (lf 792718756098211854) (lf 6510157849) (lf 6510157849)) (node (lf 140204310388959) (lf 9395404812) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 417827) (lf 12214362166) (lf 417827) (lf 417827)) (node (lf 140750441906352) (lf 963880277192015912) (lf 140750441906352) (lf 140750441906352)) (node (lf 8657838161) (lf 15570108443) (lf 8657838161) (lf 8657838161)) (node (lf 3309861) (lf 8560172033800502018062) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 13153894456) (lf 4765048839)) (node (lf 130304812916909) (lf 918817891967893528) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772262603) (lf 112162400469046) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 1130531062973005892) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739465) (lf 10939990040) (lf 891803990382542886) (lf 1006739465)) (node (lf 1098981675319574692) (lf 7084324429206577840156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839151123) (lf 137997836550152) (lf 5839151123) (lf 5839151123)) (node (lf 69826975162455) (lf 6125057697579801018376) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 31337759301641) (lf 1335336) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 7896026205547059920926) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 137998775795732) (lf 1810587) (lf 1810587)) (node (lf 141304291655872) (lf 129751768203276) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1026919682631049378) (lf 12885450816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1130494776941264932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 16509747220) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 6125057705276382412822) (lf 548871)) (node (lf 57728185999399) (lf 963886874261880899) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 7896125292435443646508) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 891803996086911014) (lf 7047258149) (lf 7047258149))) (node (node (lf 83572078723204) (lf 3309941) (lf 135253218738246) (lf 83572078723204)) (node (lf 16040386703) (lf 9371756720948718764056) (lf 16040386703) (lf 16040386703)) (node (lf 130306155323589) (lf 123158187999296) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 1130534363923857512) (lf 7315497005) (lf 7315497005))) (node (node (lf 15944596496403) (lf 954848888547205148) (lf 8560226095687728234544) (lf 15944596496403)) (node (lf 1107989974220161190) (lf 105563585773596) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134154714497220) (lf 1130485979237498892) (lf 134154714497220) (lf 134154714497220)) (node (lf 140204310192311) (lf 8560081958509419560968) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302683) (lf 1144008871808360492) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 9371909846634584522782) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 138005084798996) (lf 6241755165) (lf 6241755165)) (node (lf 3391755) (lf 8707800028486463782924) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1597587) (lf 3539277) (lf 11006312484) (lf 1597587)) (node (lf 10994736873683535806474) (lf 1144031966183538774) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729259986953) (lf 8264961099116549947444) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 936845489918836784) (lf 15369543845) (lf 15369543845))) (node (node (lf 1946263557) (lf 3539325) (lf 135256305746036) (lf 1946263557)) (node (lf 3691421747) (lf 8265060162915189489688) (lf 3691421747) (lf 3691421747)) (node (lf 7449862215) (lf 8265105231896812109908) (lf 7449862215) (lf 7449862215)) (node (lf 139654017663206) (lf 78074452492296) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 30238650327047) (lf 918821190502998046) (lf 1062963868517138488) (lf 30238650327047)) (node (lf 11511056563710483300376) (lf 8265105201110486532124) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1108007568553951382) (lf 1062934733606715404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711438234930479196) (lf 9002893888271801679880) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 10551960965571011592206) (lf 12080930868) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 96718788228421268288241712) (lf 12080021544) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6376054815) (lf 11812429872) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 130851414065166) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 135251071254566) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 8264843990133075312664) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035269) (lf 123157382692916) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 127553751547960) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707914) (lf 819738699561877528) (lf 9445615761434799013924) (lf 918828892453707914)) (node (lf 64325255864357) (lf 8264852999531353325596) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 698140414741495816) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 9445408580458776805384) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532423) (lf 100066497314856) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 7895981169550786134046) (lf 1564827) (lf 1564827)) (node (lf 1549291054145536024) (lf 882790748645785614) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 9445881521099733975230) (lf 1044912086343385100) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1466531) (lf 900825483422752832) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 963882476215304232) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 16846258284) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 8560226076996030562318) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 15838576696) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 10200875032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 8265105215404137693238) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 1130537660042870852) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435940873) (lf 1143997876692082712) (lf 9002893904764476096550) (lf 5435940873)) (node (lf 34638441930791) (lf 7895981168451274506268) (lf 34638441930791) (lf 34638441930791)) (node (lf 16309215443) (lf 1130512367248523272) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390070) (lf 8560027915313891016712) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1677893641) (lf 139651063988264) (lf 1677893641) (lf 1677893641)) (node (lf 499765) (lf 7527136360068471586846) (lf 499765) (lf 499765)) (node (lf 1826971) (lf 137999715434516) (lf 1826971) (lf 1826971)) (node (lf 3227907) (lf 8560027917512914272268) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 954873077803057219) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7084369473998944649260) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 137999715598372) (lf 1876163) (lf 1876163)) (node (lf 3522871) (lf 891803990382395412) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 8560036930209727168534) (lf 1138821)) (node (lf 57727649128485) (lf 14227767363) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035937878814244998) (lf 8265096202707324796972) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 1130531060959739942) (lf 7852564549) (lf 7852564549))) (node (node (lf 109961364447366) (lf 3277175) (lf 134154378182736) (lf 109961364447366)) (node (lf 1071961176731369614) (lf 7896026202248525037592) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 121509793800333) (lf 112163608428616) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307833233612) (lf 1130537662727225452) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 46732801155093) (lf 10940022812) (lf 891820483057057848) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 7896107269240841109532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054855) (lf 1130494775330652172) (lf 6376054855) (lf 6376054855)) (node (lf 17249001705) (lf 9445525674049088651272) (lf 17249001705) (lf 17249001705))) (node (node (lf 10478020865789331144716) (lf 878307492533633076) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575583) (lf 810742494416699432) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 1130493676490096662) (lf 15101304989) (lf 15101304989)) (node (lf 3490065) (lf 675618013189423118) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 127554355527716) (lf 2483101701)) (node (lf 1400971) (lf 15033983072) (lf 1400971) (lf 1400971)) (node (lf 4899512329) (lf 9371810779537410097204) (lf 4899512329) (lf 4899512329)) (node (lf 7986815079) (lf 1130533260654116912) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167751181) (lf 3441023) (lf 747687701855387684) (lf 5167751181)) (node (lf 12148170899) (lf 116558433779736) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407054862) (lf 139652204838996) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662547) (lf 675614712372822024) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 1008895937332641822) (lf 1153055653616320568) (lf 100615582834835)) (node (lf 516147) (lf 9371954881531346681884) (lf 516147) (lf 516147)) (node (lf 5839167561) (lf 1130538755796418572) (lf 5839167561) (lf 5839167561)) (node (lf 1711431637323710524) (lf 9002902895471056437256) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 855771350710796430) (lf 1144013269854871604) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664571351088) (lf 963870381587218472) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15101321431) (lf 13153894427) (lf 15101321431) (lf 15101321431)) (node (lf 3408159) (lf 747675607227482126) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 108863462883376) (lf 1543577607)) (node (lf 97318390292645) (lf 7526983234382605828120) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747652) (lf 7822284278442500816950) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781959) (lf 138004682096696) (lf 16577781959) (lf 16577781959))) (node (node (lf 2080497675) (lf 900803493190197272) (lf 9445831934216913190948) (lf 2080497675)) (node (lf 93091568025198314593337380) (lf 819740897712603164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027423944) (lf 16845438984) (lf 14027423944) (lf 14027423944)) (node (lf 16443547861) (lf 9127264264) (lf 16443547861) (lf 16443547861))) (node (node (lf 7896026205551489900690) (lf 112163272884264) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056371) (lf 7084360459103108497438) (lf 2056371) (lf 2056371)) (node (lf 761883) (lf 936833944174329870) (lf 761883) (lf 761883)) (node (lf 8658083937) (lf 90169349013516) (lf 8658083937) (lf 8658083937))) (node (node (lf 55528894341157) (lf 954868679756505152) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 14227767336) (lf 1728707) (lf 1728707)) (node (lf 140752589668560) (lf 16375832692) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244331) (lf 11811553300) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 108864805060676) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 7527046284777389129752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 139650191573046) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 1130531063107223622) (lf 7315742763) (lf 7315742763))) (node (node (lf 5436219405) (lf 107212853018652) (lf 8707908129171172032550) (lf 5436219405)) (node (lf 65424633258007) (lf 7822230220953321111580) (lf 65424633258007) (lf 65424633258007)) (node (lf 5704933445) (lf 1130531058946473992) (lf 5704933445) (lf 5704933445)) (node (lf 17114783987) (lf 6494001586253917896712) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268885128) (lf 900814488306475052) (lf 10268885128) (lf 10268885128)) (node (lf 12953559221) (lf 105563719991326) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 10402332692) (lf 2056395) (lf 2056395)) (node (lf 3318163) (lf 7674593209172499939340) (lf 3318163) (lf 3318163))) (node (node (lf 10847144912192639614982) (lf 1144024264971190339) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 100067101294636) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 1130512369127571492) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 108856349229076) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1044917583901818902) (lf 1138823)) (node (lf 31339370061833) (lf 1144030866671910996) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453701) (lf 117659287601196) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 1130537658029604902) (lf 16443580645) (lf 16443580645))) (node (node (lf 80396297311661228071944203) (lf 3187075) (lf 134155988795496) (lf 80396297311661228071944203)) (node (lf 35737416605737) (lf 7379562404179991855128) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707800064226900869260) (lf 123158724870216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 1130538762775740532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840614172431630340) (lf 1144021518205829148) (lf 1098986069003108408) (lf 83418980840614172431630340)) (node (lf 35737953558569) (lf 7822338307344378200092) (lf 35737953558569) (lf 35737953558569)) (node (lf 47834326425623) (lf 137998104985612) (lf 47834326425623) (lf 47834326425623)) (node (lf 16510779624) (lf 1044909887320424456) (lf 16510779624) (lf 16510779624))) (node (node (lf 85837127663780156267462668) (lf 954862082686615587) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325175) (lf 963864884028997672) (lf 17114325175) (lf 17114325175)) (node (lf 1008927826794610844) (lf 1130511268676403222) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277077) (lf 90169483231246) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 135250937036836) (lf 4630618117)) (node (lf 24741897609229) (lf 17046986878) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 7822338320538517733428) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 1130538758212337712) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 734172511369134104) (lf 792723698129174564) (lf 112711552835723)) (node (lf 16308920467) (lf 123155503644696) (lf 16308920467) (lf 16308920467)) (node (lf 6510223437) (lf 139653010145376) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 891787497707831304) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171548823) (lf 10603749406) (lf 8560226107782356140102) (lf 118208171548823)) (node (lf 11584834534455200006170) (lf 819741997224230942) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5839069209) (lf 1130485979371716622) (lf 5839069209) (lf 5839069209)) (node (lf 14093889002892771967038) (lf 78074720927756) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 8191210140077751713934) (lf 963870386754863158) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151792) (lf 1008911876090232872) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14967038111) (lf 13288824902) (lf 14967038111) (lf 14967038111)) (node (lf 3522847) (lf 936826793187803150) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 130853695766576) (lf 2617368583)) (node (lf 103915728511141) (lf 810731499300388888) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249747592) (lf 7896107283534492270646) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 1130512371275055172) (lf 1908841) (lf 1908841))) (node (node (lf 253967) (lf 963853888912908312) (lf 7674638259462424887334) (lf 253967)) (node (lf 103366241173668) (lf 963856087935942684) (lf 103366241173668) (lf 103366241173668)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 127552476479496) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1253401) (lf 117660831105064) (lf 1253401) (lf 1253401)) (node (lf 9224227824150015983770) (lf 7084369466302363254814) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 1071941932995690510) (lf 1827037) (lf 1827037)) (node (lf 17249067233) (lf 107761535320076) (lf 17249067233) (lf 17249067233))) (node (node (lf 99517413499013) (lf 1008911880586788928) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128261) (lf 1144031961552699432) (lf 46734412128261) (lf 46734412128261)) (node (lf 827459) (lf 16846340214) (lf 827459) (lf 827459)) (node (lf 3457325) (lf 13959299092) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3342701) (lf 130855037943876) (lf 1122313)) (node (lf 11879637135) (lf 9371720692151699734552) (lf 11879637135) (lf 11879637135)) (node (lf 100344827885064449117683724) (lf 8265060184905422045248) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 1130537660177088582) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023082331226124) (lf 819744752848519196) (lf 1044931877552980016) (lf 1225023082331226124)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433429) (lf 1098963530357309448) (lf 7852433429) (lf 7852433429)) (node (lf 17114783959) (lf 7674593206973476683784) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268885128) (lf 954857689941966892) (lf 10268885128) (lf 10268885128)) (node (lf 12685058205) (lf 7822338308443889827870) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 108862053597204) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 882782497342423052) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663461) (lf 963882476215304259) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 8265006130714777223212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1130534359360454692) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 936856480001851412) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 114359276273686) (lf 548869)) (node (lf 26940786663433) (lf 13691805772) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912925767) (lf 109962706092076) (lf 6912925767) (lf 6912925767)) (node (lf 7315726437) (lf 91269867438118) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760605869319544422404) (lf 3195253) (lf 127556637229126) (lf 79791760605869319544422404)) (node (lf 16040419495) (lf 7822230218754297856024) (lf 16040419495) (lf 16040419495)) (node (lf 114912724082829) (lf 8265105220901695832128) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930564993069) (lf 1130537660848177232) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14161207443) (lf 918820090991370268) (lf 7674737344151785357360) (lf 14161207443)) (node (lf 105015642742935) (lf 7822284264148849655836) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364932) (lf 698136016963354636) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421719) (lf 7231916385199915925512) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 221203) (lf 11544059948) (lf 221203) (lf 221203)) (node (lf 4362592287) (lf 9371900839435329765406) (lf 4362592287) (lf 4362592287)) (node (lf 761941) (lf 138004547862548) (lf 761941) (lf 761941)) (node (lf 3260681) (lf 8560172032700990390284) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3391821) (lf 9076843001849941131286) (lf 1335435)) (node (lf 1400875) (lf 14362894422) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 7527091336166825705524) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1130511270421233712) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3441021) (lf 140753327095916) (lf 1155085)) (node (lf 12953460909) (lf 9371810764144247308312) (lf 12953460909) (lf 12953460909)) (node (lf 5436399631) (lf 117661435084876) (lf 5436399631) (lf 5436399631)) (node (lf 1648386740300103782) (lf 630578718380752904) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 47830836387863) (lf 878301993499017246) (lf 1098987168514752568) (lf 47830836387863)) (node (lf 31339638497305) (lf 8265096193911231774748) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116066455) (lf 936833944040112140) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 7305793433487435923464) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 1008905283517022260) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738222010417) (lf 918833285130780712) (lf 35738222010417) (lf 35738222010417)) (node (lf 6510338079) (lf 16845668388) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 108861181181966) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 108862791794726) (lf 11074084997)) (node (lf 59926672416781) (lf 7379400274593406222360) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 8265105214304626065460) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 138001997414456) (lf 16040927463) (lf 16040927463))) (node (node (lf 774704907278172292) (lf 810731499300347928) (lf 1098968476816965668) (lf 774704907278172292)) (node (lf 64324987412517) (lf 6641539521041959993372) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 1130481580922486792) (lf 53331750395977) (lf 53331750395977)) (node (lf 64329148440629) (lf 675614714654539784) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118208171532435) (lf 94568939094056) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 6641602572536254922782) (lf 2056381) (lf 2056381)) (node (lf 12691792315561036808216) (lf 1130500273023090702) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 140204310388927) (lf 76969572204556) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1351843) (lf 13087719478) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 13422362664) (lf 565315) (lf 565315)) (node (lf 12987084341976450695248) (lf 15570526312) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326245) (lf 7674737325460087685134) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 13288128568) (lf 9597689991)) (node (lf 130304007577741) (lf 954846689523728408) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 9371864823832450269238) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059530792) (lf 1130533261996294212) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 3288457229) (lf 10201096216) (lf 936839987327336486) (lf 3288457229)) (node (lf 134153036538020) (lf 7379472334386467536924) (lf 134153036538020) (lf 134153036538020)) (node (lf 14430150867) (lf 882790748243132424) (lf 14430150867) (lf 14430150867)) (node (lf 69826975162423) (lf 6493992579054663139336) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1677910025) (lf 548904) (lf 1677910025) (lf 1677910025)) (node (lf 532541) (lf 8264961087021922041886) (lf 532541) (lf 532541)) (node (lf 1827027) (lf 221204) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 135249326424076) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 13087801408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 7896017206044386557996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 792723704772952100) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 17180917780) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 738672806019235862) (lf 548883)) (node (lf 57727112241161) (lf 963886881576763476) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 112161729380396) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 1130512369261789222) (lf 7852630117) (lf 7852630117))) (node (node (lf 900803497552822404) (lf 3162487) (lf 140750776959046) (lf 900803497552822404)) (node (lf 855780697633505422) (lf 7084369463003828371480) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912724033677) (lf 9371954901322555981888) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 1130537662458789992) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004465171) (lf 954870333855924252) (lf 8707800048277673082928) (lf 29139004465171)) (node (lf 1107989974220161174) (lf 9371810766343270563868) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1098999269653364932) (lf 10403020812) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372058511608756486326) (lf 8707655911099364409352) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269907) (lf 819754099167117364) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 123155906297886) (lf 8523341855) (lf 8523341855)) (node (lf 761885) (lf 138005219033108) (lf 761885) (lf 761885)) (node (lf 3375377) (lf 8707908114877520871436) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 107763145932836) (lf 7158066364012550996100)) (node (lf 1417387) (lf 15033172003) (lf 1417387) (lf 1417387)) (node (lf 5436416069) (lf 100067638165556) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041038983332) (lf 1044931880975925296) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5167489029) (lf 3359103) (lf 140753863966836) (lf 5167489029)) (node (lf 7717953587) (lf 112160387203096) (lf 7717953587) (lf 7717953587)) (node (lf 7449665551) (lf 117661971955796) (lf 7449665551) (lf 7449665551)) (node (lf 7986913395) (lf 6493893499862860808200) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 954849988058832926) (lf 1153035862406725688) (lf 47832447049751)) (node (lf 516157) (lf 117658213859356) (lf 516157) (lf 516157)) (node (lf 1108003719927611542) (lf 1130533258238197772) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711438234930479164) (lf 9445615746041636225032) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 10551960982613777399830) (lf 12080144436) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705601592) (lf 864791188308672552) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1040479) (lf 16845766704) (lf 1040479) (lf 1040479)) (node (lf 3490077) (lf 135249460641806) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 140748629475366) (lf 13221798021)) (node (lf 90673421184014633310388236) (lf 85772107743256) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455598217) (lf 9371954894725486215220) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 138004279394360) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 864780748853870616) (lf 8560181053094384680996) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 86871887822876) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 1130485978969063432) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 90169080578056) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782210711) (lf 107214597963816) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 8264916051025648255006) (lf 2056383) (lf 2056383)) (node (lf 1549291054011318296) (lf 1130511268139532302) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 9445881521099197104318) (lf 1062926485121302540) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351717) (lf 918839882200670272) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 13690830888) (lf 1614019) (lf 1614019)) (node (lf 123709958095056) (lf 15973179502) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309863) (lf 10066509844) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3260777) (lf 16375513144) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 6641602569237720039448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 117659958689846) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108541542600) (lf 1130538759554515012) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5436219407) (lf 711654507528044572) (lf 9445615762534310641702) (lf 5436219407)) (node (lf 31339772698647) (lf 94568469331996) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 936833943771676680) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386258998) (lf 8707601867903835865096) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 3825410069) (lf 810742501865848876) (lf 3825410069) (lf 3825410069)) (node (lf 4094009373) (lf 7822284265248361283614) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 137999849668628) (lf 1728715) (lf 1728715)) (node (lf 3260675) (lf 8707601870102859120652) (lf 3260675) (lf 3260675))) (node (node (lf 10847144912192706764834) (lf 13422362659) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125908377215173) (lf 7527091331768779194412) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 882795697320525860) (lf 1876131) (lf 1876131)) (node (lf 3178809) (lf 96760781733908) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 792716001547780118) (lf 1204357)) (node (lf 31338833158153) (lf 14228676692) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 116559775957036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1130533259983028262) (lf 7852564517) (lf 7852564517))) (node (node (lf 109961364447364) (lf 3309943) (lf 135253889826896) (lf 109961364447364)) (node (lf 1071961176731336846) (lf 8264961083723387158552) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130305886822541) (lf 7896161336625625464904) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233580) (lf 1130537662861443182) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801187861) (lf 10469531676) (lf 936856480001851448) (lf 46732801187861)) (node (lf 35737953558581) (lf 8265042150715703230492) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986667591) (lf 792718755963994124) (lf 7986667591) (lf 7986667591)) (node (lf 17248985321) (lf 882780298319167496) (lf 17248985321) (lf 17248985321))) (node (node (lf 10478164980977407000588) (lf 900818886352986164) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 900814488306286632) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 1130500273559961622) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 7305586271203111387150) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 129753378816036) (lf 4630585349)) (node (lf 1925291) (lf 1144037461594194016) (lf 1925291) (lf 1925291)) (node (lf 57729259970569) (lf 7822320306140008218676) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1071953478740197424) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 3473791) (lf 7305658340891777351716) (lf 42334217805837)) (node (lf 16308936883) (lf 8265105198911463276568) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407022094) (lf 123159664394326) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443662515) (lf 9126969352) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 1008913529518686238) (lf 7674737355146901635140) (lf 118207768879251)) (node (lf 516139) (lf 139648446742556) (lf 516139) (lf 516139)) (node (lf 5839167513) (lf 1153059502712422412) (lf 5839167513) (lf 5839167513)) (node (lf 2089087) (lf 9445624753240890982408) (lf 2089087) (lf 2089087))) (node (node (lf 999886538786652302) (lf 1144021519816441908) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197744817) (lf 12214255656) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114603743) (lf 13154607172) (lf 17114603743) (lf 17114603743)) (node (lf 3440927) (lf 7674593210272011567118) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 114361021104176) (lf 2617319431)) (node (lf 97318390292621) (lf 7822131139562495524888) (lf 97318390292621) (lf 97318390292621)) (node (lf 936859236700815496) (lf 8265006136212335362102) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781927) (lf 138005084799032) (lf 16577781927) (lf 16577781927))) (node (node (lf 122891) (lf 918817891968114712) (lf 792724797640802342) (lf 122891)) (node (lf 93091568025198314593337364) (lf 864776894657396764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034097868) (lf 738675560167014408) (lf 15034097868) (lf 15034097868)) (node (lf 16443547829) (lf 107761266884616) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026202252887867526) (lf 116561319460904) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1400987) (lf 7527082316872943042590) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 1044920335231418382) (lf 778315) (lf 778315)) (node (lf 8658083905) (lf 91268860657676) (lf 8658083905) (lf 8658083905))) (node (node (lf 88255274378863047984037892) (lf 954870336271843392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1144030862041055272) (lf 1613893) (lf 1613893)) (node (lf 140752589652176) (lf 16846323828) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309867) (lf 458772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 114362363281476) (lf 13355901063)) (node (lf 11879669927) (lf 7822194189957278826520) (lf 11879669927) (lf 11879669927)) (node (lf 59928551661581) (lf 7822320312737077985344) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 1130533262130511942) (lf 7449960491) (lf 7449960491))) (node (node (lf 5436219401) (lf 774708756574732316) (lf 882802288551723056) (lf 5436219401)) (node (lf 65424633159703) (lf 8264952078723155656732) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820693) (lf 1130533257969762312) (lf 6241820693) (lf 6241820693)) (node (lf 16577880279) (lf 747672308692598792) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268885128) (lf 918828892922937388) (lf 10268885128) (lf 10268885128)) (node (lf 12953559213) (lf 9371810767442782191646) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 16844783636) (lf 1663131) (lf 1663131)) (node (lf 3326211) (lf 8707610877302113878028) (lf 3326211) (lf 3326211))) (node (node (lf 12282290311) (lf 954875282128011340) (lf 12282290311) (lf 12282290311)) (node (lf 117111747289221) (lf 7527136367765052981292) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 1044925283906158628) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 114354578456596) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 7674737329858134196246) (lf 1204359)) (node (lf 57728186064937) (lf 1008923970718318627) (lf 57728186064937) (lf 57728186064937)) (node (lf 4899528773) (lf 9371909854331165917228) (lf 4899528773) (lf 4899528773)) (node (lf 15638241477) (lf 1130538757541249062) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3219847) (lf 135255500439656) (lf 9597722763)) (node (lf 3288703017) (lf 7527136356769936703512) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132620) (lf 139651399532616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307430383788) (lf 5239505895649074839560) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1237015) (lf 107212987236382) (lf 1153029265336860728) (lf 1237015)) (node (lf 35737953558553) (lf 7896125283639350624284) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038389123694614) (lf 882790748511567884) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17181884648) (lf 1062924286098341896) (lf 17181884648) (lf 17181884648))) (node (node (lf 103364630364300) (lf 954862087988478004) (lf 103364630364300) (lf 103364630364300)) (node (lf 1564831) (lf 11543085096) (lf 1564831) (lf 1564831)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 91268994875406) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 140748495257636) (lf 2483200005)) (node (lf 59926403964965) (lf 17046683715) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047028745) (lf 112162266251316) (lf 7047028745) (lf 7047028745)) (node (lf 7449927719) (lf 1153059505128341552) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049477) (lf 702645109250031640) (lf 8560081973902582349860) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 9371954879332323426328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 663629) (lf 2056219) (lf 663629) (lf 663629)) (node (lf 9224480056519836713138) (lf 1044909887320129544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834823) (lf 13087522846) (lf 9076734941847163109446) (lf 100615582834823)) (node (lf 1564861) (lf 864777994169024542) (lf 1564861) (lf 1564861)) (node (lf 6510256201) (lf 10403037198) (lf 6510256201) (lf 6510256201)) (node (lf 14093884494345342271550) (lf 6493893502061884063756) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 303139) (lf 1008906383028650038) (lf 303139) (lf 303139)) (node (lf 140750441922748) (lf 12885426216) (lf 140750441922748) (lf 140750441922748)) (node (lf 17114587295) (lf 16845946950) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 1107963581578018830) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 134152230699056) (lf 4764852231)) (node (lf 97318390243469) (lf 819738698689347608) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 109963377180726) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353597059760200) (lf 936856485035114564) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480971) (lf 1008895936929988632) (lf 8560081975002093977638) (lf 10671480971)) (node (lf 1098981675319574692) (lf 10469310492) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167571) (lf 792718755695558664) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 129751499767816) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 123156241842216) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 7379517371482252951582) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1130534357884059662) (lf 1810643) (lf 1810643)) (node (lf 17249067201) (lf 108861046964236) (lf 17249067201) (lf 17249067201))) (node (node (lf 125906229502117) (lf 1008913531800387648) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 15033172008) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942183) (lf 17181139072) (lf 942183) (lf 942183)) (node (lf 3506477) (lf 15570108436) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1677795333) (lf 3244399) (lf 134153572876356) (lf 1677795333)) (node (lf 16040468647) (lf 6715425574329711493144) (lf 16040468647) (lf 16040468647)) (node (lf 100344827939109294114947084) (lf 112163071557696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1130538759688732742) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023082331226120) (lf 878301993364799516) (lf 1107982273275691056) (lf 1225023082331226120)) (node (lf 93696104703966975552176150) (lf 7896026204447548293148) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 1130537656016338952) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 8560036922513145774088) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253512) (lf 954857684640227372) (lf 1253512) (lf 1253512)) (node (lf 12684992669) (lf 8265060166213724373022) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 138001997414420) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 936825693676175372) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174565) (lf 963882483530252364) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 105564659515436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1130537657895387172) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 1062963868517138452) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3506497) (lf 135249997512726) (lf 155655)) (node (lf 57727649128487) (lf 1144026463994478659) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839052807) (lf 9371846803936382615596) (lf 5839052807) (lf 5839052807)) (node (lf 7852597349) (lf 137999849816102) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370119) (lf 3228021) (lf 130855172161606) (lf 110511187370119)) (node (lf 16040419471) (lf 7896017195049270280216) (lf 16040419471) (lf 16040419471)) (node (lf 112713566560397) (lf 117660629778496) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 1130538760359821392) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161436819) (lf 918841536836894748) (lf 8560181059691454447664) (lf 14161436819)) (node (lf 135801968320663) (lf 7896071240443822080028) (lf 135801968320663) (lf 135801968320663)) (node (lf 120960574963908) (lf 85221546557452) (lf 120960574963908) (lf 120960574963908)) (node (lf 140204310421687) (lf 7305703361494888349704) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 221195) (lf 11543273516) (lf 221195) (lf 221195)) (node (lf 8523358271) (lf 8265105202209998159902) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 130852286480404) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 8707745985290935238668) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3457357) (lf 91270471270436) (lf 1597579)) (node (lf 3020251147) (lf 1144031964036055126) (lf 3020251147) (lf 3020251147)) (node (lf 7047028807) (lf 7822239241346715402292) (lf 7047028807) (lf 7047028807)) (node (lf 16443547845) (lf 891809493645049904) (lf 16443547845) (lf 16443547845))) (node (node (lf 1946263563) (lf 3473789) (lf 135255903092846) (lf 1946263563)) (node (lf 12886352044) (lf 7822320290746845429784) (lf 12886352044) (lf 12886352044)) (node (lf 7449747471) (lf 123158993305676) (lf 7449747471) (lf 7449747471)) (node (lf 17114718443) (lf 7674476113383164837896) (lf 17114718443) (lf 17114718443))) (node (node (lf 47832447000599) (lf 864777994370547742) (lf 1153030364848504888) (lf 47832447000599)) (node (lf 35737953443865) (lf 116558702215196) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108007568553951430) (lf 1044920335097200652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658002029) (lf 7674728314962298044424) (lf 8658002029) (lf 8658002029))) (node (node (lf 1302559) (lf 1008913530995081268) (lf 1302559) (lf 1302559)) (node (lf 70922862534705) (lf 954862082686615592) (lf 70922862534705) (lf 70922862534705)) (node (lf 778327) (lf 11141341222) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 114358739402766) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 114360350015526) (lf 13221568645)) (node (lf 59926403915789) (lf 7526974227183351070744) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 117659824472116) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 114359611818040) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095354028164) (lf 810737553325326360) (lf 1153011673150717988) (lf 918820095354028164)) (node (lf 64324987412501) (lf 7084261378811794538524) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 85221278121992) (lf 5436448841) (lf 5436448841)) (node (lf 7852564565) (lf 8559964864919107715080) (lf 7852564565) (lf 7852564565))) (node (node (lf 118209782145171) (lf 98966985670696) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 7084324430306089467934) (lf 1564851) (lf 1564851)) (node (lf 1549291054145634328) (lf 85221681070094) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445881521099734106334) (lf 882782497342128140) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368227) (lf 1144014369366499382) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 1144024264971190312) (lf 581699) (lf 581699)) (node (lf 141302345490641) (lf 16846225512) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 8560181040999756775438) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 13959299128) (lf 10134560903)) (node (lf 130303739076749) (lf 963853888912687128) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 116560447045686) (lf 15772246155) (lf 15772246155)) (node (lf 1621353596925313064) (lf 1071964473856475204) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 5435940877) (lf 13087473688) (lf 1044926379994841126) (lf 5435940877)) (node (lf 1499191) (lf 7527046286976412385308) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 1130511267736879112) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 738665109437841416) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825410071) (lf 1597480) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 100066161770526) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 1269780) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 140746884644876) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682161262724) (lf 1144019866924638272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 8264952087519248678956) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1130500274499485732) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 882795691481792532) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 8560027923010472411158) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 1008922877850550356) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575462789314) (lf 9371864818334892130348) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 936839992360697894) (lf 7315693637) (lf 7315693637))) (node (node (lf 109960357789828) (lf 3211639) (lf 127557308317776) (lf 109960357789828)) (node (lf 1071961176731369638) (lf 7527091320773662916632) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306960662733) (lf 139650862661696) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 1130538761970434152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 9445795912016963928112) (lf 29139004497941)) (node (lf 1107986125593821334) (lf 7527172387765978988572) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134155184283844) (lf 16845471756) (lf 134155184283844) (lf 134155184283844)) (node (lf 17249001717) (lf 9002803816279254106120) (lf 17249001717) (lf 17249001717))) (node (node (lf 1269899) (lf 864790095440904244) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 9371954882630858309662) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 10403102742) (lf 15101305045) (lf 15101305045)) (node (lf 3408145) (lf 82472901722126) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3408207) (lf 108862657576996) (lf 1089541)) (node (lf 11611234443) (lf 15033720928) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 8265006135112823734324) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1130531061630828592) (lf 1892455) (lf 1892455))) (node (node (lf 3020136461) (lf 3383707) (lf 140753998184566) (lf 3020136461)) (node (lf 3691405331) (lf 9371864807339775852568) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879407054918) (lf 123159530176596) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13651122103080490516530) (lf 639585917635510280) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 84023517546404981246148614) (lf 963859941058854942) (lf 1062977062656868408) (lf 84023517546404981246148614)) (node (lf 499755) (lf 9371909845535072895004) (lf 499755) (lf 499755)) (node (lf 1108007568553853078) (lf 1130537656284774412) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1711438234930348092) (lf 7674737322161552801800) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 10551960982613777399822) (lf 13087703092) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806492703664705601584) (lf 900819985864507432) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 778271) (lf 1269816) (lf 778271) (lf 778271)) (node (lf 3522845) (lf 140747018862606) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3375457) (lf 11811618864) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 9371648634557661675544) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 139650057355316) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 138004547862584) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828892453707908) (lf 864774695835664408) (lf 8707908128071660404772) (lf 918828892453707908)) (node (lf 64324987297813) (lf 774704900767809564) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734856) (lf 9127026696) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662549) (lf 91268592222216) (lf 16443662549) (lf 16443662549))) (node (node (lf 6715326495144419672198) (lf 105564055535656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466539) (lf 94568603549726) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 891797947900542990) (lf 778333) (lf 778333)) (node (lf 9408965512754617893054) (lf 675616913677795340) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 29140078370853) (lf 954868679756480547) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 963886874261880872) (lf 1630403) (lf 1630403)) (node (lf 140752589668572) (lf 16846274670) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326247) (lf 82467130359828) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 16509747256) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 6715389545532692463640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 9371909859828724056118) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 936857584546742342) (lf 1925227) (lf 1925227))) (node (node (lf 3288440841) (lf 878288799225069596) (lf 8560181054193896308774) (lf 3288440841)) (node (lf 65424767508519) (lf 9371720694350722990108) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 1130517864806744072) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798700558169410289718) (lf 9002749773083725561864) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3825410057) (lf 864785697394393132) (lf 3825410057) (lf 3825410057)) (node (lf 499757) (lf 7896071241543333707806) (lf 499757) (lf 499757)) (node (lf 2056403) (lf 96767425511444) (lf 2056403) (lf 2056403)) (node (lf 3285391) (lf 9002749775282748817420) (lf 3285391) (lf 3285391))) (node (node (lf 10847144904496058220550) (lf 13422362691) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111478853765) (lf 7822239236948668891180) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 1130511269615927332) (lf 1925351) (lf 1925351)) (node (lf 3211577) (lf 936845484885409812) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 7305703369191469744150) (lf 1335429)) (node (lf 57728185999397) (lf 1144030864524427348) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 9371900847131911159852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1071947981182058534) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 3342711) (lf 140751448047696) (lf 1006739467)) (node (lf 1071961176328683662) (lf 100065759117336) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8707854109071898132676) (lf 116561655005256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 1108016360619688046) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83417800140907063963435012) (lf 13087506460) (lf 1044942872669356088) (lf 83417800140907063963435012)) (node (lf 31339772813353) (lf 109961632350236) (lf 31339772813353) (lf 31339772813353)) (node (lf 5839052823) (lf 1130500272888872972) (lf 5839052823) (lf 5839052823)) (node (lf 140753999134952) (lf 891787497708126216) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10478164998020038606868) (lf 918833290969448500) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564855) (lf 918828887084204072) (lf 1564855) (lf 1564855)) (node (lf 14832803997) (lf 85222217941014) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 7674521152677973508110) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 130852890460196) (lf 1409392645)) (node (lf 1417261) (lf 1144037463741677664) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 7896107282434980642868) (lf 7047094345) (lf 7047094345)) (node (lf 7047274535) (lf 1130534360165761072) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3506559) (lf 8560036937906308562980) (lf 95118293049483)) (node (lf 12282388627) (lf 117657945423896) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 9371954913417183887446) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 792708304429285384) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 10603487262) (lf 8560226106682844512324) (lf 87421443301511)) (node (lf 516123) (lf 774706000279437342) (lf 516123) (lf 516123)) (node (lf 6510272585) (lf 85221680775182) (lf 6510272585) (lf 6510272585)) (node (lf 14093889002893308969054) (lf 8560226073697495678984) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 999903581552459926) (lf 900819985864613942) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197728433) (lf 1144014369366392872) (lf 141300197728433) (lf 141300197728433)) (node (lf 15101321375) (lf 16845930564) (lf 15101321375) (lf 15101321375)) (node (lf 3473695) (lf 9076545759876487626766) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 127555160834096) (lf 4764803079)) (node (lf 130304007577771) (lf 8264852997332330070040) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560226109437932765320) (lf 105565330604086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 138005219033144) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497671) (lf 954852741401444376) (lf 7231916401692590342182) (lf 2080497671)) (node (lf 134702322573477) (lf 918820090991149084) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034097864) (lf 1130493675550572552) (lf 15034097864) (lf 15034097864)) (node (lf 16443416757) (lf 108860778528776) (lf 16443416757) (lf 16443416757))) (node (node (lf 7896026205551489900678) (lf 117653515862051) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056363) (lf 8264952079822667284510) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 1130531059349127182) (lf 680011) (lf 680011)) (node (lf 70927023611969) (lf 96766418878476) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88255274414891845003001860) (lf 963875879145463872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 1008923970718318632) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 16509747227) (lf 843877) (lf 843877)) (node (lf 3326251) (lf 13153894420) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 127556503011396) (lf 13356032135)) (node (lf 11879669903) (lf 8264916047727113371672) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114947140) (lf 109964048269376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 1071965573368102982) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225005487863463944) (lf 878296495806578716) (lf 891809487940681776) (lf 1225005487863463944)) (node (lf 93694038668630720082395158) (lf 98966515908636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852433477) (lf 1071941932593037320) (lf 7852433477) (lf 7852433477)) (node (lf 16577880247) (lf 7231871349203642138632) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253526) (lf 918828887084392492) (lf 1253526) (lf 1253526)) (node (lf 12953559197) (lf 7896107270340352737310) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956932425629850) (lf 107762541953044) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 792710503989641228) (lf 3350935) (lf 3350935))) (node (node (lf 15503646887) (lf 954875276826345539) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167502018) (lf 7822284272944942678060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1062939682415673380) (lf 1990891) (lf 1990891)) (node (lf 3473723) (lf 127550328602644) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 8560181045397803286550) (lf 1335431)) (node (lf 57727649128457) (lf 14362001443) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259987013) (lf 123156845821996) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 96767425577008) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3375485) (lf 140753058660456) (lf 13624254603)) (node (lf 4362477613) (lf 7822284261949826400280) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 116561923440716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 630578715964833800) (lf 1957999) (lf 1957999))) (node (node (lf 17044108140563) (lf 774706001822973982) (lf 936857579513495608) (lf 17044108140563)) (node (lf 31339772715033) (lf 112160655638556) (lf 31339772715033) (lf 31339772715033)) (node (lf 118211661586583) (lf 1130511268005314572) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181868264) (lf 1098953083654176776) (lf 17181868264) (lf 17181868264))) (node (node (lf 120956816408716) (lf 954862082686738484) (lf 120956816408716) (lf 120956816408716)) (node (lf 2089151) (lf 819754091852234792) (lf 2089151) (lf 2089151)) (node (lf 6510338135) (lf 1130534358420930582) (lf 6510338135) (lf 6510338135)) (node (lf 3326231) (lf 96766553096206) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630683653) (lf 3293529) (lf 96768163708966) (lf 4630683653)) (node (lf 59926403964941) (lf 17047249022) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614661) (lf 7896161325630509187124) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 107762541953080) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093893) (lf 711652308504789016) (lf 891802890870915108) (lf 112710479093893)) (node (lf 1482805) (lf 139648178307096) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 698134917183275016) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 1098953083653881864) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 1144003926154002462) (lf 9445669823322025230406) (lf 118207768879239)) (node (lf 1548467) (lf 1008893184392364062) (lf 1548467) (lf 1548467)) (node (lf 6510256153) (lf 738675560569667598) (lf 6510256153) (lf 6510256153)) (node (lf 141304358953199) (lf 7674485122781442850828) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 319523) (lf 1008913531129298998) (lf 319523) (lf 319523)) (node (lf 1153027620231151792) (lf 918844280247222312) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843297) (lf 13959913552) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 7305793436785970806798) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3228003) (lf 135251742343216) (lf 2617434119)) (node (lf 130304007577765) (lf 864774695634141208) (lf 130304007577765) (lf 130304007577765)) (node (lf 630859) (lf 7822338321638029361206) (lf 630859) (lf 630859)) (node (lf 1621353597059760168) (lf 1130517868833275972) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10671480967) (lf 1008913529116033048) (lf 9076590809066900946982) (lf 10671480967)) (node (lf 134153036538034) (lf 1144000075715117084) (lf 134153036538034) (lf 134153036538034)) (node (lf 7718215763) (lf 1130500272620437512) (lf 7718215763) (lf 7718215763)) (node (lf 69826975260759) (lf 135249057988616) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31337759301653) (lf 123158389325864) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 7527091324072197799966) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 1130537656418992142) (lf 1810635) (lf 1810635)) (node (lf 141304358772929) (lf 114358605185036) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125905692565637) (lf 12885426211) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 17046683688) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843843) (lf 17181925504) (lf 843843) (lf 843843)) (node (lf 3211569) (lf 15838576660) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2751668233) (lf 3285391) (lf 135253084520516) (lf 2751668233)) (node (lf 16040583345) (lf 7084360455804573614104) (lf 16040583345) (lf 16040583345)) (node (lf 100344827939107644646129676) (lf 9371864829330008408128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 1130531063778312272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023082331209736) (lf 878307490923020316) (lf 7305793455477668479024) (lf 1225023082331209736)) (node (lf 93696104730989123407757334) (lf 8264961085922410414108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 1107970729612066824) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 8707610875103090622472) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 963864884029186092) (lf 1269787) (lf 1269787)) (node (lf 864795044384964764) (lf 112160789856286) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 794717) (lf 114359611818004) (lf 794717) (lf 794717)) (node (lf 3547567) (lf 1044912086343680012) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 13690830883) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 9371810775139363586092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1130538757407031332) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 10066788374) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286727) (lf 3522881) (lf 140747555733526) (lf 286727)) (node (lf 31338833174537) (lf 1144026468625399884) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 7822338316140471222316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1130511269750145062) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370117) (lf 3277173) (lf 134153707094086) (lf 110511187370117)) (node (lf 16040583335) (lf 98966247473176) (lf 16040583335) (lf 16040583335)) (node (lf 121510062301381) (lf 9371909865326282195008) (lf 121510062301381) (lf 121510062301381)) (node (lf 59930162339885) (lf 1130533264412213352) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 945853788618670227) (lf 954852741669879836) (lf 9076689893756261417008) (lf 945853788618670227)) (node (lf 855784546461073558) (lf 8265006121918684200988) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134155184283858) (lf 137998104690700) (lf 134155184283858) (lf 134155184283858)) (node (lf 140204310323415) (lf 7674638242969750470664) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286299) (lf 13087637548) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 117658348077086) (lf 4228309023) (lf 4228309023)) (node (lf 761933) (lf 138004682096660) (lf 761933) (lf 761933)) (node (lf 3326217) (lf 8707754992490189996044) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3490125) (lf 96768029491236) (lf 1335443)) (node (lf 7181017131) (lf 1144031961552699459) (lf 7181017131) (lf 7181017131)) (node (lf 4899528713) (lf 7896026217641687826484) (lf 4899528713) (lf 4899528713)) (node (lf 16443547813) (lf 1130512369932877872) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167489035) (lf 3506557) (lf 140753461313646) (lf 5167489035)) (node (lf 1466419) (lf 109961363914776) (lf 1466419) (lf 1466419)) (node (lf 7449698375) (lf 139651667968076) (lf 7449698375) (lf 7449698375)) (node (lf 17114718439) (lf 8707493781512778776584) (lf 17114718439) (lf 17114718439))) (node (node (lf 30238650327059) (lf 900806791725080606) (lf 1044949469739221048) (lf 30238650327059)) (node (lf 11511025036863824265240) (lf 9371900838335818137628) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999917328870719638) (lf 1130531059214909452) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852630109) (lf 8560172030501967134728) (lf 7852630109) (lf 7852630109))) (node (node (lf 10551816850382935736334) (lf 12080021539) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806208975238779568176) (lf 963869282075574312) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523604055) (lf 16845684774) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 129751902421006) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 127554489745446) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 7822122132363240767512) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 9371909858729212428340) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 138002668585016) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 819744752580083736) (lf 9002893903664964468772) (lf 918828891447050372)) (node (lf 31339638464533) (lf 7526983236581629083676) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 137997836255240) (lf 6510223437) (lf 6510223437)) (node (lf 7852564533) (lf 9002686722688942260232) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985488007) (lf 107214463729704) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 7527046288075924013086) (lf 1564843) (lf 1564843)) (node (lf 1549285556453179416) (lf 137998239203342) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9445881521099734106302) (lf 936825693675880460) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1400995) (lf 1144021519950659638) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 954875276826345512) (lf 614467) (lf 614467)) (node (lf 141302345474257) (lf 15838961772) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211559) (lf 9076689875064563744782) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 15570108472) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 1008889885857480728) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053954476615417994) (lf 9371900852629469298742) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257865) (lf 1130534361507938372) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288457225) (lf 1144003925751349272) (lf 1062940778772758566) (lf 3288457225)) (node (lf 31339772796967) (lf 7822194192156302082076) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 891797947497889800) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386390102) (lf 7305649318299359805448) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 31337759285257) (lf 139646432993320) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 9371765731446508404766) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 2056212) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 738667308461096972) (lf 3219847) (lf 3219847))) (node (node (lf 8412526040113556504708) (lf 1144021520621748288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 98967589650476) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 90170355810340) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 1044925280483049492) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 747680005273993238) (lf 1106053)) (node (lf 26940786647049) (lf 14228414548) (lf 26940786647049) (lf 26940786647049)) (node (lf 963880284776317062) (lf 7896161321232462676012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803497552822404) (lf 3252619) (lf 129756331606096) (lf 900803497552822404)) (node (lf 1071953479747289230) (lf 7822239225953552613400) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306155323533) (lf 7822338331533634011208) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 1130534364192292972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190542357) (lf 1008913529384468508) (lf 9445831940813982957616) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 7822320292945868685340) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 16577896681) (lf 9076590792574226530312) (lf 16577896681) (lf 16577896681))) (node (node (lf 1286173) (lf 864790088998453300) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 139648580960286) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 16845553686) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 6124994650483552600078) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 114360215797796) (lf 1409359877)) (node (lf 15772000427) (lf 15033172035) (lf 15772000427) (lf 15772000427)) (node (lf 7047028805) (lf 105565196386356) (lf 7047028805) (lf 7047028805)) (node (lf 7449944167) (lf 1062946279485440048) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167620109) (lf 3408255) (lf 6494001601647080685604) (lf 5167620109)) (node (lf 12282405043) (lf 7896161310237346398232) (lf 12282405043) (lf 12282405043)) (node (lf 12322848423588385046542) (lf 9371954912317672259668) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577896691) (lf 7674485120582419595272) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301523) (lf 963857187447791646) (lf 1153051255569743928) (lf 87421443301523)) (node (lf 499739) (lf 123155772080156) (lf 499739) (lf 499739)) (node (lf 6510272597) (lf 1107970729880502284) (lf 6510272597) (lf 6510272597)) (node (lf 1711438234393477180) (lf 8560181037701221892104) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 86441664369572064459407374) (lf 1144013272338382900) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806492703664705568816) (lf 918834384642424872) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8523603999) (lf 2056248) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 738668407972724750) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 107763951239216) (lf 1006706695)) (node (lf 90673421238059478307602444) (lf 6641539518842936737816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035209) (lf 7527136373262611120182) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 130852286480440) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 878307490654584856) (lf 9445795905419894161444) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 810733698323644444) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 10402988040) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662517) (lf 96766150443016) (lf 16443662517) (lf 16443662517))) (node (node (lf 7895918115861830975622) (lf 109964249595944) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466523) (lf 9371720695450234617886) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 1130512367651176462) (lf 761931) (lf 761931)) (node (lf 2105473) (lf 8707538819708075819020) (lf 2105473) (lf 2105473))) (node (node (lf 29140078338053) (lf 954868685058244672) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663171) (lf 1008922871206674472) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 16375513115) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457321) (lf 11006148628) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 17180917816) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 7379472332187444281368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 123157516910646) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 1130517868967493702) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435924489) (lf 89620666974236) (lf 8560226090190170095654) (lf 5435924489)) (node (lf 65424767508503) (lf 7379508363183486566428) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 1044920334828765192) (lf 1744981) (lf 1744981)) (node (lf 13798732086115580952630) (lf 9445471630853560107016) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10330428896601853558792) (lf 864785690951942188) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499741) (lf 8265006123018195828766) (lf 499741) (lf 499741)) (node (lf 1728667) (lf 138000520839188) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 9445471633052583362572) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 13423370312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907571875973) (lf 8264961094718503436332) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 891802896575283236) (lf 1990887) (lf 1990887)) (node (lf 3277113) (lf 107756703383572) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 9076590800270807924758) (lf 1597573)) (node (lf 57727112224777) (lf 1144030862041055299) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 8265105209906579554348) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1130534359494672422) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885787659) (lf 3449251) (lf 129757942218856) (lf 2885787659)) (node (lf 1450033) (lf 9371765728147973521432) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 117661166649416) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307833036972) (lf 1130538762373087342) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 83418980732527781374738436) (lf 1144000075715338268) (lf 1062957271447273528) (lf 83418980732527781374738436)) (node (lf 31339772813337) (lf 9371846795140289593372) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986667543) (lf 85221546852364) (lf 7986667543) (lf 7986667543)) (node (lf 17181884660) (lf 936823494652919816) (lf 17181884660) (lf 17181884660))) (node (node (lf 10478164998020038606860) (lf 918833285130903604) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 954857684640038952) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 137998776074262) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 9076473702282449567758) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 134151425392676) (lf 2483134469)) (node (lf 59926672416811) (lf 17046683683) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436416009) (lf 109963242962996) (lf 5436416009) (lf 5436416009)) (node (lf 7986864231) (lf 1130537658700693552) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093899) (lf 3539327) (lf 8707610890496253411364) (lf 112710479093899)) (node (lf 16308953267) (lf 9371909843336049639448) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 139652339056726) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 74770548949000) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 10940039198) (lf 9445669822222513602628) (lf 100615985504407)) (node (lf 417835) (lf 810734797835272222) (lf 417835) (lf 417835)) (node (lf 6510272537) (lf 698140415144149006) (lf 6510272537) (lf 6510272537)) (node (lf 14093889002893308837950) (lf 9076842994153359736840) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 999903581552459918) (lf 918834384642531382) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304816) (lf 918839882200645672) (lf 106115624304816) (lf 106115624304816)) (node (lf 17114587351) (lf 13288128539) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 7674638246268285353998) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 129754184122416) (lf 1543626759)) (node (lf 95119232770189) (lf 86871619387416) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 9371810780636921724982) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 891820488761327684) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 122887) (lf 954846689523949592) (lf 7305703377987562766374) (lf 122887)) (node (lf 134702859460773) (lf 954848888546983964) (lf 134702859460773) (lf 134702859460773)) (node (lf 123159329734856) (lf 747682759421771784) (lf 123159329734856) (lf 123159329734856)) (node (lf 134705544077493) (lf 114358336749576) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026205551422750854) (lf 117653516083240) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056347) (lf 98966650126366) (lf 2056347) (lf 2056347)) (node (lf 12765570287955020955674) (lf 1130533258372415502) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8657838145) (lf 9395699724) (lf 8657838145) (lf 8657838145))) (node (node (lf 88255274414894044026257412) (lf 963877535526600768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042086981) (lf 14362001448) (lf 55531042086981) (lf 55531042086981)) (node (lf 942181) (lf 16510050422) (lf 942181) (lf 942181)) (node (lf 3391789) (lf 13288128532) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 129755526299716) (lf 7305658333200028598407)) (node (lf 12819243175) (lf 94568200896536) (lf 12819243175) (lf 12819243175)) (node (lf 100344237589254090412032012) (lf 7822338327135587500096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 1130534361642156102) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080049508360) (lf 810737553593761820) (lf 936845484885475376) (lf 1225023080049508360)) (node (lf 93696104730989123407855654) (lf 7084369465202851627036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704818709) (lf 1130534357481406472) (lf 5704818709) (lf 5704818709)) (node (lf 17114783975) (lf 7305658325498614562824) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268885128) (lf 918841537910636588) (lf 10268885128) (lf 10268885128)) (node (lf 12685058221) (lf 109961766567966) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 138001863180308) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 7674638245168773726220) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981061849222) (lf 954875284275494988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 7896071249239915102252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1071946881670430756) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 129749620293652) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 8707800033984021921814) (lf 1597575)) (node (lf 57728185999369) (lf 14362632278) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 139649520484396) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 138000520904752) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3391869) (lf 134156257230956) (lf 13624270987)) (node (lf 4362477609) (lf 8265006119719660945432) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898083468) (lf 9371900864724097204300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735147) (lf 76974940848136) (lf 8523735147) (lf 8523735147))) (node (node (lf 17044108140551) (lf 810737553727979550) (lf 1044943972181000248) (lf 17044108140551)) (node (lf 35737953542185) (lf 9371864809538799108124) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164759) (lf 891797947766325260) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089211) (lf 1107960283043135496) (lf 2089211) (lf 2089211))) (node (node (lf 120958896808090) (lf 963869287243235380) (lf 120958896808090) (lf 120958896808090)) (node (lf 17114325151) (lf 864790088797028392) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 11006148635) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 9529917454) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 11140530214) (lf 4630814725)) (node (lf 26941055082509) (lf 702645107438092312) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 116560312827956) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 138001863180344) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 89620398538776) (lf 1044925280483213348) (lf 112711552835717)) (node (lf 31339638579237) (lf 711654505716105244) (lf 31339638579237) (lf 31339638579237)) (node (lf 663625) (lf 1130480481410842632) (lf 663625) (lf 663625)) (node (lf 7852679253) (lf 82472499068936) (lf 7852679253) (lf 7852679253))) (node (node (lf 118209782161559) (lf 1144001175226966046) (lf 9076843028238220197958) (lf 118209782161559)) (node (lf 1548459) (lf 10603528222) (lf 1548459) (lf 1548459)) (node (lf 5704851481) (lf 1130493675953225742) (lf 5704851481) (lf 5704851481)) (node (lf 141304358887647) (lf 675616911396077580) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 352291) (lf 12215148598) (lf 352291) (lf 352291)) (node (lf 140750441922736) (lf 954873077803057192) (lf 140750441922736) (lf 140750441922736)) (node (lf 6510338129) (lf 16846028880) (lf 6510338129) (lf 6510338129)) (node (lf 3260709) (lf 7674728318260832927758) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 140749300564016) (lf 4764917767)) (node (lf 103915728511117) (lf 900803493189976088) (lf 103915728511117) (lf 103915728511117)) (node (lf 876619) (lf 8265060179407863906358) (lf 876619) (lf 876619)) (node (lf 13282128667113555558440) (lf 1044942876092203076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86871016292486) (lf 10200834072) (lf 882796790993584166) (lf 86871016292486)) (node (lf 134152566751396) (lf 6715389547731715719196) (lf 134152566751396) (lf 134152566751396)) (node (lf 7718232147) (lf 85221278416904) (lf 7718232147) (lf 7718232147)) (node (lf 69826975260727) (lf 140746616209416) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1677910037) (lf 327715) (lf 1677910037) (lf 1677910037)) (node (lf 4362575917) (lf 7822239229252087496734) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 1107970730014720014) (lf 2056413) (lf 2056413)) (node (lf 17248821441) (lf 127552744914956) (lf 17248821441) (lf 17248821441))) (node (node (lf 810742502000967812) (lf 12886237248) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 7379508371979579588652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 747687708499165220) (lf 942147) (lf 942147)) (node (lf 3375413) (lf 16375513108) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4899151881) (lf 3482023) (lf 140750642741316) (lf 4899151881)) (node (lf 16040468623) (lf 7379508360984463310872) (lf 16040468623) (lf 16040468623)) (node (lf 100344827939109294114897932) (lf 116561118134336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 1130533262801600592) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 900805692213452828) (lf 7674728336952530599984) (lf 1543675923)) (node (lf 100617327796375) (lf 100066027552796) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 1130538755527983112) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 9002758780282980319240) (lf 16577781943) (lf 16577781943))) (node (node (lf 237595) (lf 1008913530458210348) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 9371864810638310735902) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 138002668584980) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 1062926485121597452) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241189) (lf 13691543628) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 7527172396562072010796) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 792724804284579878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 107762206408726) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p39165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b6476882151d954b1e0e1804703bd4b161918315063e2a2a961d2c31fa605947e552c382d6057c7fe469b8b1a172a34bc69b0bca1a5a960c4cb0b1e127a95fc5870162494c344824d114a1f6643f87d8a57b12ec55552bb8c66198295cc70d0a0d079e31481e6a56f09145f052b58136030a959c395060d4ac63fd886ea55f12ec65241d3837600dc12281d28f8719840dd8245006e1f0a956c09b018d4aae8cd83590d6e0aea954c56706b1040e0c481030ae94a9e3af85d088ff0e3c23f45d3879616342c783fc8ba3174c2ac85d08ff322dc19c88090ff14a9617c88b191621f9e44b87e6a5470f2c31291e907f906860c381a0a54316d42e5529f8136031294ec18d030e031294dc4e50d75220e44d8882a533026c06f5297838e08b4015529585da07ba949c38f076d4a4600e85fea51f0f140308406910f21f4443528d855e0d62945c1c50c9e17fa944d16d0efd4a1e0e185fea50b226c3c052838cbe07b4940d16d10c9205e40b88990efd49fe00d802101bd49f672982c71b1120c644b8830a4f701141fd46b58bfe1c8435a8574a4f306ec8e481d6a4ef0f0c1ef4f45806e00fc7a252759132205a939d27324ea411c0fc9030a4eb08441029024a4e7409c82a81ff207949c62b08573092d49be1768baca4db06ec0e9526b80ca022a933c72124cd49a61e18607085a0f7a933c6b10ae949961638609007607523f5c607085e19823e2c3270f8a22643f55263a4c603c40718fa4a4c73ce40758f5ca4c30e6c0da525f88ba15ec23b525d827216e40dc40cd8b760e7c3a540c9819200440665173872e45ca92dc59307ca125a92cc71f0b6e1c243a4525783020e1c09081aaa4ab0e4c38f86f10eb61d22929c36d0d121cba928c3630afa1674927c5c3075a214c42a8804836b06240da454f8b66493a23fc22b05460a4223cc4790a9e11fa927c71f0eba49361c9874aa4971ddc3d9476799120f063a98cb8877f05fc27c819481270f0419d83be8123024c00780908ecb00343b38764a49319ec2335247813a120c063441580e61052922c71f0de21d242b186baa487170c39c920f915621328d0c2a323411e8644b87a080030024000920e882b0f342918651082949061ce874ca47f186c1fa523d8c3a19aa91dc60903a548e61cc8746a46f13fc2808574a46b19240fb52338c5e198a918c593093548be36a871890770abc18447ed8f7a1fb23b6c76d1076151a0d1c18703451d3638f874ca45b21f43f7522b84ba1a52914c43d2409489e2de84d2a44b0f2c0e1804b0055488e2718574800f0b1c00380010c5e1824911520ba416151a8e0c43f242922269108660800b001400091c08f2f226c3cb47718ee222226accd5b1ab215d2911c66103aa48863de8866a43f18a402583f8a43b212c40951c1823247042a3521b90721ef644d87bca4330c4c52c5217888648563239204a42713dc55247c390de074c3bac7750f8502860c680a0a42309dc1398358a41f151c8e183e0a41b02bc0588aeaa41721ac904c87d1075481e04f80de834715d41a181a2881f0f342075205879a1042901c64d0caa0a328fbc3cd23ed48068dd8d40a3db0b5431386b30db11df63dc85c30efa215a3d7d1ed0f5d47fe34e8290a3fb12bc8fdc7790f6922ce42685c2905f22cc41751f98cea1aa28fbc655082147d632981f6a3e704040a651f18996172a8a9c59122a547be1bd91e8a3db22b442651eb84560a428f4c595033d479e2c98504a3cb0f3420a51e3879a195420a51cd830e47328f0c58f0996125a8efc37307754776271850aa3b732943ae8c7aa397061c8e5482b915a20aa3ccc87d0f3121d64478874a3b3163c24b51c1a3821e5a8ebc89b1019475632a81f6a3a721d4447880ea3a31e9442747798ef220ba3ebc8a10fad473e44f884e8eef1ddc41a51cd8b2e472e1ba81a0a393204c42587c0a38f0dcc8cc51c58a8e470e40691c1913620e28aac59722a946fe3f188970f4d1d1e38f8746a37b203444d8866a37706240c680dea37346b48dbc6750d2546d63f18897114546ce32586a8a36308ac14651af8bde17d435451ad8bc6179435451ab8f56229a8d4c0a30cfe46628d3c07d1d9d46961f9850ca34722ac44e51a186e60eda8cfc311233b0d3414a519b838e07241ac5199845609b28cbc7c51132202a8cac33f0529464e2318574a323018c046801101bd463e03580dea2ef0e048bb518da2f60eaa8c5c7790f1e03e28c4c7ff0f4b22843d24791a2f60ea23bdc77b0f2106de06e81b68207040c0da47e191421f828c3c3cf07a215d28c2c0bf03b209ba8c1c6bd0a0d4606157917f84560ddc1ac517d82fe162c0ca517b913e1ffa8bcc379033d45de15482f8a2eb162c3965173831204dc0da51718c4a0fea8b7c7bb22db22643e2516b916e0ea4403c77d100d21662d587388ec71d8c42c85e0916721fc4595169827605e28b3c189036d45962718506913f228444f516380c6037a8b0c7fd22bf22b43d7515d916a1ede42a87b6915722b4455515b86e20eda8acc5e110ca226442c5157915622b43fe5155830e03048a9c37b03411eae3bd87aaa2a305fc0568197229f03e48a6c7a511421e321d8c59f0b85067e0c3819e875f0ec419583aea29705fc2bf8361032945260c085a3070606aa8a3c4610929451618d8381075d450e33e83530ae9) (q (ReplayFast.packedGroup 6 0xc5c61b52eb8c8619ac3ac91aca5cf0e5c971c5b522cd4afe3af8092a5131d642e8525f8b220672928c58f0b9d48ee2b185068f33180c32e400d8f3200328d2c655082545de32384128f37057c3cd43bf8afe0efa8a8c63525c5450e0299288915b10a497348a18eae4942003c215000d225e1b59150912318d49a8488f8c064d2a1efc3c307bd220631a934290ff062499f47c580a61f1243ec36d257d218e391914290c30f2c9b3485f87964baa42ec1bb2475215625c925e90a7164c8d2419582fe06520d3c181034d06b60c081ac83af06ec0eb41d5837607520cbc17f032d06660bf8198832305fc0c8419382fe064a1edc3c307b50f761e183dc87c70f0c1f1484b862645da0d7c181035d06ae0c081aa835306040d441f1837a07c2203c3c5080d07ae0de81ea836f0e6c0db4809885e4d4a3f4c8090fd11ee640487b88f5b20243d6479390121e4a3fac8550fe9209e42a88528ff72154413476b8ff61daa3b9c7fb0ee51e1e3fd87868edf212c3b7483d909620f240ec84b1039209643f88248f9f21fc3e7478f90fe1e3a3f1c8970fc51fce45087f28fa722843e9409991420262411c8a110451fde45687f68fcb22b43f2484990fa22423e8c88f0fa11ab644086ac8bc3218c2f0484790c21782422c85f0bc1210642e85e08aaf21242ab483f908a155a3fbc83f0aad1fd642385568fe721042ab43398fee0ce23eac7f506711f4e3f9833884531f4c11447d18fa208a23b5c7d5045100363b5800c8ed31da4006476f8ede00323b9c77300194dc62fa8692a63f061c98f536f8c9a10329b6c59125414c162139304a5b70f3496d41e78386079a94dc7212535074e30781d29e8b00ec7a2525d83124972924c3cf2491499610a9264a3430e3c8d0524d8e3e493291fc3cb247d4dae324923ca2a7061c8a941078316041a35dc7210d751d1638f87448e931c7c3a4474b8e3e1d2a233c3cf08cd066e0c3819a833b061c0ce41e5838607920f0c1c303c1078e0e181e287ef0f2c1fb43fd87960ff233ec7230cf9104e1e684128577072415d44ed87a213b20efc1c303bd06ce0c481b2837306240dc41b1831206c28bac36f22e90fe61e583f887eb0f2c1fa51f580e247d2996c651265949661cc9258819b1c7c066521f8796487a9b4c4ef0a954d9e24583f8a6cb0d341a38308a6c7138c2925361825e00aa9afc42f268907be31a81bd268207ba138c60710264d4a135c26b067e09c29aec7010e314d6e2209204a6b349ec8e1854aa6af01a48f252e9885e4ba29aac65124094d4e01e92e8a6a30814941534f80d24d363269204a61b18849865181872a46023e6c7fb0f994d2e10d865ea62f082498b53498ab61492978c46309350f7e01c80b107bd4a0e0de928290274bc440953478b6e49029a2c03d0fd646f497452438b42490a9a1c209252a4d069408660a3eb071418291f4a67f0e6c0d847658eca2062974c3c30c0e4ba2421c3c510854cf613182a4a3c701d48f143e187860f8299dc1bd03dd4c5e0de8635262d4ce601781690105210e28a840683db06f40f648358aae20d444b8842a66f01bc8f253358c0e4cce317865e8cef19dc2ba52b18f0e4ac432f5331a5621e1a997c647082e4812996c3cd00e6148c209532b8b26141a994c64708230f3403484109137190c3354873913621ca993c61109f61b2a3e2c20705da1f1494a487b911e21ea992c2430c1a11cc98847f1915a1fc419c47ef8fde21f43c1532382d213e42a3479d8ff61e722ebc3c302d6175a91ac3c30bad47561e68647088e1042449c1c523a92036380830c8a1b071491a45098a12156c28645d789ee00f42a38839107a226c425880d11260f842eb86eca62b018498a53218e0214aa1fdc3cb07f54c7e2ca819ca63b15ac2b28524a6370d341454899867e0a2a3cdc03d09ee03fc1f0812d101622643cd531985de1bb298bc2eb03dd4c361e5804926194c5697e92f7252b06f494a5313901a13dc44d88390a954c46337868aa61f17c42f9802aa5ef4bdc40e530d89260fe2248c491090a15d2985c13f02f14c2633a86a9260f1bc42ff530580aa4bf2981c43f0cd5216e44d885b0bc107de0e281f68ee31dc4409488b9132222a980c1bd00a64a5631f9294a5ff1e943d8528584660d62377d28510191bae37785db0dd51e26019927a81331e2404c52fd878a18f42898406a5f7219432f52f9873e16ec0da486f90de1f3296ec7c525b9094e12f825306b14bde42587caa5eb2074978d2f10cb54bce2b28494a5e3212c43652efa4ea219293dc3c30c2213d41f0452d879a110493d452b8a56158c29651f780ea47da976c4e30a514bae35786250bfd4ba627b83e0a2e30f2c8b8486f8ff621bc32e52e7a5760154436878581060c3e4258784861b0c341a2830ea5cb010495652658376499296ec1bd25b94b8e0de82ed041207bc9408662a5c3004c007814ca5bf003c0a75289837a081c0f6928901054b7631a805d03dd10361e6840ca5b701bc20842e38df21bec0a842df85c60cf416f52d9830216841c5873722ba06aa96bc58d25ab16c42e551d580ea4752969c1390b7214a2968c5950a0d4b3e265869aa59b1784373885b11362232965c55f0ab20e643a4415582da05a47e9415182aa006c0a852398df648e2964d2c9259640c41099066a597085c10f9028a593) (ReplayFast.packedGroup 6 0x1be42db8748851f0a4c1a3828eaa8b0de40cd55438e9e1742aa0c4db0fed547e384951eaa7f04f40bc553d900e155aa9dc5b30eb254e61ce874aaa6f16448bc5535a2ae1cdaa46c223291954ce1c9875d2a2954c631381e2aa5f1b24169552daa0217442c784d0aa570e3c1ba95298ebe0eeaa93c297257d54962ad8528aa471644a90c75d2a35547e09f830aaa3b0e2c2d78738aa3716cc2e655198fc60b42a8bc62303c5525e1b594970d921eb445495028ff31fe439b551586e20eea8ffc0cf23fd544e1c783ba83c3188c0f055118df61d22a87c37528ed54361b89476aa171634a4d5509866e0b42a83c375077554161c48736aa071a242c38730aa0316cc3ac85cca4a7161c92954ff900e20a2a7ec6c9236953ee22e847aa9f316c42e754f783e64acaa7ac76f108d53ce35e9174a9e30e1439b54ef86d21b2439654ed85120c32a75c2af05b953a62b2849aa9cf1e4439654e582360c32a71d17b0e5d538628394df8ad6126a458c2f911621cda8dac369236a1cb2a6ec2f929b71f9c3d954d98c4a0fe2a6bc591033d53562d985caa9a7139c08354d183fa436aa67c393077553361c9875b23bd532e1b7858b299319fc39754a186e60a8ca5054c789c6149aa62c6bd05b9530e22e84b0a9834e3424d54bf80da00aaa5ec75f297713442e854b987261d6c1de54b7a3f612c29dcc64b277152d61c683b6a96716d48b954b187161cdca57d15d035952b6328840ca95716b4095840123fa06baa54c10d032946d68da82d2a94f0d1c13454a58fea22d2a51c6e50e6d52861c783bca93f1d7ca48549d8e9e024aa4dc5b10b995266a458476a92f0d942c080b3292b044c0cc5493993a52462c685cca91f46b444d548d83d20a323cfc79f02dd522e41287a8a9131b6c39b54878ff6229aa42c62703c1520e452882508f51e7e3d2879e9ed7046c36d830a9d4f3a9c7b582131efd52063bc84aea8ff18740f0547d8b22472aa3dc591034151e6039840ea8ef0e341dd54758f1e1ed201bc615006d51ce0b584f7007a47141f054718c3a50be02181e2811f4e14223813f011d4e162239384a607186c981527b807e50bc8e4927aa8df19040f6546d8b661d22a35c06f269951a601793390dde4ba262cc4fb18b1519e3bc883ea8cb18d433054638c6a1faaa30c02f08625002a2fc04703c551761d98358a8b710e433154478c52511aa2cc5b922cd1ace35982baa8af18a402593f4a8ab12e455c545380920fdaa28c6092575513e3048036a89b18a402583fca897027492453a7861e4e9aa24c0330105511e02583faa37b46f493b5445890215d2a21c43d10c150ee303943aa883185493b926d08d208d4956543f8c361124430543d80964fda430c04910c150ee1f092770b02136ca1cc47b286f209441f54358c2600daa10c61b284150be164942ea86701cc90a54318c2a49daa13c647284d50be30981d4a85b1124335542b88c219f2a14c2af06151fb63f68326a7f313dc9fc463b8c7607b2a13c44325b55096323866aa84701c49fb5421887e0fe2a0fc4230cbd00de01b823f24d9507601e82c703a9506e02e82eb2675506602194178c4e0792a04c03f083a50240ea53e1a7c2219aa0ac2af072a0c2aa09c5590a5150461bb9198a81f04cc083540d8086019c9fb540b8c3a078aa04c7bd10ce4aeaa03c65526b550162b185caa80700fc30a9401058e20543ba81d4a80313dc1f053ff8daa14229fec211085e4fe29fdc2c724ca1fb419453f98c2a49b48e483e09113222442e53f78c9218749fac1f703ca46040f153f38c5207929f8c045089602329f7c62903c54fb612d81e2a7d7057c40dc8430a2a1db63b6881a8ecb03fc04a8035078a1d9442141df8086077a9f4d26527cf182444453e58f7a219c32e53e380ce02229f0c7bd03a94f7e034844701194f7603491d4a7b70114226808ca7b30de49ebc597033d4f563048660a50318d494053d38c6a082c0f6449f80a6082c99c44998932157424f53d18c8201849e7d16d03d94f3643391d7097649a2421c05f10854f2e355927b0dda2124408500b8a2a402a9e4c38d07711f563ec87d4a78f0abc16c529b856e4a6a9e2c2330bfd4f0e36a86d307f94f061c883bca77f1b5428150098a2a40229dec46d24d1470e2a591c307b94eee1cc8358a06b40d47cc539da5fa144c9ce53b9a35e1c2a9a8c6030cb540d69a890351f314c5e02e9316a06b01a481784a523ca193481a53b790ce196a9dac04101114c4e9898808a76719348f253b18b1a1412940d28126e94ebe8eb88670cc54eb61cf93ab8b76459a9d4c58f09294e9e4368662a74b1814330536780724d9a62cc61107c12d6e5ad8b75024231625adc12502462d6a9d1c0450c360fe29d0c375033d4e7e1c881b0a73b206c9048548a7370ac4083539980ce02329cbc1c50c9e07dc0159395856a041a9c9c59703394e462c9938f8a0a15ac24b538d8aca172a332c3f907ee189428346638cca1754331538b8b6a06ca9c4c8650cb54d469a8902ea70f01a4207538580d245da9c1c6490cd54e062dd81b8a6ff118c050537d9bde37c42ba519f872a467a9bdc76f0f954de630b866aa5034a049b95377813a1214924537580b218d40f653738c0e197a9b3c46f24d14d4e38e86af0e354d46251902ca6971814332534380b2454299fcc5b154e))) (q (ReplayFast.packedGroup 6 0x56dc16e825d28fd34965578417083657546734cef99de371a68bcaaf199d33be5578d1719de383c7244cef99be56c46774d17955e380ca8b804704f2333c6a98d1701c23492adec4690d2d345e10f80e11a2d380e7018cef19ae082466f4d539aa6087c6a255b984ba1a5aadbcddf19a6335c0fd8cde9be737ccadc8ceea64f372c72747718ee24c9aac1c27b2b79380eadb95e29bbf380c10982071bbd380e70181fd1bcd392672482171bcd383e10f95829be7579470781fd1be5579610582171bbd578e724820b1c0556f62558cf4ab73335c0ff8cd2ab6f087c1038e0eab63085410f8cd2ab0733bc1098df2a46b04fc0ba4dcb895635126c6c62304ca078a6b2d5b12b6e12ac7404aafab0657945578065031606246c681c523ea192413d95b91bae07dc9bc8dcb1b6618dc1728417088e57746dc814f0a26056491a8d649b1b578c6d24aafabca3634af18da5038a019c32495b926f2111c0ba8aaeab07578c6d280671b521f0cac195bcabc736b410081fb2bc5579e228808cabcb36b46e182150436578e6d095df1b515786247929cab070994ac155df8086545aaeec5690ade576e2238524abb3141436c55d78ad215842e555d58c2e5092557c5690ade046c29385610a0a2abc6dc55d3831606342fb85f900552abe6b28aaf1b65545e12e9516955f145427b815f155d1bbe3779338aba30ffc22b53038c8e4c0a8b7d16f24d9573e024848b253957361a98341030e063406280c9008e09a2ae5c041011957260c5818d038a01d401555c78b5e06b2ae2c6030416197aae1c58b06de1cbaae0d161075556de25284a31ce956c62b985690ac215bc6a88d590942353208cd331111d00360068118a5d31be42924d038f8636a468580e301da34ec0318cce8f871f0c68195b71af24ba201bc03f0c2a570401b556d9bee12ac69e4d798c4201142258d78a5d34ba48dd83492ad94ba668195c3005a56c46d495c51a1636cc6b292e9289d57160218da0ab8756c46d4818d031600ac4b2821b1b5956c66e195b71a061f0c1a983410c2e113c33585ed1a26010cad855c1a39249da9f3d3e7289d560e0219582ab7f19249bc55bd9b4208346d655bb888251aaadcc18b031a0f2c022802aab6f36f46d480f11a1556d630b91b6ab6746ec6ac55b184ce1a4aad7c3a50b822ee2ad6c2191c0534be2ea81ec9a3f08647244d1ba6d60a32682cd1b1a3e34bc68280552b5713dc3b655a9841e08646f355a786a60d2414655a586820d3c16e947eab47185c34955a18c861aa2681cccf1b5206340c480df1a05567e2898a22ab3b13d44a9559b8862109c72b559989563522681c0e701da340aa27c211289d565e02a8406ab2b19d494555938c4235e2ac8c6070c1238840258de2ab1718c4330530f83b2099a6bcc48907f134a6103816d0105344e0c5818d261d343e2f68698997b38942508e2897ff0bb45ce47c38f8636a247acae3015e2ffa3e1cdc711ea0d041a9826d0ae615842b78d292b1632f46878045093a14146898d791bea1f0c0788e5a8f87113c2228e5f0f86395a6bcc24308e6301c27b80e31a4746ec69a4d138ade158402285050ae6127465e82431a4611cc60384f71a264d346bc4d23808a36ca3e1c60f042218cc21287c29a2715cc2b083d3083612745ff4d0fab16333a65ec02d0ae6158465e80450086127468d8d131a1e3414ac88d252b26348c6828d1b0ac215bc28284f7180d564e6828d1b0ac215bc22792171a3e141420d84f719295646108885d25d31f0490e92e8ab1f107495d558d882e198aac5c0ed1a1538266a682891c11562621384371cd955fe23484d0a5fb1b3c16e487790ee487493b4e2f841a337a6facdf5009601146694df599c6010c6f54d2986a60d248dd82909a27344c97e8d289a2708fc1218df492ef071414648f586820d4c1368573031615840c688f51c5e344c4bb8de3048a55fc24d849d079600ac0e28dff0be617ac4a181ff285a38aaabfcde3048a062c0c6957f08e211cc7148e21079600ac0e285eb1bfe0fe42258cdb03fa250a4bbcd131c5e0d041a9826d0ae6062c0c38561031a070c912802b093a38842398977015a2412ac1c18b031a560a47ac34106a609b447a9587a37656161a983490515560e0f181c30bd200aaac0c383075555fe0c5818d12e625dc0154d239a4611c42368d1a9a47348c2398e5aaafb4f3c3dd48f58ae6062c2b0818d038a00ac1e585e9093a55f469488f503c637d247ac187047e25dc05788f4aafb55f41208986aafb17a4abe8243130d55f60f18d0ea5fb0904687476d8a261db497e557b8caa01d4a2b55798166065aabbc3d1079a149aabac6210c3e140aab9c7570afa463439755718b721c040a5852890031f9c400556f8e4619ec2ba556d838e0714145556b8afe52a2ab4c143029200aaab3c5a102fe15fc3f9556589c614128acc3cb079e1252343c29b00fa03f2341c6870d064562ab1c3970b72052c0da556188b6114c32391e4aabf15fcaa5555d872e04dc0d8555b8b7204e40d955598b7204e40da55578982167caaac57f2a96554e8e885c2aaa303e4aa7c79310ad0cb605e81a0849f15ac2b285288497093c196824aaa9b1b6c08d92d8aa970dac0568196a22b16842d18b72887344547898439222545668ac865eaa93187c34985f58bea1b62aa3c39d0527) (q (ReplayFast.packedGroup 6 0x9946f18615111349dc8e4926c82fb1124ac9402d801e1f0c024802d1c4210c400787c3005a35b40238de3009238842eb94031c3900b600787c3008e012401685d702fa222465e8cc519be01549938ce719ea1e14ab64cf5ab323992673cd85095634d23c2c78102ce1e143e04cdf81ce3532662c00f0f86062494c4cbd801e1f0c024959a9113056c00787c31b8e185c33a8691017e1a4a0bec15b001e485c0be44a782d2484a0bec17d001e1f0c02380490bae03cc25347818c2a5072253ce5b1afa40bca018e4482fb003c997815b82b610ec0ad8d031b8e105c9868cc482b7370c6818dc7030e06340ad84a70f0200b4019803119c605f40658cf519cd1e06253815b1a06222466f87812b0e0f34ae48289009233e23c0cd0302b622241e685d7197a572402480470f0132f6681815b094e222466f8dc703160634682922519ea40bc7148e0d0c1232f2682d1bb19f338840738d4899eb1884a214cdf9b8e338c007929c9113056c1a983491112337c677c06f0515337e4449586997b014c4484889894e056c68180751b52039c6918cbd00ea175c07388890c5e4d1265ec3cd2b92011c1448cbd19be38a4675c0e71aa1337e2eb8dc7030e123c064823519be013ca344cdfa7f234f265ecd6d01ce34d2444c5730ad215842b795b28f0337ac6ba86091cca18bc32f88670f7a499471e44a7894e003c07980e9240112a63039464894f129c68184a91b8e061c0c680f3018632f48e48cde89534a7468144a79a06371c079888882fb33046f5415b9a0601e46e384a702fa056c0168033006212a425a87811033124c6d94781830e063406582650f0237aa254cceb1b8d056e2eb8dc7030e06340ad80f3018a57840618819046a099440a84a9205d20662348cdb19c51e0622c930c82b7371c2eb800f0f0233bc234815b23ae336c0798ce28f03011c00785d7046a056c3de885d1b41056e67a818b03121e0440c808301ce05646dc8633080e143c8dd814f1a6a056c69b4cf580aa014c0278e0899df061c064417d82fa389266fc469091e124c71492691c4132f62eb8dc7046a099442e8de29113061c0c68cde82fb01546e38187031a337c2eb8dc7030e06340be80c52bc2030c23484931c5208d41328e2124d2378c40a84a98eea21720bec6330146175c0be81870092011cac88e211bc612a4064823510ba1eec3e09275243a101c93b845d0b4a12eca1d44a98092388431985d71b8e123c71493cd26e5129e6818dc7095238947198055111200b425348899c66578465e44a78c66028c2eb8dc702fa061c02480471c42378c2508e29091e032411a885d0f761f0493a921d094d12a66e385730ad215842b780e701e633bc2548d591d02578400791ba895318cc2eb8dc7030e12a4671929d019200b40248047046a37ac3048888895318cc02a80a30bae05f4019933510ce21948eb9275094f101c25484a7287533be2eb8dc7030e39d4736848f2bc2573c064802d008e395c11a8def266a488442e4ceb99c64a72673c265205d338e24784931cb5337e0168033006238846f1849304ca032a66dc60724ed335e1a9828a99a710f45414cc58862397a541c489243d175e6e385d71506345c662821f043a3872662cd1f1c552a0e30b8a83038633043e1801f19a619149848aaf199e331471982191c9d33165578a831982333c3e18cc500ea336c03684ab19ad336e71282191c81335e6a282191a81334e6698aaf199e19246624cd38c2e2a0c66087c3001e079400f8aaf199e070c1a98349069e15bc662806d052219d42ff86cf0d75331666295ad1bfd331610182071c3933060238d8c95072abc5418cdb1c5e334a541ca832b52378a541c213041e38722ebcdc719de2a0c2eb8ddf19821a742eb8cc4999317b43494cc5aa2e003c1a9834923760a52660c5d7155e3304adb86750c2e09743494cc18bae2a0c70a82071c9d175e54185730ac256fc2eb827b198a33041e6843f0886572472782131bee011c24b95b8998b09ec2eb8a830e1e331412e95a49983175c13d8a83198a56fc20b82790ae615a42b0856f19fa09ec6ac8e751d2a36147328e4f009e05b4ad545d799ae1924adf841704f22a0c0c5856906920d3c2b781891982545c12e804719fa003c0fb95b924e25694221870f0a4a0c2c0a781591a0a03846a28d5f1a9a352469a86370a26175a660d5bf04f215cc2b485610ade330469e8cc91a7a110c252902e998356fc13c8a83042633042218d45094a3912660ca83042609e46604cd795061924172827b03ee003ca8b8cc50ad215bc44982790ae6158466082131a7a3326255937c998b37dc1098e4e9983372c7204a8399ae56fc5578279198215a42b78a83199201c48fa827b19ea33142928443094a33aa662ccc10c9247946624a83955e335c13c8cc115060b9466f4a8399ae2abc5414cdf91263316ac18ce6952313d461f4a8399be059408d8341069215841a7856f198a05dc548830b0e1e33e428382dd09f20b2c5414a91823615a42b7889319ce149c28a8a9099af2abc1a48561069e15bc66b8ce3199233140af8cdf2b6e0c1c0bb81fb05d6545c67e8df50a0a13dc5474ce3955e338cadb8cfd8096545a671caaf198a338c6928d532b6e545c007870f19be335c0c58349069e06241848cfd02ae0bb431f850f0bad354e5578341069e) (ReplayFast.packedGroup 6 0xc241769596ab8b4604af189bd12ba24cc18c80d91f3d566638f839d28d21a943538da9209a4604af1944b937a0c644ae529d863243da16ac59905aa1a3c36bc1db0cd21b4c94e42d58d4a1a9c1ce871f05aa09ec36b867f1462578c9a1c5d717b51b5e1ce871f0e8215a46e38ddb0e921c9436b95e4a6270ddc943c59726250b561ce871f05aa19fc01687419462578a16ac39d0e3e51a4115837704d2415c6d4905f0e4a45fc16a905a8b331a94353839d0e3e166439e87410d22374630f86170e311d061bb95c5146209fc13d87410e2619a4af1856f069e1aec94382da8e83105c3a095e31b871b4c38c47419b5a369469d8dc32686375a2ccc4d30d4a572413d85990d22097430b8ca517b612ecacc45999462166433486a50d4e0e7438f95e30ad2371c6ed87490e4a1b5e3878dd08b335724518827b0d4a1a9c1158377073a1c7cae795e522fe578c15982b103b609bc36b944b0b3257a43a086d30e2957a61ce871f0e9215d437c84ecabcb36b46d28dc304122f6aaf1c37722fe466c15985feab9f28c4ae755e18ab2067aae7c3770d4e0e7438f818723361a948bf82b30bfe57360ed86d305bd572635286a7073a1c7cae286910c3e185c38e55c584560ddca0882692b9a070c0ed917f056656ce51885feab63164c1f293270a0556b61b6858b261246ac39755ab8b2e0682ad4c7a52611569e9ab800f008a479422c477b8ef62012ad2c28d2b0e0a42acdc23105295666846902f03fe41129e2d19b278a0d62acbc0d916c5564e1c1838116c55646023940aab130e0c9f7558780da07daac2d189075d560e14e887caaf3498c7aa905301ca3e72ab9c0ef1ea947ae1ce91eaaadb0acc1ac551f8256069a36bc3eb0dae18aa90bd21705c108be1ac919b045e17faa84d5c124ad540e8b083a6a9f701241fe54ef8042054aa62c4d3212952fe03188aca6af116c9ab8450a9630a9482f54ab81b216b40d654a9853a3072a51c5bb073e1d32a37c6a70bfd51a614f8bdaa8c702c4a2bc4bb29f550ee05880f8a86308bca15542d8e3a1c5c3348d1ea83f1af4948541d900e0eaaa0dd1750d7a1422a04c5a9035950061c181aca7fb1a94a1553f98b364fbe06c81ac90fb0d8c929887d11520ccc40383aca7db0e5c1ac53d3823605d29d1c22f0cf94e0602393eca6eb0de48f4532f825616a40d553278ad61252989c0c103414c262c5954aa60f383c0f1804308b54a761f3862aa5230f94284528186f20b7c66081a0a4d317fc37a81f50611485e1a6826e8ff71afc42d46ff845609ba37ac6f50dfe17fa3edc7fb0fb5484e0588686a41f0e1ca5542fd883a0bf267cc43b19f14806227938299af190466b44a78862129a8e4c6352b8946ee1b195729a53014c69451a5807e4ff28cbc61528113a56319941e9d0310b49404e75885e4c4a736c6d529d539962ca8d409cbf18bc9a84e5b8c0a562a72bc3992a3d393e2d794b09c930de416e4e4586ce52a2720c20928c5127e21d849e9c7b186ca164185807a500204cc185013108a60df82288ed706fc3b547d1837e1f426f7c36b1bdd377e2d78dde9b430e246d04d3586de34d2677c06919dd38ce01f94309c5f0184a374e2b8b0653ba3c4c4310f11316601e8c589c530db4a814e25840a4dd2710c39125c506de0c481b69c3b0dd48f44e15879a5722707c04b27dd383622693a29c1301d48d241e78096079a6fbc38b22be22ac6fb4dff872255626fbc5af1bbe06ac36d811b0a5137d6a8482469bdf1624abc4deb8b6a17326f1d21f261a099a6efc38b0e6d372e44f94c522e936e62c1810f06de06526d0c5a7294536362d983990e9136161af829d074d35f62c2954a9aeb16bc8af88ab03560bbc39b4d238b12348a6b6c37b29ad35961cb82af026e357e37d830a9ab30c641d74095835a51d407d400d812a00d40064d538b52048c0d54d51a41e1cda6a6c5bb073e1d226a4c45d0b02155a6a2c5590ac6350636a85069a7b04dc1cb83069a6f0a34148809b297d34d62c581969a4b144c7cb4d23815e065a68fc6f7260d22b61cf938085fb00cc30388ad0c66181c95d803310ce21948eb927507c214ccacb42fb85fa0cc417d46a38cde1a8a68bc5ad23fa06a2682c05327a533e630388130f1133be22295ca99d711349944cdf807e18541f04cd790864bdca0d4cbd80ce194ca2b47c38c9a1aa20f7c5bd0ec1056e17581ee805b00b40ad8cce82fb36cc20d8db882b7337c2eb8dc7030e0634677841719d61f0caf0929d0186335c2348493046a32f48dd817d1112056a67ac06700c60a2a677ccdf19d60232444c615111133ae03380632b09339e0ab817499bf003c02087c299af061c0c682650185222601f8888997b378c710803f197920661d289e282fb396c0758d4882b740bc0758d3c819700fc30a926c805b371c01680cb1032056cacd817d2b11032e40c80cb1b71206640c91bb06920f3401695c919ad20661e6802d06a60d24ae48cee8197340c66f80311b42371c0168cdf0066061c0c682651032032a66fc02d1b8e340caf08cdf1a060ffcad38d650312338e036929899bf340c6d48dc702b6185c33a86910d26123c1328cdf1b8e123c671828901e633aa671cdc7091e11a402a85d701e63834671946f232e50c266fc0f3205d331600f9290997b175c6e38187031a03140618469046a)))) (q (q (ReplayFast.packedGroup 6 0x37748c04405a8d20af40038377080a4a1c38f818723020d8ca74959327fa0eb2a74c3770e3e0e740c3919b27de16ecaa29167017628c42f253fd8ffe200c44f878f2b9a135c1b18c9917b631bc65280a7063202042c384c5268e03f439783f9222711cc8894405a8d21012564d1ab1a6910162028383159235945c54ac9870231ba202c39d06ee0d8c1d687fd0ffe457c20282af1cae35946e58b29159216a40d586fb02360c2a202c363075a1ffc2028b2f248b227c3d2858b1a6a1cbc051867f282110161b183ad0ffe227c3d287fd22be0af4003840509bf0d8c26f83772b9a0b7416f81c90566096c12e92450d4e1a94ad9524586c634ec9fe8b8b248a4cbc65953fd84564ff4a7486f72bd553a692084d50e831564a744405873a1c7c0c495cd080a1a9c3528740880b1c7c1bb839d0312466c518840490f30d8c43c83ac9b5336a48c055f58aee45e2af9c37703b61b4c16d53f986f24f64aa2819f0ab215dc39686bd1c920b7c1a293f88ef71dec07d542d913a22a46ba941ca6c304d49b048798b160ddc11a87ff285a1e9444f8d351a4645d439780970c1621e2af8c063011957be3ff87a52bdb30749848b2eabd70ddcae692fd08c957a625f8c98a5fb0acc97e53ab819e4eaa8c5d18b0f6957962d6812b2b9f569c20085550a3557265a593091591571609794d2ab4f12fc20084aeab3345840d5558982f605d4032808caa63138c96854f5814648c2a31c58b0e5d21e6338876b10f21a2aa16c7ff0ffa05fc6e582a70fe14fe68b3804725594fbe0c582b122fd4d5e2c5836f25020652202c189073e1c7c8bf82b1045616ec06694a30e1a4d1c2f284050371179606e85e4a68f076416f5343a4a6521c3395281a35645d2922cafd1a46317a8e9c1d9253d1536355854ca0b316ec8b94d17a3a61a2a374cb7b0b5a1ba262cd18907592fbe8b083ac94570de472481a105b202f4a98486385be1dc670785088dd356245bd46d7ab122d2a35dd161035919ce2c3868928c515ce26d8d4885af009406f4283aad206d2053c6bd0daa1cb42c18cac800f0a0c65c8c49014e15cc00385730e9e029c37d86f70e1a0e7416b466d869a0cfc1a993c48c27037c14a45e581b600aa16bd4a906c630746378381075a1ffc3d29309165e0a94ad2834d1c9106ee0da810302a5001e3a78d3b29520e741b1871f2482528c2b185690b3628c49f7841705ca0abc185830900e207140fa91e5054a001c27081bb0cd21c620ddd3c50bfe0cfc336829101be416c82c905d20a2004431b86ab078a078c3749027111a06ec309885a800f1b4c3678713278a0b5c7e89055209a416482e902720a205ac003939c8ae7029c51886730bd617942b942e385c62ae46598c6f08ea04947fe4673873a1d1c37b9239019a54e416a95930b3615942ac8363183a11946d682330cfa1ec433f87a5113e4c245978d45250232b435e85830e61138615986ba850732e462484e10e7a0a0c2ebc6691b8515363b88c58850732e462484e10e7a1a94353846505661b3c35d856f014e3074a5482a517b60a0c637831920990a0e39e874f073a0d8c38f830905060d641bc8b2f26121e943ff83ad075e0e0c1928b8b1aca2ae2270c39d05aa1a9435384650cd21b4c38e448d97de0c6c53a447595720c6c6374465946228b42ff4403a952329443e8c1c85ab0acc3679244814f0b54053837708061194246868f0d1a1d3c1b1871f08ea1bdca3492410ad2166c8c093ee891b1a3c3468d3b073a1c7c0c485bb2946466c38886f71a3e0f2c8c3848d26ad119636b83630806119411593fd0e3e4c4ca34874f08ea199c37b92410ad24604ac983ad0ffe227c38c84df8d7a1b5439691750b062c8a23aca31073a1c7c23a92410e1a0ddc1ce871f2bc6347c1a781c305b511d62b4874088cb08ac9fe8377073a1c7c0c494a32336175a201c377073a1c7ca9c87470ad2466c51884030d1a1a3c68f4403aa7228c41bb839d0e3e15a48cd874704564ff44318d1e814f0b5423280a70bc6188430b8d3b09a64d5a053c2d508ca1a4433685ed080611d433f93431a761d3c1b1871f2302564c053854d0e5e22a440394690759029eac98363014d11d6115839d0e3e0624a5191810e1a0b7c12e95a4880b47d414a44038cfe0e741b1871f2a7203342b4859b0b6e46048bf9593054e32945c580a708ba036425d8181035a1ec43da87d30ef219cc25840a7945e28ac6528c6f171632cc22e80d90b0e12ec0958181035a345c3d88403080a208c44f87f328ae11d439884e109be00e4053861129e91196ae684649a771be49a348638bca17ac2f485738da650b2232c2d506ee34ec232856f069e15842b4857310c649043868a3105b6070c68f44659a761d3c38f839d28d208ac1bb8363230245fc8cd8a3105621194ac983ad0ffa457c5c595991a3e4fe49205599845617b433e856b0aba159492084d30e221be438693572b4e141c1fe4465873a528c38886f70df2347c33e846509a6569c01580dd275534eea9c85691a754fbeac983ad0ffa457c6d6d3ef171534ee1bb839d0e3e466c11595390e8e159433e85d79462347a2ccc2b100550b561ce871f0d4e1a942cc82d50e7a1cfc6d6867f0d1e1d040c485d7005a09fc69d80d9167936b636b871f073a1a94353959904fe09ec8b395c5069e36b46d28d3b1bae) (q (ReplayFast.packedGroup 6 0x12eca1d569f81464732125c0b10d12092ab4ec38507595a6e1c2875307595a6618d83a6ad2f01ac0a656958eb607aab49c063011158ce1c99632ad2316e40dc568f87265a363ad9514a2f745ec1d6568b8ec21d9c82f5689a2f645d2b43c39122cd5a162c98494980301fc60056838b72052c0dc5681814e3072b3fc7a32bd94a0694093089e1b1eb4786567d815a58bab3dcef31dc2085477d56798ada157c28256778f521f6412551bd88e646f2b3ac7d9048d59ceb148ed1207e082c833566d8f1e03f2b1ec6432c7953468c483aaa8d30e1c9d550bb8b0a59b2857d46919113b8e77190bb29a23c22771cee30416085c8575671870e0252434c87510d159be2c283612cdb043c0ca566b83fe40fab34c4031911599e09d94f6a94f529c1dc4ee39dc607fc778566587fa5134024826696270ddc0ec8b12acc70e441dd5661965e043c656565f81c23d5ab2ec5b9029206e2b2dc565016a0282b2cc36f1a45595e10c821d0406439277ac2011de959560918ebe9f630dbc8be4f8f9f620bbc7c744e189d21bcc36784e0aca7192438d5489871616bca44951caca3412c176906e814f029c8d08c88ac9f0364b17524586de4912b11c2af060d52fe03294be9e23028cb114f0d91521cc2785cf0d1e221c94785564d836a01ac8b3564b86ee592605d819aac8f4ed40cd4fb7913a22ac6d04f3b8ac606d2692cd251f253aae7558f3b01de3edab22d64319c2086c678564399ba387c10f8e2c9d433aac75080e51e0d5906032814cac7f387c700820719b958f6322874cac771e9469a5639915e3682b1bd2e12c6b019404456338eb60eeab18c4ed0ae958be69a914d01e958b62d4838b1b4204aca44562bac56084c1039024ac573b340fd8ecaac5358a410482071db158a6823821f1d991e7e1b7879f22f9589e3f287a2ac4b085481256238f5634d2b10c2af2c0f1bec184531380ca054a589c04104cd256e1c883b691bb0a44145864f11b7019c0fb47cf882e1982053c3a1014d10e61ce960683d71bec6a640a783d6061c20182bd014e1d4c3b380070e3e32648c084d508ea2c4a053c1eb030e100c053847511ba2bf446d832512b5029e053873304431d8483740a783d6061c2019469014e22a44038221075d029e20181eb030e029c110c47511ba460457e871f1465029e20181eb057a001ca348363075e200c3e7809117b62ae4053807d1e3a0b7c7808c9906ee072c12d82212b2e4c4c75b8659289a32b426b84fb0871469e55c91a717b5587e1cd917eac370a7c82648dd91ba0c944ae560f8e02052c18555f382420be2acbc595034153862d79256a713161c238872ea50f1b7c3718763271136a625f80fa83d751a40f54b13897e419257ec2af2be64604390960e95270e0418d83aa83d707ac39987670ec24a1c20181eb0e661d9c3b0847520dd137e2c994e085c703642d6809483d7137c3a784030ece1c7c1ce93ef03d6460437d85690e9107ae3a7839d08ea07ac82682e30e921d1c83685b704fe09ec0a88f9f207e3ff4179959685c71be417144df99721c7c1ce84df055e46046d485690df6490413d830889bf1c7c1ce93ef08060af40f595932c361ff43ff915f000e137c5248b1315fa01fc0488ed089bf0d8c44f87a5248a564c15e800709bd07ae1ce85bb036e06d48b381530a1e34ec37c828904fe417481e904d05da1bac31f8a93112a0c943e681eaac3b0ac416c561b875e0eb41b08afd94920c6c57e561986c61cb2b0bc0911dbd5856384874cac271b6c6ef56118b561cdab07c2af23020e543919268ac1b04e40ba560b8daa0b7ab04c64b0e15581e35386a52bc5581662c8d22ac034bfc69153fd815a3d529fcc65305194eae97f94aaa53b194ca514d65815e453a515c34704dd1ba61b08d228daf0124282440580c601ac0b944039aca061c1bc86d7055e392416c862708060e54157874f0ece0b54518871f24721a9c9e244039aca1b5c20282af0806165c51546d79aca1014a5483630dd21d4c1c283ad0ffa1ffc8af889f06c64fe436b46e9880a52a415e800718de326426a84bf054a4a745ed46d78dae494c9ec86e89acb1014a54836327560abc6b29601070a4ff41d64d65a75610143b395ed1aca1e8c5c59603a2be53a2b00d3ab080a52a4aff8b8b1aca32e2affc363070657aa9d5c40529520d8c9d58753070a57fa9d5c40529520af400396010ece57b460e8b2f18de32641ce87a30b160e048af84bf2956225c9d58b8aac031014a54836318de0e04affd5ef075957f6a0e88b6abf7224c29555f9827a102c29555f7853a57ae1d695c98ffa56ce8af94aa8daf2d2c2d686d6a9d30e0ca555489a2ba06aa9fec3950ffa1ffc8af88ab0f4a4ff4ae485af1ed7377c7b581aaa7fb1ff445593fc9c77156c2b5849c9b5b1e9414e89bb8ffe0eb2202c405057a1d4c0038c990ece12fc26a8dad18de26ec5ed4dad8e3e36f48c049bb8632419243cc1c90b31101620287330ec2376c43c946906ee26ec157918105b215b42af85670ae238ec12d81a293770e141b183ad146226ec5c583850ffa457c2d78dac93772f6ca44906f063226ea43cd469080a0e1443c8b2ea85b0e14a16548986ee0e6caa2819f016a02ec2ac855f036e4fbc01551ffaa3a47fcae34da99b5636a29fec395026e0c2c2d59488880b101465c52879bb6) (ReplayFast.packedGroup 6 0x12c2ad5c1132b555c3602080c4ae170494952430b856a0c2a9bdc3c526f5450e213864122855c262698f5cae0f03645b75705819a09fc9d656838b12515ab0ac3992c291f5632385fe85830e5cb414247858e0b043ea8246857f0d9415f5703a2c24cba9bdc06126f638bab80c3990df65bfe3ad8748adfb1af48b256db86de5b6ab7dc3811b095be61428358adef0c8483742bf8f461ea43f887d9066e0afc12352a587121b949528da0adeb0e2ca5556f383e60a2ab78c61d03c94d961399364addf4c243d487d90f46457c056836f2ddd5bb606c96ed18395bbe123833329562e2ab76d3090f46457c3c98cb8add74bfc3c956e9a2be22ac7b5834d23fd5b9e11591a9115e1ec48ff56e58c3a09aab71c6bd0e2d5b6e3d2889f22fa0b2c8ba48019002212aa97c1132a5d5b3e36886cd17195a2e3249586900320041d35681859a45d2b3fc6d10e3959de1b3858502260652a7ec58b022653f2b35c381075546a61b7858b0f4a227c8d451ff871647fa997c387265d46a669a91a90e5d59a609782baabff191438555c786d2571c98455ef815a59dc98455e980964fcaae3c10d29b71e9c3f182ce98a704ac2d482f929b606aa614d5c718520c7c62955c7862a0c6461655aba37e0b4aa43c01300360222a37c00718914ff636885fe9e1b162c1b78f0d1a69469e011801501894516b35906699c7159424b4c8b87a20f2c2814c5f808e0b62600c0e91d9d2e36352946e849b0d7c1264b638522338c1464b078032003c0634aa9804a005c0614a498b5e0e2c0d5487d80824e623c9c38b2b8d069e1cd887c814f164c24e856b0a15001e0d380a7057a1e4c55494a914921ccc9d68c01000e135458395e920a52c1e1cd82792c412926053879314912aa63c981a70736062405382bd160e1ccc38f85bb275a06dc0da94a92cd25a045c683791802001c5b18aa904ea09fc1ac8d3b0562054a600c79319112e363c98b070e66069cb3480a729524eb415e8c89000e2d8c55c8c6f2bde45125b1c74f2d9e09fc0664b078f261d843b3906f2cd211d2554c7931552413414e9343160d2aa69a18b0715520c6c9ec8c5e95534f645544b07a7b231e2246c37909192aee38682dc8f270dc40d3839b0f260abc5168189250a28c4b5f82dc8f270dc40d3839b07761d6c3c9487dac8e03743cfc06503611e4e3cf887d2d022ae49ec87928f3f21f41b881a707360edc14b8bdb157201f43cf487d86e2069c1cd83bb0e9e029caac887d153f45e49ec95450ab229d68b38a55a5ca05ea43ec0a718de32e46598da1115659fa201d5c9074d069e53a8403034e295405394a9072a0abc152904d0df6588418581f315762a7c43e8b8a953f0de4b2391a690fb57fc5fc8a9f10fa2ee255dc74f157249640a780131fa202240b38ece94eb100cb344a558806029c524c2a52d1521f603e94a9209a3b3c1928ea127fa2c1a201c371034e0e541dd82af014e12343ad8402891b517caa2440386e2069c1ca83bb0e9e0abc0538b8b19723dacb3f41a798de2e2c5248379091a029c20194a914aa069c53a874f191221f49eb8ca494eb0e7423a8ab902423ff41498150949312342018a5514922e2a246ca550806069c39980a7057a2fe4003848c94930e1cb5a87b122be1e943fe930914922c1c18d8d84891b123453a8b4b180204847688ffd25c249aa52ac4032cd111e623c948724a5100eb4781a78806069c55d8b63171a2dbc52a87530636088255dc1a708061d843b3906f18de029c24694a92b56322c18d8abaab570e1c1b68d750ffa5a6c644546987564584a70447588ea314c54f831d1771069e637840306e20e3c1db9469052e2ae4ad581a68807029ca3493d92db6100c5fc8c790d121d843b3869721455b6ea34954506f20e3ca8a83b70e9e0a5c65c8b8b02ea046c1c585af03561ed43db878f116a5474051817b00f25b6aa34c0a728d15a2ea54968aab3717c4325959b00555b8667d872519e51e4e5ed879319495b7e13d9238adbb1a2465256db81fa129407a56d988121162b48c231016e4dfa3c9c0b10ce612ec41487930d0d598611d872aac5f1e3c343479f814e30746378b2f15721e7c056811b024a58bc65980cf2d211e7e0538c6f165e2ae45ed831d0f3e5984431c6d510c556ae55c807d17b5069e5c58387024216b406c9671034e12ec05195ab194951a65c5946918dd5b5e30e861905bd51a660e9469165d30066008a74a95352a4b65d6cb17f15b5634e80cf051d069e07a9475034d5b4e27196d187ca479aa7bc14729ed5b3e26a84752bd243dab66c61f0d255b2e14d8bb8ad9357f439c4977838e25daa57d51d071616bca5756c785b25a8c0f156c580c64a62b61c6230d255b06372873aad7f0abc36986cf24d14a163919284ad7b138cb5dc59307ca140aa34d46926115ae60a3814100555adeb56807105155ad61c394aa85e30e242d78ddf05e206aaab6c7212ad95ace02382dead632f6cb57c29b18395ab6148828b0c9e07da911c59324453aae00880889d434ed4020801901850ab67508eab01c203a47bb418383060ab43f856aba97e022a196c59706f20cb2b54c4eb0ae912362468bf8ad4f0d7c1d6560f872e583ab52c6d52a61517eb51945f05b13dae2d7838b22be22ac7b5551187325442b51c2d90c4e0b72b50c79301f94fb615793eca877))) (q (ReplayFast.packedGroup 6 0x3e767d28f3901de3aa2600cf9d1802414a85fc0432be142d638f82af27753ba677490bf216a07fc10b967aa17f3ba410f82092cf542d6772820b21613ba677490b503f6084cb3d50b5a1ca07f478c4ee9a17e42d41038ee8a42f0ddc0249216addf5b9c7ae80ed1dad5b9e07880f31d3d55ce82995731d9d436eb7390d321b6087c77856e7adce3c241048f00adcf082c10390f8acbf04e4293562380d601b4b114b35853a2cd2b17c1fb204d16668cd859906b145ee1b1917b2c3158a644f9252abe7168c1c195d98b861ebc0d654ef96760a6c5a254dd840a38baa67cf0102d23faa3bdc77b075d52e600c94eea8df59dc97f932ea7fb1b349fe546386761d22a0ccbdb06462ae29e0c36f0f4a227c69a946301465cda857d1a30e5d0c0600383008beb187c201c5f50d210c0618081f1215e2f6c6448b8b08063122957c13b03e60c3275ed2c7033520061c395f28f0b1654ab246b780661e1223ac06b029d0f061ba94b883e307c41e08375299d0c061e0871f03e216ec518839f036a4eb40c3847506020de4aa2919b01364d84020817a860307c41e0871f1a9a03341cf93ad0b761adc9e081b506023af41ad81eb02361b6c85788009d7b061cb7c4475878207ac0f886b7278242bc23a904c9d570e7c0f5829302a51adeb8283c086030c0435b480198de322462487158702200219bc6c902263af20f8cbdb2c5e07c4a6e8715066d30a60318eab01bd1c5685780070782413461486fb24724abc38a9419204e18740f28011001e02fc02180df1eaa3b3c0708f9ca83342bc0fd903d05123e74b83831f28dd1c56826871520aa087c10a8ecf2832409aa6ec3c12c5e2f6c0f58007185242bc0f8904c96df004400780de8f93521c98946eb8086022215bc1fb205d07c61e08bdb2c5e0e74003833716de35343a3827b04fe1a9435381f118523e7c06c8b8a83e30f043a485590ac60a4c003873305ca0c2418681c9056e1bac0f8825b0f9258a430e85ff002e07923e4cf9f2cbe3b420f8d62b03e11bae032871b0e2e4f6c30c95d883e341b481f8f9f205218fc02c81fd03fe07c476890670f924e1442490630a261baa5b7c3c117b658bc1ce8293000e1b6c37d8c292e0a31bca6e8c2d190659d45b7562f87820cdca54c373299d4aae22b84d498a70e1c18a82a918a53ebe06c8fae8d6f040435b4337983a58bca548337165e2f6c00396ef039a312219bc3c1019a3534b178337000e0e7c2dd81890e3e4eb48b981b5050a04bc1be92aa8d6f1adc15d56afae0a024ab3ac2a92c9f0e1c629562f97b65abc00383c1165e312460e975b01265c14b7755ed815a01f4b27433797b6001c55c8c4906460cdaae3d62f0f510cde5ed96af165e2ae46248c1d2bda5d6c1b795c7015a1ea419b9674a92b0d9ca4a4bb9839a2ee2a4ac58529295ac62cb9754a2d745ac6d056058daa0b7215fc06302f10a0e2dc828282e301040b8424782fe0afc123819887830f0465c440386ba0e0c18f84028783001c1e08c489beb0dcc1c782a32dcd0f066fa83c12e8e2f6cb5890af0782001c6448b2f2c0a0e141ae83ad063e162cb8a87ff195a1e9444f8d350e5e1cb48be80a30cfe1af405383f307e20794862560599122cbc652838506ba5812bb4c59506f602ec0d05763a5325ab28f9c07123e50f061e09762aecf07fc79a56c187125b02bb2c37328ed2c8e0868b22aec75ac46445761a3f65c3aba4c5b925d95ac604982a31beb37d4b589749074252c2b74c3952dd15d6ebad8bdaaebb52140f092c703ce029aba4c3c11beb51bc6fa975d2e923222badc1cd18395d265ed8c1d000e0734bad80a3239a5d22baecdf52eb95d7e10980fcaebb2f6c0038b2f183a02b40e6975b9eca4b1c81d56ed8e02053aaf7c1cd204d37d66fa8c892abb0e3ca8355199a7a09e4aae4df597b65ac40038b2f189230741b381cd1bea57b463795ef0f4e0aa418a87252a3137d65ed8007189230740e68b2f015a0d9cb5895ed2bde1ea43d387250fb21f8c6fa8323157205d409b96ed17155d6615495aaaeaf0d741695755817a0672ba9c35d06be2f92ba3d1552e8d5d461b1872eae9f1bcc27485248d6b194435a55f38f661f9c3eb53c186ea4f023ebc2a9062e57ca161c31705a509263eb87d305860922ba6d2670db15d2e1ba9662ae931a5c85196ddadba3072ac2c3212b0a3912957c4d3255e414aba3c4d3255e4252b00d6012955564e1899502a9bb564c0038c49171632cc63794ab05520c4c09594dcae8b4cac2b5973aae87027cb9d5681a05245f6b40917c90030c4c400573b8b261274b9d849aae83188c348573f8b4a5c3aad5c3672b5659dab9ec6f925d91d3637d874cae770f9426a5739862e0be2b9bc67f04d546fe8df8e44a9b70d9c08694db1c895cd638492ecae6702fc133573186ce59dc8df952eae5f1ae427582baae5b457cb7a572b87165722a34c38b28d15ca615b830885a30aa41685727872a46c2b64c3852d915c967ab906501e24132b91c5050a0e1b441fc572189aa42528d2c4f723495c7e200911cae3b17cc2fc86a8ae37008400980c4a3ff457c45591fea36b1b242c1811123695b062d396c0ae3319fc35e8730ae2f0d84b0256fdadfa45d2591c11116455c56b3b91ab1c555c461b79710ae270c84a688e44ae2322bc45b941dadb65072b87c45d0976) (q (ReplayFast.packedGroup 6 0x14ec86841f19aa23b24388870f0cd2187430b861b098619142f383371d8e3bb477f83d503e13bfe04890c7223207ec45990e883e33bb4388870f0c3a19142f38669098635447649783187614ec29881f119465eec3808c0b18c2073418a90c29ddb1c44387861d0c8a179c33486170c36130c19b8d511d8e0244bc18ec90e4a1b247768c3b0d120f542628be7226e5eec26b4eed866e1c943888d5109ea43240494ec98e221c3c334861d1aa23b24bc186c9186d3b2638886450e1e179c334861d0c2e186c26183371aa25e0c61b8ec903e214bcbcd8c9722621c0418a8c5a9d933b1c0488eff1ed93b1e79484f51e563cc47638ec91dda5e6c868c1f11dff52a4bda4eeda1a2084c8984ec79dda3c740fd8eff23ea3b1c0b28179154d5e6e29787511ddd3cc627a841b08623cc47768f1d03f647dc77f4f2b9e5213d47b6853f07aa106c2188aab1e624cb40bc4f299e561c9479490c7042644627b6cc910d12300c1b9978328ee30dc62d86c9062a41aa6a8c3370986186c30b86690bce1c3c32287111eda3542795d79b1e5535462848d509ddf326c37c8c969ddb3bbc3928eec9d9301f40408aa69aa332540408d51156214e47648cab0e4a1c0478e831d18c9354664a86db2f7a07c429a8cab0e021be46a857bdaf765ed47b754a78ad615742814f6f98261a2464e4f6d866e130c30b861d0cd21c3c3889783071e541cbe08c3f1eda0a8ca534f6d964a304ca5d81cd015a3db43928f6e866f1c4404982a3066d5eeea5494bca83331343648cb0a19f16c4a634ff78ac6172219bc3370e1e187438897829dd713242638c909aa33254264857d196231942d083890ea2354219bc7110e1e19a430e86170c36130cbde97c1066e07c4bdd81cd219e1354a0c4337871e541c19b97bf01210cde7758ff706462a9c5258ab101020cda7fbd1171fee129c78d57c18c361c3c28457bd8e1e186c28487110cd2185c30d8c37187e5ef4bdf853f150d5efebda94bcaf7b19a461b853b18915eee601853b182552eebc795caa83317048174efda8323122775c17923ea52ec7758f1b03f63bf2a5dd4bb0426081c85b54bba18207f487350eb95622ae429d8aa6a193130c30d861d0e22432488d81fb042643aca5d8f2aaf7316846a857b78b26140abcdd0c90426446a93cd27907c53826704870111254d6627a9358a977186c30b86690e2221f415184992f6a1352459d1f502e9130e30d86170cd2179c38786450e22130c45994bb2f6a2f0cbcd8a68af6b163c2e6838f0aca541c24e97b3af1e572c0bd54bb898652a62c78373295252ec1dd579b8a7e5edaa53c373294d52ee1c697b49d933b240b6843122353b267958f2108360594799932d1d9122ce388870f0cd2186c2618bc317b614ec29a8bd12f662f5a261d4bb2f722f2c2c38bc317a22f6c26185410a6a29a45eb8dff0df2138cbcd8b3f17ba140c3a8855911655ee65e1853b17b55ede5348bd10a72163428184e317ad5e0ebc19514af6b526c38557b38b264772141c39105055ec62c69164aaeb021c0bd4677aaea1a443918676a5ff3ec497f81aaaf5f0aa4b8557ad873616ec9d681b5025e1792bd5c39d0e8d5ea6323840caf4f199c22857a586ce06520d7c38b035d55ae40383aeaa3f165428254418daa4a42740c2051d0139b61c3951e9a6f0de473643538b1a37aa1a0c3672ad500b61a9802d0cfe0d041364c73807e51023b2c9771a6d016e02d87648f370f0c3cd4a99af4a31cc29e8a98af4b150429d8a9caef70d84bbd57a38e021492bd0c36d0e595e7e1b58196af3b04fc990579b8b42168c5a04b5996b236845b9577ba9a2065a86fc61b2ef53bd677a90df04063c4a77ac2191de9435678190d5040e43cabccc5a10b4616745c44ecd84023b32bcbc62507f95e568d59252af270e0c6a95791855a039c07180eb1d493a6e07980f11d355e3e00c800f018522ce6fb88b2a1cb43942e1578d8caa17faba3c5a30f461e948af8f39909e06b407585c29d3f3a7c75480ed1e7153ee53c8541180943be24994fa9f4b47d42924c0198025d1c75480f31f49085e10b81fd21dd5e2e369978aa42f485c1fb578b83b618aabc4c5a1249d5e1e2b5855d0a0d5e1699681b29aa335442e15783868a0cec16d56438042004c06351d386ee09a48e9826ca1b7436cb215781ad664a7a949c37125250ac600982b12d8d5dfe1bc9596aefb139c9cd53ed83124fb2b22c0bf242e126286dd645043208747254efb9df6436abbdc04907f55de61b08196a9df53bc59ac29f16695a6e1b1969aaeef5acc956540f89d6503a7c4c241047e3e2286ccf07040e4362bbac6190c3a0b6abb9c61b07f55dc6593853d14995dbe1c2917a963315fc2bd85791631485e02592169d473a8c78080f11e2d595e1bc8049033555ceb7795729df7595c77d8f19840a086c7794efbacae3bec1008f18ac630ac41a882b32c615db61bc887905b95dae2cb84948efb168c3be81a8a81f0ac4a074d0f8bc6343abadc38307595d56707850aae8f300407380eb1dad45168a29028ae6f528c1cf932d03695ca616f82dd06ee078a117c377045d444e8899128ae0f18841fa54fb8c4253ea382c3990e0a5ca274fc0e701c63a7ab7ccf9f20ca03947ab4f9d9f3a5be47ae80e11dad5be607280e91d3d59ee03493bb80860232872c7af0355) (ReplayFast.packedGroup 6 0x47d469988431b2e086c6c9827b04f234e2699c6330c0a4bd24afc16510351fee4af87fb17a134c602a802f02ce020a68dcbbf0d922e82662c309040e49ba440c06111012ce670886db06960d447258309040e0bb45d94a0b99e65f0c66e48199c9a087c67947ef947a1d4423245479416151c30e87230e42070c33385ff0ace0ffc2b686db0a4a567a2a3cb391416206430e86050e461c840e186670bfe331400b96f127fe151c7118d311c7d151e15e807900661fbc387854723ea346c4b28d310406381268dce372c7e56722a3cd1b1a6238dc6c9816d0c2213d42a34d318432259268dce531b2e184427a81630a8d1fbe15e80551c72346c0fb82e51caa08640b683270fde020a68dce391c36080c4b24d01840e4c0259cd7e12f86282c30e87230e42070c33385ff002e078cb78825b07fe159c2b68a03167214945118513192739ac85084731a612ce61a887110e1e392448a80af1a5634cc3928d2c9417324cbf084d090332ce450597c319821c8c38f8ce5197e324cad080390c3a181439183550e420d2c0e18cf70c72199c2ff95a505ca338440c87110e2633fc67d85132795206666e83431a024f2440c4c938c3a0d541a5889b1a35282e59c8a0b19e52ce622790bf0c3a226c1aa834b26d60a52505cce50c1a2ce45058cff0e225b846804a0b99f6339430e83ff0c0a1c8c39085670abe15b40e186db0a06149427a85131926282cbf1c6670bfd2ce66728605198e1c3c6708cff0a2651ca302cb390c0a36ec2138cd0afc315c42af97c31e3a1272befc5710abe125c66084949b3b157c2b68d409b375f7490f4d5b8942356a59cc6052fc22ce46ce8e7096735f7c03286051b36019c70580631a9e159c1a583512fc606e410482eb060e036459c57e1884a5f82bf1c6052f7d5f866e28d9dafbe019c031841706aa0d2c30e889b052934e66ce84ab1a715f7e20b93baa6f706f49bd57db9a82511a302c4172fb659ec3024e7d8faa39f2beec5710abe33f4794849aafb710ec3ea97db1cc2159c1e681c30abe1c8c2b883570c521ad4746978d1c2257a415e8e4b00fe1f12302d7db0faa105c6788ce52bd2511cbee86050daa33eabeec7d519e233b4bed8ce52d1a070c314978d19b2105c31687d519e25f7443988670cba082467057ddad1a193467b921f08d2383c11a8cd3262233cabedc42f0faa10c467884172cf51f560e1861d0fa90146028816128915f6632a807508b64812bebc03327795e363918721079a5e32beac71f0d515b0e39196c30d2209942348cbf0072336abe9c7210e3e194c182870aa8874ebc3c44ced886a33b273ec6291c5a5f4c693944301e639f2be9c0ed1c591f563918721079a1f52be5c04704b64ab2898d13100c218d4be557d18e4615c41ab85670abe39ac72c83cd0d695f3e70990a100a610ec8a857cda2da3412be5d3cf10c95f262399276af871c8cbe157c78e465f1638f87c2af870974b61544988665122be0c7531aa15efe2128e42af7b0d541a5828caf771bf429257b5884a36eabcdc425085e3962bc1cd791d215bfe72180611c095a36391872103860f2c31485feab23182c27a846d07b54e962ff93738c9a0a32447c7230e3e223c71f93350f863942447c3cd0e461c840e1888f0bfe18b432693732466399a9a5ce8f266a398a447c6230c4e223c31a934b1c31223e44793a51d21563e7398d791cdd54d630386051cd152a6a2384cb28995066102932580c24492947c24124d921be4378e24a507019c9dd52798c4a5ec289bc75529e144c6303958ea25f0dd40cd512b89ea184436551258c6a4a0a890c3830b46493a21cc71f0871446e06c84c12be543a63ff87a5113e0efc8ba50d1873e5a32864c3932dfd431e2da83910369335e019860d07c1220e30a92788bb707ec66b4547903614542ed85470d96220c41c50c383e219143354f6d88c2126a4a6c949129a0c4c4a24f3180c6022a795c70102993ca612d8e0e9e3b096cac84835906a146a78dc44f0cd53c4e320928e9dff1c44837487788e600e443b93249ddf1be43544eeda05240fc0fe8ed09d9300fc0eb4ec7863e0ea26a8c3850b4e54d4b4d41f18c3a1c3c16f81f09097163ca8047df8b1e526a261c319063629a217bc58f0b9907c6387861b0a120bdc5d481f1185e1c4433486170c3630fc26187df09ea3b1a3efcc3f0fbe30da261c66905ee30dc5d481f1185e130c3efc31918561c042988c44898719a417b8ec9186d0bde388870f0cd2187430d81f10db60da46a88bc318ea0c7c2848c950d924464861913109ee1d4c64d8eef0df61be462d838105520b4c3ef87e510960bdc28a81fd22464e142614d518e1e186c2848d509d93186c3878eec9aa31c3c30d81f11aa22eec5e886c91d922ecc1898eeda232106c2188eec9d931c042988bd69aa31c4438786690c2e186c0f886451aa23b2463f86c91dfe0c5462a87010a62321277fc41b0862448c20884c29d931c4438786170c3607c43348d510c8a0c7c20d84311dda3b2489791211e361d4c9c286f928313bb638786690c8a448c2088f1c9d931c947908411224935466a88c7f063e4464763d11b0e4a445a6a8c6c9223214c418f8315190a1c0462a44c39e2613d478e43d583f63be219bc4d5225507c676487110c8a1c3c2f386690c3a185c30d84c3066e3544763809103e2))))) (q (q (q (ReplayFast.packedGroup 6 0x34b4be58d5c9a2f070c3138d169a8738fc3fdc8091ae51e266df80390c5e34441ed8d1923ae19bc3fd87891c7d1fee301821f0d7a15b42af850312c61fea68cc62f0c0618149db43db8072180c30293b719ca00e430186050abe15b48eb8d7f197e096c9c0862719f613d428183da9a2300e4002860517b2396472f8d0990ce475c4048d7a87b70f6c3448c129a0b010c34e835506964a0c649d5f1052901466df81ed17b236fc0f6862f0072180c30281c300a2339410e865f10ca21ac8b692091a0a381c32a80752f1a4794313850f1cd24c8c6bb40519b7e00e4302860310ee07b414b865921b64cd4433886510da475c8b6830f1a8632fc68c803300a2336c6848073006618bc01c867f0c0a070c6828d110caa224cbc691f523ca0b943138c930a1e4f2c6964d438d3a07b414b83550696350c32a889300ea2d8cab191e49a870a5c34e97bc9a2f5e346b541ed800a36ea01cc00503da396473997c31c4e345c738803912ab086c72140399982348401c8d171ce2350c73b8605266a219c8eb89549a87330469080391a2e39c430397c31c4e1814699846919b6475c43380e31a9e0a24705820528c9345ebe18e27198234843118d1701da33a268bc3550696113c900889b051907b63ea81ed1d0e3304be18d271c5a03b4647cbd919e107b6391871f0f8607b4be18e8f0c5e323c731935f1b05323ebe1881917b31114b3d41ed838607b44af978d0c4647dc2228c8e92bf36ac447c2051b4d07b60f683550696070c73186232f1a0a320f6c605038607b44af934b0c465e34447495f8c0e18149998e3492ab336c2348d3283db219c8eb86070c0a2f0c22281ed0c4634ccb618469006649da0f6c8091b05001600281ed1b7d253e68b8d7e8fd71c8c32197d4800b1c8c38f89552b421fac4a7846d08de00147438cc11a4d00164aa895f0fd6253c237800492bf1fac4a7846d08de07b4bef8bbf1a565f2c4af494f83da5f7c1ff8605129d2f1e391835506961c7c354864f051500160028bc70946350c10d8d46978f00140f683ff05122f1c0238d4b1c0208745ec8cd89a97011c00281ed07fe082c1028cdd17b3018caf34bc79a2a08146884a0b8086157c8bc929e92ab12840f687eb2fbe18143918721038634cc747846d12aa3a2430e8a032fc632424aac7eb094207b4bef8d331d1e11b41ff86050cb2253e2288c908fd707b4bef87231416398430e894f03da39744aa87eb0cfe282c730861d03da3974bef87230e42070c32185ff178e34742388a02978f282c730861d03861c8439186430bfe005c0f281e303da5f7c1aa855f270245e48e947eb83da1fac72e4bbf8e46188c9154a0b83da397400284a10946399c6a582891c0e082471f494f8d22398a002c6051786001450547eb8946352a002c00503da18140e1861d0fd639743918721129e17fc32189558942399a3f5c61d0e461c840e1854792ca5f8a002c1ed2fbe1814391872103861fac4aa861d000a11b46c08bbc800b255430e854703da18145df96790e421b6438782bd1d0a391c27b8004977f157c2b6850b1d0613ec5e8495583da0ffc302845117851fae0f697df0e461facba08e7e8fd7151c0f683ff0c0a1c8c39081c32cf2255431384f7177e254c3f549558a8e59e40f683ff0c0a255432c845109ee2efa4aac5472cf207b4bef83ff0c0a25546cc84fb177e11446998bd892ab11bc5e384fb12aa3a2a6ccce91198234b26c0c9512fc535fe01c97c89a671c8cba04bd98c3a1c8c39081c31d2256742ff8643175f12847474a0b83da0ffc228495f8946355a4aace5312a21c8c390834b06a2070c30e85ff0c9219141848e191d320bb45d748819b063304683454783da0ffc302834306a2070cb3c85470c4e1874b518d8908a2346a2a3c3ff0e461c842b3856d0a8e14946c5851312b22f043f5d7a70bfd151e6bf87230e3e12848d98d8683db1814390895f0a8e18cc50586272cf21b6415e8db50c0e0bf43f5935f10ca21ac6b98cc722da49d49168043108635844408d8b23ea35ac03081ec910318cc4218d6100ca0ffc1e287230e42159c38f856d0db6144c440852512b22f644aa8d6b251602246c381590d3e4a1c1934a0b92be34cc7348a0b09f235da505ce690ada157c281834306a235dc5058e3e9a6734cc27a84f71b1134ce2b6855f0a06257c5e84a0b85ba0b2c5d245478a8e37124afc54707fe1814699845712be398467880552cf23604253816909ee05dc3b68e4b1d1a081c8fa8e1092bf18cc699860512be3394105821d1c0e388c13d97c31cce398c72f886524ea4c144218e6b23ea36624afc95f0c66151c1ff8d3308ae282a647ccf3043a38c2505d0db19c25f0c40c8a0b19f2394a505c6050ae2157c31393812cf235cc24e8c8f1a31257e319854707fe34cc22b86050ae2157c10f82090436436c6728cd914165f0c4af8627270259e4663849d197e323e27b8473191d257e6728cfb09ea257c66591f50e3134ce2a38605008634cc31381e31b8a4bd4303926f1ae6082410d8d6b1ade5f0c13d825b1b06361c6838e5f007246f297ac5471b8a38fc104821b1c0e388c13d8e67095609e46a5526f8c0a151c6e2863304e100160b58513000a1db2699c5471b8a34cc6c9cda7041236ba69cc5131c35000628980010ed934cea9a8d330a8e1c62699c6330c0a) (q (ReplayFast.packedGroup 6 0x32ac1028d391c151ad601c80050a8e11346e24547800a2ce4af4403980720014b4686290386151c35a8bbd19d11ad6505854780720144002862907961c8c2b883570ace157c0e18cfd1ce633cc72687d52f1a1ad4be78e868073014425a80052d1a0ffc01c8d9b19fa2ebc321845880730ffc25a80052d1a00e4324845921b618145e14039800a5a3440985471c5a190c01c4547800a5a34409888100a2151c3218e87198203b46934547929e001431486050e461c840e1820309423a242a38bc2910333c432188809027204c4408a0b80a203cc0778e31198234524a7c4a11c2d204e40980f31b55204e002968d0c96181466c8cff00c245446704051800a5a3431481c300a2204c5058bbd129e33a25dec35506965e349b9494f90261814028894f141633c43018cdd177a506466c4bbd80a2282c002862907961c8c390928b1101282e0028e0f0cfe0d541a1881304da282c5de8bc694170014707867f06aa0d0c409826d191e282c5dec00500960f2c1a8856d03862ef2647ccc3191e39da661c005088259ea647c8130cfe00147078355068609b45dfc0051a0a110402583cb06a215b40e184a51a9e2ef6031809b253202249129361020d253e00280512d1a57a43ea8643129e113459ccd9d288d282e2518d5a929f33a4440c4a119ed204e00295e9096a5f746ce944c87b748bcaf441ed84124c52028c079096a0014b46805107b639f4409845903d9204e32186450c92204c07984a11c4d204e2b3856d0a4a38d473b8e971c2e080c2898bd6901f05b43e243db800a12d46cd80512d1a18a41e581c30cce01e4391857106ae159c2af84592f1a1ad459c8e8c80a301e425a85670abe19640f685cb00a107b600286051b36436c5e140518cb200140f68f2900a213045ed41ed8ace00141e581c30c52157c391857106ae01e425a865908b21ad433f95e9093648bca26405180f2436a01cc4a11c69001601c84b5000a01e40f687d52fb201440f687d5000a00e4302880f07b603cc716480f901e07b43ea8005007212d4bef80e901de3554be58d26901f0144002860507b7180c40783db1c0d203e01c8051000a1814beb91d710ce4724407821f1c09203e302800500a200e49d797d680a3001401c84b52fbe01444a78e6308de34ac0798e312f9603a46ab4051800a01e40f687d5007212d422d81ed0faa001401c84b52fbe18145de8051177e3a1c10591f71c25014602881ed0faa00140e18e2d1c62082c311978d1c0101460f687d5000a00e425a97df043a34cc7434005807212d4bef800506aa0d0c0e180510c3a1f5472c8ce9008651c4b78880f129e39cc136846d110239dc505881291031c8c3908880901f014400287d519d251c411a8e590c3a00e425a97df0c0a070c5df93811ce63484306846d1afe203c43a87230e424c4473b88818c86280c2ff4051800a01446dd4813894a353a028c051102622044a787232f8a3a3a4a7c039096a5f7c6994881807212d4bef88811cc633045df8d1d01e2388a440c62f00721814303865b10ce475c9b388091101204e02883cd007212d4bef872306aa1c841a581c31d0e188c5df978d27490146028894f1b8a36d4409806903865e3431388930caa4d748f248139b9a00e42368603079a12d4bef87230e42070c32685ff0c4e204c6478e18902700e425a97df0c6a204c1048bca902718144098d42929f01441e68039096a5f7c30287230e42070c6788cf719ca193423685ff0c4e33ec4a7935110ce475cac8494f99e218d466c827b19f1014601c860500a233c4672862f1a0233746618cbf129e4d9a661c039096a5f7cbe584a51985340601c805119ca11b425a97df052e33e686d8bca80a3014403480430072181467c85e31cbe21ac904808902b2479428784c10a91253e8eb894e99f30144021869d0696070cbc681e319f2096c8d84cf98086078c11a86030072181467c8d1d08e221a672f8869262133e602181e3046a18bc30180390c0a11b49888873129f219c9a84051808600e433786051cc2183423680511c5a33e40f19381046a253c6934cf98c4e3a2c01c8e6108da12d4bef8c8f8abe15b464740519cc200e425a97df0abe15b402886271d16323e28184f5193901463028039096a5f7c64882970d3a0d2c0e1978d23624c1a01cc0051b7e00e40288cf9191e39c267cc61d0faa33a4227889b1a0a39da028c039000a0144738800519f2199c0028e430c3a1c8c39081c30bfe259430e80050432081c7138e0b04f24e046a780e11a4133e6302923d198b390c1a583510c8a192473d8cc51c1501463ea8dc50073001401c80511cb21e26be38e6680a300e46df8051000a18143c48e771c8633e4684866299f3086c1048cf88f131e24be38cf68f1311149a78dcc80a301443c44cf99c4e09ec7054789800a01e432c86051c86087c22b8bc287b7082c029912480a300e4be38e51043e0f3430287230e42070c02886270bfe361c316934480a3510c74940399b7e00e430186590c0a18bc0288d1103da0f6c7118cdd1c3e436c0198d190cbe475c436830f19f220246948d171c6d0f6e6df81ed1a2218bc01c83db1a32475c3c480390c06001430281c31a86087c32f886510da45b41878d2d1cd2189cbc697d11a02381a696c6030c0a35fc302803319b611a410f816d101234a4a24804f1a2e) (ReplayFast.packedGroup 6 0x1d3c0024955830e16444aa46778cee00124f7c2a3238d19de51e867713de17dc2f4874f0ea617444f184cb0d2219dc4f785d10996280c00b8025294234444c380c701623d8268bc5b10a49345636c871c9a23280c34489869a1303647c64d018b62149a678c39128b133762da8bc78b22173233bc67719ba2f1a307c60f251d33766848cf1079a33746804cf18796106c6784d098be217a478d4d058e1a0332680c3cd079641c267cc5b70ae9220e01f88828fdf17dc2f885e90bf61fba661c751147927ee2db89fa978f0f2c5e3842708363b4a5e3c3cd1daa0f2c1e6843120e124ee2d1838721c924061e683d12f4520762cf87f685af156400285f70be217a42fd817d0b2a119450983cd07a214f429788e51446597c4fd85252aee24ecaa68a3c82fb206c48a4005903600142c88914800b001440d85d102fa240440e8955178e17dc2f892a10d52330c16b4cf78942429216bc5f70be21aa41e69085094a0b5c7d14cc38946128416b8fa8978f0f341e590810b9611442d887112b3e424a16bc01f05ad24163898c8a800b001440ec17d13dd00162658a03103605f448084cb0bee17a43488905096a20742f883cd079611cc3448987122a0dec2c88955147a1aa45e38355000a36ec6e6826909560a5c07c82a30f1e278c401969a978f17dc2f889550d520f3400f83cf07a2009467c85752116429c2da84ab01be3eb2482d0a31b9233e2480c5f70bd2005c1e58025030e36cc48095d70996031448286911a1611cc6e3417d879a0f2c5e38cc302fa33da661c3cd1b7610746618dc499ef33dc67c8677879a330c33b4cf9879e0f442e285c70ae933de5e383cd0836422a5e3c81d079a0f2c5e34cf1884a41d266ec42f2105330e20b85f10bd219aa5e3c42120e12efebca8dee9593323cb2c495f837e07043e948699fb205ac832481b978e21a4509895f1035282e1578dca9037206c5df49fb879a0f44974481b9036162c1d88ac913f62f1c1e5884f0f4a227c5058d3522ea570c05186bd0cfe029c5094ac9978e2b2442787a5113e34d423995c29593206c2c583b093f7206c2c58ac90b86166c4fd4ac9978e0f2c4278a0b159227da4fdc3cd07a2170c2ce85a113f64ba45034bc7903620742c583cb178e2b2442783b1177d323e0579498978f284c40d881d0b165c545de859f0b86213c5d7c7a5113e29667d884f922e9207652c881d079617142e38db51b66461a52cc3cb20e50ef61b883bc929f0e141d5481b896a130452c894f0b1e2ef4b8a881b141929660c785f70bd2005c0128691018a280c52c8bae977f17dc2f885e90bf611925dec00713492ebe1e58baf08e241da5d7c3cb1eb12e96511852f14252ce625c8a029593227ca0d4a5988de11b44404a0b8f4a227c7d884fb22e9257e1e583d12761255638f85b3230d253e1e783cb22b2125c33f888f8146220656495c290d313d427b9356903b0f2c83f481b879e0f2c1e885930a065a1424b86bd0cfe028c78648199dea4352409c1fb24f509c6318842f04e119e633a867905211f56088810d15ad1db65d28acf021e296201bc46f006d1ca639490010a2e4222394c5150a26401235ac6b51faa13d47ef46b589f213dc83d45478422151a33bc677211a10948404677886a108484146058422083483345478a02085487b4501a24e083488444ff889a186c44d44cd8912187c1fa850109fe19dc2e284cc83db00fc1f04051809600e470a957a807300e46df80050a8e014421e81ec80a30014af4805109121b54a2641ed8eda1ca435a81ed000a57a4028968d1c1e08d431483cb0c0a1c8c39085670ada1b54a2684692f761f5440c821f0412180c66c928b10d233da3eacbd117ae14cc297817b14cd1db600295e90abe15b422597da8e530014394944708923712394c0052bd21b5402846b5800a5a343028d730e52338435a81691c961f5432286490892331472a96ff288e13bc3b64729800a5a34316804b0c0a112c048967b011a511c0ac8e4300ca13bc40d8d968d6b0014af480510d6a390c21e86d5288d1ad60028d7319c200bc0b4862907961814391872100aa1ad472a93050eda207c40e84ef0f0e21b4a26849f0106122470288192516397c72846b5800a35ccb4686050ca6381424f820b274d07b600295e900a21b54a544051800a57a41a1835105b900e635a8051000a5a343948653007207b467e895e807300e400287292d1a192c32880510c0a204c69983e51785204e5d78e728e5300e435a865907b60012279c36f231a570a0f6ce130412393201cc039096a0014b46862907961c8c39085670ada14b4a2697dd03da4a2c329852510262f5c279872909422efc0788d209027001431481ed0d6a12d4a2697dd0e460f2c390928b102638d410d8e509027001431480390a5a1ad425a944d2fba12844aa8e268e5339dc2898e9689e7389c2898e3883db12d4002944d2fba0d541a5828d0ace001431480390a5a15b4b46864b0a4a12d4a2697dd0d6a07b4279888083db159c0028629007214b42b6968d0c96149425a944d2fba1ad4302881303d913ce2b380050c5200e4296856d0a4a12d4a2697dd0d6a1964028860506960d4427984f906121c6c3a7872903db389c70f8e0103da38e2394c71f111e2f5c5d98bdd1b42468c39448819af635bc6c58d6b0a2608145eb481397a2))) (q (ReplayFast.packedGroup 6 0x4d7a4e9c43b19d9271e2c5977a8ccb157c2b68664938700e41aa834304ce4c344fb49bb8072368a4d9c6252f1926b619d819e934b13041d8499187060d842bf81970f4a5d1c4dd4987864226ca0c9c10f032500b6002839504560abc8c093ef031a00b462f802b2c465bca48ac34d067e0b62480c04b1c1e50449f947d583e219aa24bc6970c42125a3b6c7d50ed923f63ea8fcf1fbe0b247e948f191e223f45e78537179923f629e853317a923c65318a670a5e2992472c01325bd1c16002870517190a6610e8f1880530c7c14c83ae800b00a400248cf853e0eba40dc29d2d4d17a61578f6a802f170cb96884c800b005c2f48005135a28c22f4ca93103624542f489c3134917a635e88e5130e233c2be8951114e22a4413880705ae17c42cd85a10bd224044e348cf9036005c46788fd0a6e14f44c389d713a6279cb5289c30b42264435e88f0940f0d7419083aa8e8b16cc3a2494f86c2253a35bc2130d6d24162af85670b9d1d1e1cc874a802f468400b43cd871a50a21e5c38f054646c2012c5a112a9007e3a89252802f00145188017003e206a00bc9150052005c00289a51461007e4c38cc2802f55742ca8905003e00a400b8089004a00141e683cb25551a56227808c8bd316842ce8a28879f0e4c3a340258bd21a542f48017004a030c1e783cb140e5daa34ac3cb140e12622fbc375296917a62fb85e90d2a2ce4688908e9917091411f910a90ef183443b4b39800a2ce45184bbd807237b427a8dfa93ef0d544fb4ba58072099a554d0b12172080c7724a93800a28c251ed761295528d6a81979294470dc49e44a198712490a509d0af2a392836237846d1ec1281e2fb85e90d2527ee06c894693ef00e413449e386d6090c0cb49dba31606b24e1c595191526f61ba83b6930f27ec014898711c926cebc991612b0126b63ab89e2934b239429e8a12930f14dc511497f8afa25a63ab911a92cb15fc1b0912092bb15f41b1912089e313c406649538726254a4acc3811141254e3ad950692a31d5cb0c494b8ab2142a2a3c39f052514062a38500928f15fc44b494180724fd2499c1cd053242e2491c1211f9524661b894ea921f0e7caac490b855e0e646af48fb883e3b623f7c74f06011e461b194e68bf70da43c88e2a87a346240ca42d786c62a4a0bec38d060d00a601489e305ae0af400285e9002e17ec1e583d103ca05f44ae87ef0e9e206c487951f141a1b64364906b206e08340e6905b054625fa3f7c005060105f60be83930eb60eec1b9898712ca0b5c0be875b0726541c1dd83730fde17a400b82bd03ca07340568aa91ea11fbe3ad83932a0e2452232d70f10561e8a0bec4650fde1d440be47ef800a24643f7881a88cb17a416b82bd079a17ec1e583d12a3e1b64232896914321b24297906b14520c54bce89c688cb0b5c1e883cb2a3e00143f785a108ca0b5c478c57d06d223b639688a7104e17c626085c288cb1b2450942d788ca206c48a846505ae45e44d64495ac563bb2232c029000a1d3c24a875113c626b42328a3c892b1d3c4ed89a50fde11961c99514805300142fb85f10bd217ec24a8465005112564d680050bee17c42f485fb11da119424a48ed800a17dc2f885e90bf623b4232c75708c923b61b1881b121623c418f966b0756560447d838511da416448c490d913e38aa24ac3630052242c486849507960f44a8f8ba4921b00144d2895d063e59ac1d59581137a0e1449990591469242e014800507960f443ff889f02fa242c4d2951f1c562832485c17d0ffe227c24a83d10afa586435e92d1174900a624a881b000a0f2c014890f121a15f449187ff113e586435e852f0a12242a491c029103623c41b18923063259aa014c4950052007c1e88e65128e250435e8e49055e05d40ab83d11cca251c4a086bd1c9205ec03c801705be17a40f19155068a15f41bc9545033e028c2ac9167019e25442cf894a92a30d8c42888570f1e201c491966b0632254426380f692970f2c2e186b5098e27da4a3c2bd000a2ef24a0c49506c615f4b0c88a9100e248cb35831912b214bc4a949239036270c48a82af002e061c1bc96c705b200e48c046778732588224ac363079a27ecbce8495138e0e144a5867712370a7c1d64677879a5e7400289bd12461ff224ac3cd2f3a27ec1b1881b0bd2005c1e583d10cee15f424a89192a3e25a450c83192cd61ffc402889f104e586471586bd13660b7cb0681e3128245542d18955140d19de1b1881b000a0f2c1e8890f2a3e512c506966b0ffe227c7158bbc892b19dc24a83130632251a24ac5a10afa0e041b183cd079e0f2c1e8966b23761ff4402867f1156209c89b85c30db612d42928559092a2ce233bc5a10afa27ec1b183a11036001433b96190d7a246cb3587fd115644dc36d8a038ec21c5a48dc57d06c6206c33b96190d7a0e0418c85a10bd2005c47882df2c1a078c48d91551aea25444268955898e170a33bc3cd2f3a27ec44e88a9100e19dc491831912d20e0445583cd07a216846ba91370db61494969855922f223b2491c8ab22be0f34bce89fb138e168489b960d0db6248c295811b229119deb3583ab070a271a288c5a1226d13c638894a2800b19dc002858f140616345098955122a0dbc0bf83cd002e0f2c01280c5015e348c7ad8f590f5a13c46a4851113f6288a002c5b30b9a) (q (ReplayFast.packedGroup 6 0x178c3cc4bd58df636325e7c64326f12f16037840e977b19d432685fe975b499c91b86d89743424c7d580e91db903d607a914d032d00367d8800d1a692e462d893628d8748eca48461181064cc472d40cb8c220f0c06581d50d861a0a002c0052f590a0e0028282971b0014bb6422f800a08ba43cc00510f116660028598967300149fe4afd800a5ae2578c00526c12a4e00296be950b00145c64a31800a5b3a2f2c0050bc910e6002843893a70014af149b3800a4f12336c0050cd9217e0028afc8ecb00143b24843800a347a3fdc0052b291e6600292688deb001437a4789800a55a2377c005272d199600292968c63001494545ff800a17fa015c0050055187e31a80530c12084c018861f267618c4041831727c25192318c6092561187e31a860904264d0227ac6d52655133690f856b288e164c6a095e8869701a49ad42db8dde51820f6c641279a4f520d1c04507ed017600282db03da0d2c02e81c503461964391872109ea1c6432991f51c1217fc30f86210c6618c42668d971ca2393442192ef1cbd18c638f91ac89eb00140e287230e421894bc6928b09ea187e01c8e43042a37c227ac039099a37a472882111c3e09e42558d46899b00e410a821b1bf2379413c84ab1a7d0b6e02e91f703da0d2c02e81c50e46133416d84f50ca6217c53244f58ada15c401c85670abe4df427a852517810b6e02e84cd0ada15c401c85670abe4df427a834b06860d4416d86db0a4a0b6461a42db80ba133401c81ed06960714391834306a237f4329885f05b62e8227ac0390a1e144c28a8dfd2fa63642266c34b00720d0c1a882d91742001402e834b0e421c8c0e281ed099a18942ff856d0ace194c29284f50c3e144c5e0461f9c860b1c6bd44f594623952266ca6500720d441a182db069630da0f6c34b00ba068c6ee84cd137636d430481ed1c8618cc32d886723ae1fea0f6c609042a49ec27a866505fa39e4318803f0c121c848eb87bd03da38cc06581d509de0af436c861f0d1239ca332c6090e4233a467d919725760af443391d70f7a07b471980cb09de1b6430f868919e513d627a8dba8c63219cac5870d1cf513d610a940324f618248cb92bb057a219c8eb81ed09de21f43908d891a0e1b646bf861f1b0513368fb805c869701740d184cd03460174318834b0d7a00e41a8834305b610ec212843523ee37c427a8ce91cde08546bc8e730cca39dc317879910ce1ef40e9887d1a41199601c8df104f6389c4e1824117cd18c68fb97be869707141a597bf1ca610bcbc686251c7d0d2e21d834b038a109421a842f0cca18c43c489b32f1a563cbcd49b38c4a187c73147899d065e0c7344665885e10940e286652f1a1e2431297c71d25199600287230e425e6c73c8e770c4a4a2a318c425007218bc8fb8df1042a35ec3cc922124c913368fb979a8697071467d8425085e33a44d98ce480bb068c6ee803906aa0d5c1a183511b26017431889d30cca2a141a5843b19aa33ec2178ce50c4a133443082d9198e33cc65f826f058e09145c84a8588763382332c43b19b10d2e01c835106861af416d8d93069610ec66a82c9084a2ce4674932d060e332c1758b9c8c63068c6c98bc28bb7201c193c3132cd5056e022808c80bb068c6ee871f0bb626ec3048a8500ba1c340ad8e1b1c0a35ac318926502d64d7c3df87bd27f6381c90488670742011431286610ec20fec21285bd09de382c332854482b736bc4dd8a851ace18d4304926502d60b1c9af87bf0f7a48b4433832728ca0bb421a870d1d0a39ac6bc8799214101766d389bb150a36bc6c786090ace15b402e931702b61f1c21287bd24ca1c3429493871af5199628794788bb7068c2ed8a65007237a46f082090cca36440b282eb25b9199601c8dfb06a20d0c16d86590ae2159c2af856d0a0e35a427c8c33084a1c64996937c8bb7068c32c85db14ca1c6499681a300720d441a182db186e00e41a8834305b60d542af856d2f3610d421280451cde39e46bc8e730a0e19946bd848b09f2348413792b68bb7068c2ed80690cb24d5438c45db8bb6068a542c21503fe38122edd7b51b7636bc6d385db1b1d13d621284f4834737746e2871314ca068a27ace790592390a0d1cdc51bba2a1438981a309ea011427f83550696324a27ac3511b8a377454287110e26068c01c834305b6157c2b68503187e0d441a5830900720d0c16d8bbd15e213d47298e1915263a62578c35106960c2471f8e07152639aa0d1c03906a20d0c16d83550ae2159c2af856d0c9221f4adf866b04de186c281849d14ca068c5488e631a562bc427a8e9095e32f8457880b318712a465f3868918752a166e28ddd00720d0c2af83510ada2a146708cd521861c4c16d8cfb05922ce4324866b0c36140c5488ce4967333fc01c8cd519c20d2c1a88cd906122a4e0fd8bfe950b37146ee80391b46430c0188a850c364c0c335864916722a4c10981fd1c092ce62138dba95270d441a58649061215b42b385250e3e2f146628bc1175a1b9472a8e1b02da450a542ca85042636ba542c71300720d441a182db150a374c1648ba8950b15b42af85031ca6346c71f843119c1299e18d946894cb00e4531ca631bd237ec1658d6894c749f416482cd1ae5293e32488da946300e46fe82c71b1528a60ae8a7b149e04ac54249e780aa109c9ce49d78c62) (ReplayFast.packedGroup 6 0x9c18381c7003a07246d78359072225260a6891f02423ff2491c91111c204344608fd291f30d9cb8948b18a4a149c36d811b116123be2db973c9183009c6ba8307003a23bc0a689230722466c6b388f91181248e49183170626232a491c8c506362632477cd75060e07140e381c911de25241ac8d61118a0c6c4c683911246247a6b0c31706260e3c46549499ad60bac6b048ef91de23e618b88e091df35d4460c16b11890c1e6ba8307004e00740c4814d030e23bc46088c711f2262c191810d1ae123060c488c1118a247c18e81211b2923060e281c32b6e2abc0c381c7003a0c546f38d71039a23049da826e91df061c45f88ef128a252408683171ae10c1e1a48189060d35d60e481c305b128ce26585d0860f071400e802703920c1a4f9c1c503921c04184496d89964db23f6c2c724ca05ac3f648f3927a452451948c192d6230408688f2928727cc6c08943002a008c6bf80c312da36bc6b98d75054925b600a80230186031c2cb8943274225b49ec831f12d536066c089609aeb061c6ba4d8193e60054011829b1afe030c06385971ade4e841524d6f9ade35ca6bfc1c503863d447a981fb1ead0c1e1838d7badda0c226bbc1651d7d27ce4f9898284870914121902693e702b44888d7701464c7caa280b1272626564ca86c913e535de05195450bd617f498f86d90bf2070c81b82450d26427a6bac38d06ea466a6b9c1c5038640a481f81f9209935be0e281c32c5e40f26b4c8b9015a23026afc2a92e71357618996749ab70c4cbac4d578bca4eb26aac647266d0ab615697911d363abc0768f3c9a9f02c40578aec9a9716f4a2a8aaa9a8f0a443fd828a9a8734b4b564d3f8d7a19fc7864d3981f6553c2e14977852225dc2f24d33a3fe2132696c019001e0312695d5c10355349e2c683e523c215ac2824d1f8b1202bcbbd4d1da93e1b62688c5830fe5064e62a8757032631ba67fc39b25c511962328d22916b169425f84010965064e3ac8a2915fe54040c9858f0f4a596463047b787060d8445788b5116e1e943db8807032e1e4c07183ac99c315f488d4a2999c228a46378d1d19cb15f44d24ce19a3a3384427889f2a8a30ac98f8cfe99c3339462a8d1f17e20d7c6888a2918de33845b2859f1a3a028c2608d2718e20e142be924e9a4f13042cf93ad019e55443834d1f9a22028c5148c6f19ca31548aa8c6109a613042bd90530eae269412d885110ae2ecc817878f100e5d7c4674d1199ca344462a4ce199c2347a690d629109d347e5f88ce518aa0a741af83832bd634765148c6f19ca346e3ab8c549a331bdc35397aa99c345546308a2918de15ec672896918a928a66728c550b2228a414e8bf106f6067a662c45d09761e3c412877901ee11dc257807907a65742514cce518aa33a46388cc5070a5a6c3fe880322be1e3ca558b650b6a4db41cd8a29096a4b8c63080cf19c203e2662cce518aa33a4638875319ca31546628b6519d231c41c28d1906f62fc4ae48cc29a3347a46328ce918e2339462a953718560e142c186c922f6344614f8bb2998b0e6c2da89bf25c606d409785e52d6233146304d079bee1ff267fce2b18c933ee3a98c7099d31d6427f4ce5aaba33943ad8c7099cb3394a958c6e99cb38746328ce919ca2d94679c57919db5bd43d789a499d31d3caae4ce586ea3394a6b8c6e99cb0dd467291e918c93396672853d152933961ba91e919c737fc632852f18d51c1e2be85c28043008400d8b8c8e071c1c38185fe99c3028c05780b115fe454c5f84cd986c6538c1d64cd586c202b46d6979e99971d545034193905a16cc27f85cd15fe16342c7817f18ca31846658c550a9e0e4c0c98b652cb21eb466a85a90ae5064e34e93ad0326033caac973f18d5332e2d985cd0b1e31842e884b5105a1ec46658b65073e4eb406680cf0d3a117425885a519ab0a4c6354ccb9996551c6354ccb870616a4bc981ab27a62a52663c5b30eba0e4c3a443d186c20f444a74c93913e5bf2514c5910b9a324c54a85910b96132c62d807f22aa2fc42e684b50b56332c6158cc719aa2d941c580d9012a0a745144cd58b22172c2658c5b00fe45545f885cd0e9e12d41cd92e31c3a033c62a829d06421dea665ca9526ea14fc6324cc798ca16442e68bf114520a743a785830d925dba662c5910b9a1d3c6b6934317e12436b7a890d0f61330e14e969a99271d646384a298ebe3152444c35d06420eac48687fe8fd7457c8a44775870a0d742c587532e25064e54a92e3019e160405781930f521e3c25d815501ed1cfe2d88bc68e0b227c33ad1830e5913fe2c8951a857300c40fe805322de4cea12acbbb0ea62f72000c4ff0c86185c78d87eb0c8619d435486430c2e3c6c33a869109fe568c131927104c2095413e87130e222f3c22384172bbe09ec38f875b0e7e0d648cd85ff0e0a09fc21c82b90d725d3c64987750aba028400047758e3e105c2ba8463000332fc3e4823508d24eb49618f45145218547198889102a1dd40eb92c520c641b435a800094533f547ff9061058e28a265fc087010a00aa3f5c6750c861aa41ce87eb0c2e1a44349826104c649c48cd88430e9215646714c938c86185c78d903519262f3c22386430c2e19d4aee87eb0d520e742db90c92e9e0a9454282612335324e33a86431ddd30d65ed875717752ffe2f682af0bde)))) (q (q (ReplayFast.packedGroup 6 0x35843a488e10db625cc47383852e2214424b9c7750a6e2892470c1c503920c223a4c397038a0724b034699838a072469e45fd8df61c5a117c6bd2f61009ea9285c8803b007448883a108ce16c40138d75067634740e18a631471009e3ac86f90e9100764e785b30eb20074a4888e1143e14cc507401d939e1d642d9822f004e0074a888ce6845f273c1cf85fd0742119c38f85eb0be607240c4822f1222162c2fc801500461a4c06186990eb203342f58015275a033ca8085d10b1e174c25a827f112e413c82b8f5508e625ca68ec1c5038e0a5cb8e828c94c71d4c2c58a632edd273e51c89110742119c0e189cf14c71af416f49cf8742119c3a98d7506ee162c34c976e9373163c95049078636241a4cfc3810afa1d5c46283aa933723141d64995aca242b24c6c57d1189090e1218f5104823d52444c889066246d24c5c2a9236925e61cc830892ef168c92b49518afa25424a6d6890755232e0c488ca928b0d84a68966e925b1e4cb6a951c920f04842d68d2a91ab15f48bd48cb8e3e0e7c8cd48c5900a22e641389a48d33362c4ef46958242401a183c68913fd05f65548f0103fa434a0a6c695002a119c1838375125a1d7c2fc85eb0bfa05342da8d1d293e17342c785d30d3205f446288b911aa044c465417d8d6a266c483810d11950536233869502fa24b400a802308ce0c1c1ba80c3004e1a5400e81c3029a4b0c4628d691ea23d041638f56860f119c3af8695038e007401381c928ee25344a2855f0ac20d641c8814d25860c1a4a2c4670ebe071c0e485cd0ace15a44a2494d88ce1d7c0e381c9030e273c2b38945871e0d62496c467123f1d7ca5048fd8bf217ac0e381c3234e1a4413748cb9fba3f7c36489950d1225e2126c8a511521f64403824d06660ea245fc343033d119e2338d9712c1119e47e85b5117e1d6446585cb096a1a543a788e1002a071c00e80272e3a119c48f8153072e4b8c4bb80cf052e277c4d483210ef601f44b0491f8b6a4982233c759119616d40c4956308cd232e2f580150ba616342c888ca88cf1d642fc81c50386008c2e584cb08ce247c4a291dd09c624b43898575088a3ba44a68dae928b005401189b9033a067c1bd80c6925b47743868b90923f172c26585eb038a00540e1898b089611241fe8b911dd2138c386857514c6251247ec8bf0eb21d3c34a85eb002a238447e85d3125a277c48f92d50996262c4cf83fc925b22fc34a88fd0e9e1d6447085f30bd6005400e83fb240a267c48f89de91fb277c34a88bf0e9e1d6447088fd0be607140e3801d0046247c496858f25aa037cb8e84cb240a267c6c889b8925b005401180c51ada031a48fc92d123d232e2f585fd119523f645f87592e3a007401180df038a071c4c6801d0046037c34a80151ae202247ce48cb8db2232c35a88fc9ae31a5401388bf0eb200742e389b92aca053c96188e0931b35c4a3d48bf917e164434a949b139e16cc2da85d113be26a44c68d8f125a29a26c8c19f1ae30cec14a49cf8b22526c0c38015004e17f4a4885cf033a13b40cf834306f6491c2ba48bf8d2a238445f8911135235c44ef49b9802a17ac2fe86d9119623f435a83fd09960fea47ec9cf1372266a465c6951196235245fc6951b2216cca4885eb0bfa1b640e188bf11fa25126c8c695038a005400e81c3011212523a4c39d0e911a566c98d9112c236646c8874f0ba217ac00a801d0bfa163436c817b0d2a1c726ccc74f0ba254046f589111b320dbc49b8d970716132cb0089fe9b33007401180df038a070c49e80d91f323e6c0fd8f9e9b2736443a785910b9a158c2e889610bd600742fe8d971b264fc4227951f1a29364e4b081c5038612526c8cd931b2225846c7875f1b2e132c4ef829f13520c7c1d787ff113e38ac48888c723de283a6cbc5f30bd6071400a801d038602343358ee89b2717443ac92a71b2225844ef891126da0a7c1b18d7f075a1ff48af89371afe52aa6c8cd910eb228e44b08d910ebe277c1b0829f070a0eb43ff87a5113e1ba469a95c31b26028c33f89ff1b2b163ca604d939b221d7c4ef87a50dd2227c8ba817b0d7a005400e808d27e2132c28489949b2325842e88d8f8be617ac0e281c32076412c0ff81fd213a3c6c76f496ba07641bc163896a9b1b1e9444f96db2d01362e14e89829b131d64a964d7b8b1a5402463c98324a627fa0bec1c5003a009c0e4838d1af605f2183c307118d361e81a8176942b227c3d283691429360e372964e942b5b6c8be90c482fb07140e4817c9373241c3ba8a14935f1d642a3499f8b62007401394c71e562e424c5c5f3003a48a2496c159004e00740a781c506ba0c846bf83ab0ffa457c455898b125a2894a8e879328d2377c34e80cf13721b6c8cf498b86ba261c49b491f82b2009c00e814f038a072448f899f135e58b4959898a9b031b946af4d7f87060e1449e4d718eea28e26b5c2a92e6135860e281c9072e052c38083109ab70e143a98888931b1d4c51c496b85924d5a4a4c58d0b91232e46288b911961b24b8a8d5b0e9e1d4c4638bd511cd248e0c085ad118123de26585c8901b04fc40648c188ba50e2183c307038e070c6ba88c1124623dc6b0898d070225248cd871f1bd226bc3a9858b09e65dec33f80a3048a09bc4b54949873635d449188c51182009c00e89489ac335d449188c51182) (q (ReplayFast.packedGroup 6 0xdc82480e31ec6056c8fb908882b718cc1088609261a42849f2860e80ef18a40258dd701ce3b740ad806700a201dc4a0415b81ce3b7431480cf02b642242519093089621840718f6282b70a5c1a5864d051d01de844864f048500be0178fab00ee41740ad908919d6039c76e415b805e056c7d5423f90ea221203bc02f1f56186c03b8edd19d6113444d84aa80ef00bc03b8fab0c3608fc224889b260612ae85284ab211108fe7d59093094608fa03bc02f1f5601dc80280732112056e0ad861b0892226c121c4ab214901de7f08169005e01e408d817300f2020c81c8243209201dc0fe8647087e297c71e84372125090e7d5864900ea38f4120d08902b7128c84940839f563c740708f6280633c74a8b8647087e508471e9447099a48c2017cfe10062018c037806d1dba4224824802f1b76109c12188171e2500c66eb8031207247048448d8720923f840ad8edd005e05a4213808320ba090c3c1920910160904849480b88921354a2385bd26d1090e694906c810700c481c815b1dba375c6c3904904063f840b4802f00a6109c041415b80961134af840319fc200c4824827920ba056c849943f08923d8c0768edd008a57c20adcfe10062412413c905d048603cc0ad8edc848710fc12147bb85124292121c28919ee4222018c0611dba090c844843f22ee509c849906d086e00c2121c0611dba00ec0b4842703fa014c041c08327a21dfa120c4a104fe4292018c0611dba00c40fe805302da020c3bf92750a1e3c4c11fd1c12111018603193da806f018476e8037211208fc83e8ceb213618d430481f9048221bc7d5424180c23b7401b9089047e41f402284412be108fe120823f212509066f080372112018476e8069082e10b490a909a847f090c7d5803f00c23b7401b908903f2509c1b5909b214a08fc42e87bd10ce10bc99a423f846a090411f90a11ec6123c972424380c23b7401b908900d2090c8498e8123aa426a121c0611dba033c01b9089052e07a41b5828e80c30184121909a80c31eec030907c8f77014c01b908903f2090c84d86350f7618ec71290a51f5651ac21e81d28f7700c43e3916d0f7a3794a27860f082e3d8c98690a08487090c0738faa848700dc844942703a703cc849406183f218d42198de6806f00dc03084271db9018601b8061083641f2030c03700c2108484940619b66190403081f91af250fc8508f632afa074a01bcdb3052e072c3dd8edd006e424c2278de120fa35e4a1f90a104d6090c60147bb81e6424c3dd80ed1ec51eee0188db303f250fc83e861527a21eec405860f24da38cc85082352b7936ce84d84251b65379ebe68de58c124bea6d9c60903f24c9201bc1f9006e426c3048e9518e74f44432403783f2128c7d580371ec601049e887bb101631cc83e844d261a4284307803b1fc100de0fc864100c200dc83e844d2afa0a5ca1a90a90e2636ca6f0c1f920da500c7f04dd3843e3b726c7d06d042a40e4aef90a1082e09ec8528dcd08963ca47078e5f21263d8c11a886708e221cc6c74dcd882e41f46e3904904f6429483682152072577c8508e5f10ce475c4048fe09b8f08248364dc5a6be3f826ddc06b00de1ca26d9d06d20ba42b404983a518e936b62b196d09b5707c4b3f4da78b0e11742ab44798d1211e26d2c1870b6e138c24887849b47004c00781529b3b08449f346ef82621bba280c501205d362e2db8d8a9b371af444e96189b330d843fe87ff22be1e948a4815f0329322e6458f76930f0d744c34d97807255ea6c9c3712cc536460c4961e9b1f180c9884d8d862e5eba6c5c13f2e6932f601c8cbc9b0f00e4a1e4d7f8072508a6bac03927ed35ce2c694f88043004c010483b871a20ea1aac6151d9106be2d781ae868f0d1c1aa4d718072503257fca2915fd2f563ac8bd493ef0d0c4fb4d6f8d1a50c21b5c445269d09261b28248848f0dac12341bbac9a06ea6b4c6532b3535962d295ce8f330e543cc4a93872a2a4a6b0d707242d0d3e1a796309a7b1d4cbb7471586ba1c5268ec36f2a5d2aa62d295a68faf16ecb9b466d870e1f5a1aac3550cd9298e1c1881a944b1ff45034a1f86be57da50ac3930eb60a4a0e4c4e70a09071e0e381c90e3e0e4c1ac485587a62152440c0af1101283e1ce835893e707140e18d731ade08341009024841f2aa40fc820f1de527661c19593265d273e18982a92ead268e3d28979909e26924b2c3810b3e493a35dc3610706168c4b283ad01ca1aea4b9c9112abe260a498c385126124f61b38d2292631d54bc4474b8b661d2a479cd650dd10c461ca831091cf0a5c1d9874f11ce277c49b84c112b9239e1bf82971262276400389a306ba57aa470c4c713fd1d260e281c7039236948258da728b91a6636386c10bc114461b7875706320eaa186c91113520c34190810d1fa50c3634c8757135224441b081c5038614443a48d7f101a239c6c687ff06191d261cc89f28a2307140e485110df625e2288c6990eae24442bf89a9003a0d846bf97990a22239c49e874907560eb4b6d87b11e711d2649e97991afe1d5c2bf836103861ff43ff880522be1e9444f882711e606b48be85c30236033c25a8d868a231d5c4d489110d3235fc00e83a103860c343ff876114290c363ab97110a221b6c1b081c507565b6c18687b10236452449b46998eae26a44888699072e) (ReplayFast.packedGroup 6 0x426c8368d8f1ba500de027909b006e3b7401d80371dba013c84d802f20fa015417e908880ab0154849802f20fa00dc76e804f2136181c0748fab28d64294317866110ce475ca308fe080ab00bc83e80371dba00cc027909b00aa219c8eb957f19b50156017907d009e426c30392bb0cc24224027909b0c6a046201bc037009e426c02a90890c6600bc6e2907c806f013c84d8037207208548364037806e4a0c8244059a0ba086c8364055823200de027909b1b8e00dc81c80552cf6422202ac02f20fa013c84d86350c0e31cc32f4037809e426c0ff803710ce020a01bc055211201a4017907d007e013c84d81ff23ae1ef466d885d08d208d4047886522da00dc8508d0f00b2424c9b395cb1ec501660f4836b25b63eac02c805a806f013c84d81ff005e41f4303803f0f7a075442e91d719be336c01b8635037a01e41e193bd0d0611cc06584dd05565a84356408f809e426c041c02f095241f202ac037005e41f4027909b03fe01e46ea805501063c4c04787c71c5d023e2d2803f0c0e475c3de8cdb19be217422e858109b60f7cb508556810707fc40f87cd1c5d0156017907d007e013c84d81ff03d9013e7f0804f2092015481c8083005e41f483681fb280501567f080551dba4f748448083005e41f427b804f209219049f5900500ca010c046906d00aa3b742279093010600bc83e8fe1007a05ac04790a909824d62047d06d02d6424c0279049011e41741008713215a024c2e895ae811f00bc83e84f7007a015476e80831e3a577c50691c30b821c4c856408380aa3b74017907d082e106c994908880bf0b344414055a0da013c824802f20fa00cc02a805f0f960c3c694405f809e4124017907d0066020c02f88148107013c824820700a634bc017907d00ef06147f0405f8f0e34a202dd0490c76429202ac02f086241f2027c02f20fa3f8402f8edd00ee40e402a905d04f23eac027906d08621ada02ac0772072016c02f8edd005e41f47f080e71f56509c844841f00aa1adc836407780be3b746eb807720ba03b40738f631f56011c0368d7480ef017c76e82790105016e02f909300b63b7202fcfe10c92375c6b8903900be3d8c03b8fab011e0394849408f805e41f42279379214211cc122802f20fa3c6c30c906d21520b1c27d888280ef017c7b1802f20fa019c32482790512417485280772126113ca1393792112428420d887680ef12840e9405f805e41f46eb8d7120721854033864911b60e541728fe10082056c03b827905120a043b293df2732022484484170262401402f808e82b7113cae540779f56019c849807702b6074e8ea908882b7401402b802f20fa375c6b890390c2a192446d82e51fc20ffc20c808f8e521e6a03bc041005e41f46eb8d712072192446d80671fc241b404790890832500c106905d04f6090a02dcba104f203cc82e403b843e41b2017d06d005e426c02d8edd087600ec82e8fe1043e01dc81c861f27d24124317827b214901de017909b00b63b7410f8077211210ec7f08dd71b2e41249d3849e80ef3f8402d8edd005e426c21d906d043e4e9c698405b80b640e40ad9089005e426c31980771fc241b410a93e882b7016c81c8fe1005e426c03b906d042a4fa4316834a823347dc8244077808a00bc84d8417084a4224034808c80b700bc84d805b084a10d48448bd92125016e02d908917b2110408c405b80764174aef90a10c524e047b18077008a078c11a802f2136016c849906d0c66180c32d886710ca21cc8b69311094642947d5828920920824717411980764174aef80450c5207949c09447243e164c24d86d52f0d016e017909b0c6618a401d905d27023d8c0228fe1089657c4941808d1f56412403281bd00b6401203bc46908e2487c22590928077056c08c803b207218a402580771f5600bc0e9844b21260874a26908903ca0af40f1915521361094031808902b241b410d866310d648b419483a3074a1c6435e8adb01e2162c8ba91ab032d0876017803b07b640e20e9c02f007640e4314804b288e48bc0f2415b823200ec81c862900ee3eac017909b1fc2375c6ec95bb088214b41a590a50caa4124102815b212610d49c384ef0a1e41b40b5920b2465056e314852d0882487c031804b0902022c9c381750a42138c91b932a823300ec81c80771f5600bc84d8edd023210ec8248edd2136014c025889101da180c7b190a1092609949564119805e426c10e8fe102b642843018119214a18bc0e990890852015432f886d061e4ce20e9c0771f5619540e9411982b64284017909b00ee3eac7f0864f20da046484481d38482074a08cc21d085218cc08c8d30848310f496d415b805e426c10e803b2072056c187886d0482516c8494241ab1a2a0a0adc02f2136087401d90391fc203cc8498cd31506422420b8055267100ee03b8fab005e426c7f0803b0422056c25590a10482219c3de944f10ba3d8c11a804909264ab2120cedd2136084422482412111112601b90492136084422444ab9dba00dc824909b042200ec30787bd10ce090484484498caa11249ea862f0f75112620b92da848310a4a28415b806e412484d821104821ef4433844902b64222224c06d280d0906108944f10ba183c7b182352142124c972407780ee039c76e8441089609020adc6090c66197203bc077207200bc84d8fe10076))) (q (ReplayFast.packedGroup 6 0x1e0e96985270dfa4b6a2c0ca3b14220f1c1e48939030216042d787f30f621fdc41087fd022e0f0c4f684c50f2611dc071969a8eff1ec4b7a465f81b2197a341c4c50d051dee97c81bb297249223a4c11713d919060c083c9078e161ca9e863a822f190408b84b5099628043a48a3b0d06244c3a993431ada26123a4c1170c8212d42658a010d0633a4489470387da559208bc7030e92045c3bd89b912711dee3208753070a2804b8b829f12c51d263a485d08e970abcb0747498eb228ea381c11712264db449c46f5855e395a266c3e5099a1af4ad894a70cfe223c92d46b7a4a61a24349c8a5104a11f2320c6930c811ab62da85910b9d1a4e25a84cb13c228041e183c70d2616245644693aa56244a341c3c3078e1ba42c48c8e8cbf0f141e385ad23fa06b2307d43708ed045e08b84cb1402045c26584b50b5a161c0c083c9078e197c3074117822e174232ec3c9078a1b9428d415d83020f241e385570f7206aa08bc5ad0ebe045c3ac815d122606044f0868309ae161c1e383c91a220e0c32e8a1713ea4554a55897b22be1ff4661465d8302278434184d70b0e0e0c1b1874f0cba0594ae4863a8cbb0e0c3a78d2b06360c8432e468387061d3c3d887ff0356059431d465d935634dca2089b68c770d8cac0415d8e9e06041e483c70b160dbc3fb87f30f461ff444e87b11f6242ec722872d24ae1af431d865d02460574ac089d12f62275232eca4903560e0c4f2463b82be29244d88919138917e62c788f6822f045c2fc84cb254e045c4f045ff87920f1c2c387f7113a494c4c245f98b5a17e425d8a008bf306041e483c70c1e272c31d85ff0bf23444416460f83020f0c1e483c70b0e1fdc410847701462784a3e860e822f06041e48383022e28cc50085ad0cba369a2a5c58f23e1045e3a784170b7a1d6408b850f0b62152441b888b0b5a28ec1b1818107920f1c2a58d1109ae28442c392cf1401152e1c185df0bba22bc3d887ff1bbe06ac98c9580822f1d643a786831442105c2de800b00061a4c2c1854b107220f43cb886d022e105c1e185dd0bb20f147eb8fd5087e196c7ed46938b520e0c0c083c9078e1fcc3d894aa8d070e0c0c083c9078e162c51085a90fe622bc3d881ab0236145c0ba94f111d1198e1b096008cc3162c0c083c9078e16b432fc557070619763dc94aa8c834a9c4f0463b9c3a183e307861f8b16161c481460f83020f241e3883f0ef217fe1e283c701b212ba2fcc18107920f141e389f50b0e16b42f9c0d9290220fa2f5c6bd2d79179625a85d08bab0dc494642b985e60ae22a6ccaf16625c54625446788ce14b68e8893c8a43161c3a8802489f73914b138d5e89af0f1c1e487f2899b164c8ba88a71e224e3a255cf89191512a60fd9294894716d416d81b489431224b83449f8b42168c5c14237866608f411b8c59032d119e2bd802488930d7c49843dfa2aa135a1eec37b03410f6e115829487670d148ce43a59e2a080477b43a38eb60f3a1a5c7590e890ca6194834b1486044c552434b821a0444587432995de29fc0878c32861f19140f88f1a809f0b342a64015802a013a186c015197d0c1e00a8bbc8607005438142fd802a355a174c01517fd00b600a802c800b00540024283802a0a0a173c01516710b6e00a8afc855700545784265802a35a2121c0151525090600a8a84843b0054518420b802a17920f6c01510bd075600a884283a700543cc41c7802a1bd20e2c0150f11070e00a85fe805700ac00ac961002a27ca0c2c55903690536100820d1dc104661ae893081cb1be4a5140cb8b224b52047c56722cd020e1ae89d880ef01f43bd40598eae2572011c4c1212900761bb90b4802b00541b1836d13be0a8c4c14015802a28b401189df003a54dc2334023802a28b401183710299008e00a8a2d071e54a200ac5f90bd6071402c89df00ee00540c3837522aa020c3498943130628e44df87510b421d24011919b07660e448379651126e0bac96c4023871226ec65d8dc9047636bc17682e70ff1005602c89df011e0a8c48880150046030c4c180ad1a1634340e3919b14720ecc3a88f64811f24440bf805913be17e42f581c5002a070c011837106e626a434980c31286260c4b989bf015a1e8c1548f611ea23d5c7a9823b05d21fc203bc5f90bd61a444ff80770ea228e40418911234e02bc6858f61038e0c1c1b989828107061c1ba81c680ef23842be8077030e0dd40e38a390b42170c427889f0546231a03bc9ff12222efc4c1837311f901662be82970eae266c1d085bd0bf217cc2f5837f07020e141c189bf147224dc4a1871f03125c144e980590619016e1b9952880b30dec0c387610e3e232c473919a80ab0e743a540538afa1d5c66c404f967254c2023c8931f4900de0ec887880670c0c17f8358806300dc019804b006100de9ee8037238200ca01bc06f180100ce6de93dd0066411403a8d75009e011cab94033a0e64f7476b84311fb2014c019905304064ce416d877f0baa4f3a019d3dd1dae41cc7ec84f7006610c401b88150f0e34a48324037806600da027cf1d04f23e7201bccd707ba423c23495b8805f013c84d802f20fa10bc01b403babc206d201bc02f20fa00ec01b804f0cc6426a01dc04f2136181c43391d700ed00de027909b00b200dc017804f213600ec824820b1b9a3b7201dc037009e) (q (ReplayFast.packedGroup 6 0x22a4403802912ad002619786110eae14bc29d857d0bbe177448786f9005e1b9c44a879d0b3e0d8c0ac83c307920f141e380091252249c9ec89211c5622743fb8db71b6211040bd4009801600241e483c703020e0c3fb815d0ffa04b417783aa8c2318443cd890f1016168c50a89249017243c2db857d07920f1c50a89d1139624942cb915527b206044b7898f0fee1be41b686c9113a1cb43a79463033d1e6e50289e50f33165c9d046b7861a54fc015461190d6254c23eca270a5e285a197ce1d13c215f419785a307061e6a197d31f014647a419d8e1d23de15f41979559127e202c35b432f8b3e1d5c2be832f23d20cec98f8a012d6202dc1f2847d125e289c2dd82ab036911f629a89ec865f0f0c1e483c71b6214243fb8d9a859b0f0c3a8832f144214bc308847d13ea20849ba91ef139621744cb8975070a36c46b1829d03ce23541668d9e88fb15f4399879923de387498f80a308fa26123ccca210a5e2842308ca210a6a14dc3cc8611272621cc4714611944214dc297853527b245543a8857d070a217443783c31b62079c6cf83c51b6e0e143a88009000627a44bd899d053a10fc22081cd1aa223546e08611199921be8aa83c31b62079c6cf83e51ac625c44c982c7059a0a743c847998afa16843a88a210f3214d41e1886f124e0f946d8885c8f330f241e38181294a1e62439c0b7017a165c1558873274221aa439ce1d23d2272419d8f3b2da11e661c5879890df24bc297892a90d7275429789d090bb1d442d0857d07920f1c3fb884d19c919d635e872d097b2174453432f865e58343a885a10afa12f42ffc84d0be112f61e483c70fee060449c44a5897a170a197c8e30a8214f41978a10866b14f4508432f8ea216842be83c9078e0cbc0c0838b0fee1fcc42688af0f6212942e1432f8ea216842be83c9078e0cbc195833507120e143fb889d0e5a1af433a8927124a5af449491a10bfd19d6ab186d113690cbe70e84e30b2a1d442d0857d07920f1c43587fd0ffe1fdc44f832f0ce921ae9ba886b0da2264c66589c88da316e49ba84e30b2a061c8b2819f0a0a0674368833b06860fb45d681b5013a0712435c92119962492252c4a50e7121960e29748802b193400a4861878a0f1c2cf84ac90bf13ac0a1939a90bb209c67248438b3e12ba349c3c3078e1a4cba8483f897611da23ec3c3078e1a2423e8825114a494c00f875713c91ade1e183c7124a247449487570d6d20568f496b1102920ce05b82ab0e9120bead9884c902f0a741c195c92d4d205698f833d016e5714155802b067610140d847498736082c0d8465f853a020a32ec761060106161c881852741183e3aa83aa8be710548454487822e28ba23cc11b25f1045e32f85f3102a205c23c8487022e289c2d983930b9a54cca94858f13420dcc4fc949712f9045e2f98815022e1d24a9689f08be711e4307865f02fe16142f985310b4e135c419881708f2045c49390c70236197429989b5296623422f9c60f0b4e11e432f858502fe135c3d885f30f46205440b8117105e4cbcb3b89b52a1a264a417c60f0e9314c423c465f8c1e197ca9588168cbf11e408b853111fd183e2438a208be70f241e385a70fed11e62f984790c1e27946bd89d08be7183c32f8a110e92245c95384b502fe16341e483c5078e1d7ca4f8deb0b3624fc2c585f28e9316cca4f465f8c1e3874a918a168c1f205c307875f0cbe16d4a9594911211197e307865f12563874475465f8cbe4a9a307c60f102e4a9c49c865f871612d432f460f902e16d4243875f254e527c6f584b51412163c2d3860f13e9187e8fd84ac8c1f162430744a5894a1e4a243c479090e27822f2c75f178d121e1e18117090e11a42f287490ebe41fca85923f07ee4274022843b1dbd17962d8874f178e179450a874f090e11a408b83c3078e20bc6ff950b0c3e2b2447f89090a7e22ea417c4690c3e20fc2d5860f105e23aa307c3c307920f1c0bf80af0c1d20fe48b881f87860f1c56444878b62121c3a785cd0b1e207c50a8a04903f16c4243874f0b9a163c2c8890302fe542c4fa857707920f1c2d584d70aae1ec43d696f51b72207a41bc4610385121e3af85b1022e0f0c83f85cd2a16174424383f513ea18947f184f9215520be1c5865e904338744fa481f925237fc469481788f2278240ac4790ebe2782405c71f10151f5e9d6946b0fad202e6d2931e8ff30fcc83847cb81464e4a117c89f045e45d23e3c5b125d91eee01583f30a091e660ae86418a2e377a2c0c05d0ae911e623c811713da28042c785812a0228ec25f83850c82197c49c4641822e27b41e385b522e637ac4e0874f073633fcaac80cf14422aa44178da08b03238c2c089390b6a062423c8a010b1e045c4f692a10b9a14fc29c874f1422288402e84e30aea12042824581822e27b41c184bf0cbd11e623c87590b021634a8d84788b03045c4f68a110b0214c4510458188f212de3ac954688f31e6432087990b0228ec3dd931f23de028c08b83c30ea61f1c493891d096e11e23e3c587022e0f0c1e483c7030216bc3fa883f114e20949298477096e25c23ddc9130b5624e42c483850f374f4c0ae4641947624e447183850b5e161c3a9815d02ca19023ccc5b50b0211a408b84d10d351e2632892da8d07201c4a745818b0211a408b87490d06244c3c3c4d126d9) (ReplayFast.packedGroup 6 0x32da00fc01f0c222acc6418b85000e0e0c62183010e9e1986ae48a068c2315f45c389690c21187e18d95088c23007c64245df87022d8211fd311047e1b2a2eec57d002d155e4c886bb01c603c4af943c18ea21d5c643401f99662e1c00f8ab5078217742ab875b0c21155e3a7855687830f042eed4cd156a177414b8c19165657b45eb45dd8b4652742ee401f956a2e1c1c7801f04560a8ca50874f196e34cc672401f970e177c65b85a318322f5c26087510afa170c4278851113e1e3c00f86872d3e328a308cbd700fa0dd476f94772c8e019434a8c6a8bbf177ca50874f0be732dc6fa8b2a8bbf32dc2d187510bbb30642eccb2b2aaa4a04ad68bbf096a132435e867f194614f464b95b11955155e14b85a317ae01f426080d92ce203ec635878b24721bec8af827b29ca06a227ec2af2a31137e3ad974a89af22acb094497873633fc0da8487825e082a23ec3970946026c97143cd9002495a1e4c2ff078f04041e343c58afa0f121e3c07102a50f1692991cf12a90bc61c5818122be22ac17887f086070dc41578dcb06050f0ea428770877f162c3d1889d13c6570a1d1c57b12a90e4e1519292866b0cec7b543038f6222bc6ef8a490db6046c1e642cd8ebe51da0aec6510669002e18188648007176400582cd0006121c2bf817f07920f1c1b783a3077d002e1e1839302ba0f14477814b00160b344f082d713810f161e184870a6e28821e1c2cd0006121c2bf817f07920f1c1b783c3078a2804510859d0fee1e8c426889d1a6a4e242e143c5890e167c001836f059a121c2bf817f07920f1c3fb87a3109a227469a85c322ea1cbc05184b50d7a19fc26f43c382ba0f0c47143938ffa000c243857f02fe0f241e3881c82bb057449c400b82ba24e400583930b7606d416683c50eb617cc864400b89fa002c2ee8a04801713f4005815d127e37fc27e8a27092e0b3400184870afe05fc1e483c70fea11f429a88a713e2507c8ba400b859a000c243857f02fe167c26b884f12aa0b34001836f090e15fc0bf83c70792167c3fa88a70e5e19fc00585570f5a34d405191750d7a5e1c26b884f0b8612d49188a008bbb000c243857f098e207a0aec4870b460b34001857f02fe0f241e3815d06de0efe2ab87f50f5a229c8ba83bf1421057624385a3059a000c2bf817f07920f1c3fa88a729e605720f3c11b11dd0576001836f000605fc1e383c9090e15fc2d187f5114e0b34a658003090e15fc2d183c7079205fc2ab87ad032e028c2849787059a135c42785c3096a1fd445392312b86000c243857f0b460f1c1e4817f0aae1eb40cb80a3059a135c42785c30bba11c42ef89cb02ba0e1c4db89ef1232079c4ba82450eb640ea0aec003090e15fc2d183c7079205fc2ab87ad032a057408d815f02ea234a2efc6610005177624385a309fa0b34001857f02fe0f241e3836f0aae1fd426b87ad114e213c0cb91750e5e170c05193890d7a0efc33f84b5140a137c50b45d989fa28ea005c4fd0016121a23ec4fd08fa121a28dc6d52d7913f624382cd000615fc1e483c72ace25e224bc4870b3a168451344798daa2462166c4870ea20b3451d43a38b3e121a19ad1e5082a01bc45642cd892e13f424389e1142a28842ce83a30db60b3449c847906690b36243859d07920f1416643a3890e13f44f08a151442167424b874f078a0f1c6a683a312721a7499785c10c3d125e27e874f0006121c2bf817f07920f1c1b789c10df6544491c92cb0aca166c34e87f709ae1e8c41681970146278443084b9096a2804a508741092e46da27ec757090d10f637e86f303850f0e09c88ee866b000c2c5817f07920f141e38834865f04ec09641178b7207140dc4003822e000c51742cd82564cbc163d24b0a35000e001891283af3bac2e1412d816e02f401540098b2a1c0c0e24003859a000c004400b801614f429b8a17142a2822005c8e911ae285429788d88013002419a88e2801300243ab8e1d13c1002670e800911c6150429b800b144216ec36886f909c604563eb8524801727c43688a2680134dd42be83c9078e002449f88e913ca26c40c085a307061fdc5124009a6ea00242be83c9078e04540c085a30fee135c3fe87b10016233446c9149265e145c46486fb005d045645e8537125d002e29b89d513420c8431d40098afa23bc08d859f127205741c189e080070b340018009142247bc70e931f014627842be87570d261a244c24003859a000c0058a3a80530124951400b92a62782001c2cd00121d5c1b1852f0a7613bc23481590afa0f0c0058003079217741e3812d113a228c45288a91062209440381d709fa0cbc08a843d1b9e41ec01487f7289a16fc81b8477058e36741d7443d887a18941fe957507e910f62be83c307920f1c6d887f702ea28842d1813912710cbe2ef83c30bba17643ca87971116219c373865b005e00a4357832f0e1a41fa197c62507fa595c36c402987860f14843907b005242620ebc53b0afa0f0c1e483c5078e1af436484f90d6a358c7eb87f70b7e11dc7ec80a3087a55144c9412d89de11a400185dd0bb20f14929872d1c561af427c86b51fae51347e781d70f7a219c32d8fdb005310fc91f4009865e18443ab8009140a285c8aa93d9131226c471588a9100e00a44b34009865e284419786110eae14bc00489f922aa4f644be89a11c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x325c18d8381097e36143ff88030f4a1e3c984869916550b860548095003a0b8436583c1053a212443296a68783306c23287fd22be0f02365cc1906c60a7436587fd22be2f542ef88608d970eb45ea85de85c3007417d80a9012a1b2c60c82e10dda1ffc3d2930916551bb614e969b196d0b869ec8cff019e0a7417088030f1e1bb4051931f188a32dc6ad8caa8ddb03e425a936c8d97306414e885a8d3333fc06787cb01f10bee0548095003a0bec3568ca318322f543398c6b10520c6c40396fa85f702a417d809488cb5a6c14e8796878311945a442fb9946560c60c42e1875e5a6c3eb40a9812a00741e080a90d5a007404a83c101520bec170884506c604264248109075918ae1bb8a0a85c306248aa8b2b108a162cac282e1070a07b462342e18b1656148bd86bd188a0ddc8c082af05c1042608487fc85f70254422801d0782025405482fb069f0e141c08c6c85f700741e08095015245541b183ad0ffe227c3d287fd1156287465b8c6b165616aca7887390d42162c47c966f22ea570c36f869f03bb182c0e5c6cb110e2072084d15f10922182054c5b3073a02a43a7946d2a72200432586f10d4a325c0e181f10a7e1c0a054c0a90eb220045ea8151200e2d6c03f9616815345541ce85b30e3e163c115875917aa51b4a9c86f1048207c4347884501520e0457d858b2b0a309c1bb8d9103b65e2c137937707e20d3a054c39d0eb251b437885b32a72090434781f10d4a192c0ae86db17aa20048aa8363075a02a488681090b16160c3938b21043a443a084c363075a1ffc3478bd510021d648aa846922f61af408481dd03b65aac0e5807d1e15072e56c81cb1761042634793c104d618ac2458698815309fc04881b90236042456c858b0151042603e83251e4102a63ff87a50ffa1f9456c8bc117625de47d8807f06360bec05280a902124dec79943c1812a00741e088670d5a02541e0801d10ce21143768849870a0e0c5c446ed99460d8c1d687fd1156161c66c917b143a32dc5c386810d0a54746ef8a670c6e1aac37688491039219e2d988670e9e54e46518b870d3a03642d6845d09760e0ca5b94aa90cf0d8c5ea85df170e241c63545df8706177a432c7fd22be2186a558b86878300746b6809507821ab44228b2b10bb32dc1c2971719450f066b6839b0b6a21743a7946d2a722cac6518bd50de209042c586e9015e117425d8c6b03e21ea43d388250fc6515c23b867f0e4a0f4cbc583c1188921765ea8ca318d60c6c1c08d1f19d22caa42dc759108f5c1482f4845853e2f5a420c68b106b21d4416483180fe36a2356c753196d1a663ac86ad1655000e0018698801b000c006476980061da23b9c0030ee520b600188409043000c423481f8006216a2f0c0030bc1207600188448ec7000c3b1476f80061dba379c00325990f0608689ce812b2ad41e0809519091196b7a8c1a867303c4b1d4095803a0ce4595858f0ebe119404a84cb100217245c38cb72dea1ec43d28db91b5a32aa04ac4650ebe0e3c2c586f3170e32dc64b838b0b5e5bd406c807f097e02543d882970f4a0ef47228c448de71d7c5c3838f0b66331cb8086db192e31ac2d680d900fe12fc1e69671188a0a5c1de44658ebe163c2da8e21019e5244a5085cf096a132c6558c97183236e403f80ad10390ce619c874f165600743798ca30e9e596405787a322be11945c38cb71492528434b80c918321a240b28f7e88cb0dbc2a7869d08ca2e1a379c38f1b26528437980af015a3022379d1df0d2e03247b08f41021a2a4219ccb2b003a207c5c38339196e153c34e8ca306de11962d680d908c90ce6001836f02fe37d41c586f30f461eb43d5915f115622a4a708ddf2a3a45d4ae186370cde182c35586ed111a216c0df81c10671207e2da875f1b2652447f1810d021e30f240ed14d01ed202e08792fe9003163c26594d48feb453c69a47bd8f2651d407b4693a3161e4a1e0c01d2a56321200fc58b1c8900766598ab509821a4c3ab83630afa0f0400e829d0b3e3394927884f10ae0e0444f8807145225441d786bd06421ef4622401d8d261d5c1b1857d0782007c60c8ce506f6213c42b889f100e5d4416b867f1452007465b83851262332c14b8c4513ee00b200ec2d7145208ac0c4801d188a0c844678bd68faf0c8462346938d263212170c03905c11ef61bc94ea8f37082cb484449853a11221e0c3c115691abe42788572db655aa1e0c6930bb2007c0c483c10e3e16ec1cf92f92c9a2cac3cd86950d5e1e768e88ce48f37555c60c4695a7de46040a945d98eae32121e0c18907821d842ec8ddd190a1e743cd8695109e215c3d2880706820b5c635918118891e762be8b05165a0d8c2608931053e2b623cdc36f0afa2fdc60d84c112621e5e14f8b988ee3368c2cc46939966007c349877115691e564278ce48ee316ec86492550eb6033412081f10eb614f4381ccab043a1c72349cab5003e1a4c1ba81a70c2215f465b85a117ae01f426087710e06170c14b91cd10a2028cb36470389a61c0c76b4771803e1d061c889bc8e0701f45eb46938d260a8c1b98b2b0c2246a442786948de74c24b2c8c088da3028cb9d41cb97922e9cb8a82a9062e2f34a6d82e707e2072c31546bb898e328a357cc4506822caa2ecc6110bb11a563088ce48d27184460c85d98bb2168465b46118ea2) (q (ReplayFast.packedGroup 6 0x232c24d9299017e133a129c5bd005210cc26a90950ec21be42db805d073a490419483df09d20904129887d8a56223c9a642538c02143c09f813d0a3a5cbc84082530bbe09fc06f9573002257c2129c22b04a63004abc887d0515094e6de82531f3a02347ec88e920ca41cc20d947287bf14a4292813d26990ca62de84d51fb20f7c1944783990230c4b3b8b0a894f04e42dc8782886713042de84d50b72129c2199094894f13042de84d50052129c47dc7612129129eab1890f094e3f64194853b0a822ac247bcc7d186224f458548eb8f62457c3fe86828867138c3b081158df20452214c4290866107447d4433a10610cc76a4429a0e241d42148ed291d3514c0228f9c91c7062cb5448e18df21d82446c3131ad5204e52b86658a7a2e02267c665017200aa253c4c9186e325499f8c7511122a9a1efc54121d50f76229861b07f90ae638f822b141d066e78b90e3040643da0a2c6d90e3100a68f78028826702d40d040bb8b46576202dc8cb1c7500c6269802280530dec0148031027a02ea018c05b0df200a4295803100de01a4007813323ee23442de823507be455401783dd180213041fb825b2006411476b9073205e18fc30a82b88267016c37c837b2bf200c405dc13303a2066a018c6f90b6e234429484eb11a500a602d86f90b6e0dec2de91550052130426780310336067c7ec80bb28a6156c8398525094e01cc0458ed680631be42db888c8053455402d86f90b6e0dec44688e30336067c05d855b0a4a01cc0e8803100522382018c1450df216dc29284170982425483988e90e2600c40239065212240bc409904491d3521c22d48e7a0e63f644eb908c91c74554913488d911a14a2470d4210e3123662638c7a91af5e748fb880c91ab586435e8a0291a707441ee48cd919a1e12468c55b28252336a6c953091971a3c34681c28ccb199401541c5816a0712464c6670cd2070a332c66526fd071605d81c4918f15b429248bd9c5631fa45dc29f1ab1226e09f9414864f0d741934875827a21d20e8c0b503a1224609e8527111f01a40b9488d86f6156c0cf488b996214ec64d482f8b4620bc2e1405ba2aa16f4269805a910b0d8c49848838b720e6c8b381b50286082a43bc5790af62de227ac4e309e921d6099802a90e71d445c7486f826605d2435c7511579028605a80a10aba0f72433c3171315219655a853d195521862648c96862307d4188485d81b2276a42dc4cb07ca114a424c3c7051521162bf911a906b0754bd541d1817600aa0e7c1cf03a21aea419c6f1048120a61c195c88bb7215c1ae85da890f388424390c68faf194c38541098b161d4c3db8dde8007000c0848bd7053630623e5cdab03a904268d081088d070d8cb6d95808a43339442788572db61a0a232d65923a214821a7c39b04560dec410803b0e92082c155965b22cd00ee097803a8213000c4228c8480b71d84011401d86ce065a001c109069e000c232805b00391e5e2f393708e07163c2e284cb0b0112760328156803b163c1c7818f003a4a9c3af85cd099654542b185650be65ecc00e849d0a0a0fccac4449daa9212748b886ad808a05ea2f9c71721861c7202dc109071e016c00145df9a5a4a62232c109069e063c001875f2942032423286970e063d821f7c67f1c750d3e0018109071e1d7ca838b2a82bb1d7c6f54109803a000c0ae8c850d5a0fbc1b181090b1e0d8c2da839b2966459c950834f019e12d41d688030f1e1e5c07d43ef8d5a21745958d6d0f9505765ea8ce902ba32142ef8b2b10960d8c5c39601194505761ce875928da015435281d503e200140ae8d8907de021c22b40038be632143eb8003170a0e0c1b187ef2bd5000e3eb8c85003a20a465a83850ea6286c1b180072d36310c3fe87ff0b5622ac3d2889f0e7238ac350869f195220cc594817f0b16335469a8fb122ea029416280030ed61fc2419d1ef23d24c7c60b833d2b06571465096b1106520a6180874f10520e0482c8c68905320a4594858b000e310c1b183ad22f63364b8a97170ffe1af433f8ca919421e9469a80a32e8920a60038c430b760d8c8b9800518d22084b5883810626305c65083a729fe19ca3ebc7d710523212416c7490ac64e523ebc7d7190a15f41b184c1126232da3ebc01d190a16ec8b987d7070231aa414cb8700b3130402c482186f6592240ec83526211f5e3ab83630fa326341d647cb98324d0c6514727825a4732308d1a31c5517ce65985f30e4e18443cc8b8718322cac05684c101b21fd235dc76f10411846393801d0be61aec3088b87183227ec59546118d7617cc70e89530c225e642be85c3109e214444f878f0f961f443658ca28fa3303c7158be28f97551405187af81fa1e5e03c817a8e4f17cc26087270f321e5c3a796af0c211e5e2be89a5109e1e94595955f18311c9e34b84d3211e1c0e6518689183117ce1c78373054652844ad89bd0e9e1d6c2f98b868ddb26943d796b48d9715f469085c28d3358ec3d846938fa220b212cc67f2e750946128825906b1119623280b1015e2ba2232cc09015a2c6a1e0c5b32a721a7406c85ad14790bee25d80d90d25007600e8ab485c30e0c1b1972b075902a605787f4803b025400e80a905f60b841e086ad18322e1c400829d070652ac06c8c970f6a1e3c41843c18d5a0e6c3a7946d18321bec400829d18d6) (ReplayFast.packedGroup 6 0x413c1389054920f16dcb0a870929d90b0e16188fa8047468401148fd91fa3bea481c043122a2c4a1fec04507f908168469045040a414a47fd673247a12523b7d21f1bc609a206ac59f2985034606a80d10edd23f6375927291f71c7c67c48f78c2e5b92474c55925e50ade82282b720c9239e7dc90f701ce3c5a470c8e7005d23560228504918b019403494c69187292c44ac53d16490ca63c185288337066c86c82190651223e3a88cb087ab1c8446589f683fb40bc1ea8f1703fa438a1eac21307a9221e3a88bdc8fab1bf43ea487da28a21f4104962490fb40c40fd90468f9b0114bcb4783a8661492027d0731fb240bc02790908e6b0da457a46e7a11a4194104904482ab0554759816b1da11b0629e8bd08d27533c0b6816b1d6918fe2b782c28c47179c27ac5ef0cd512a68328ed7040e411221ed4250a5510ce71d852486ab4d4c68a432984023be2136c26d0c46099a161c56d2e5e0d62050c22d014106f6154810d0585029621d842f1e4900a63ab8028804702940118029004604563a79546814b1d5c01140298ea23232012c4e3277d008e01181150651008e01481bd065215f4aa380a5004a16f46ed8ddd230210f488a89a5109a213c8af88ab0f4a0d548378253095210cc01795f90e36199c0118ddd1bb6460415e844f03ee3b7c407904a88671b6c21987350d3a35ba254cc572d6a2dca129c5bd04a510f611584e106ee16e41cd88832c1a459c0ec80bf0aae2a64133868d0d1e232c13f8279087a13d21aacb0918fe36e45504329837a16f401288d9298906f60de85bd06521d820dec1ef014a138469d86f90482175c0528d3b09c2090436981db0df21c7c1ce93ef0e6608ac1bb850f0b7a130426a902f037a1a3cb2286ff04d202e413d802b009a00bc84890450d5618fc37388950f9a12a483241bd8df20af411a81bd005e424483986ab06aa1efc443912a8c1f1e3c42889a48c03114402284588aaf0ddc8c244f59192102432b445f8ab64c9a219c8e1087a1b4c0f8871c87d719443228458837b0fd43128d608063138c292807325d900960148031037a04542be832907d60d842ab8b7d1a461e945c7884f00490fae2be88c2865316f405284e10daa34ec260824108660fac284411589ea0292018c0a5037a16f408a8761065200c208ac39b0b72138c38f93ad27de082c08a83ed27fd0ca605286d50b7a5af4129c4c12e4106f62de8253037a15fc2ab8361014a0ca422f87611bb607b425883ad09d30a7c59f44b1870a0e045b3445f89c208ac2bf83771a7609040ed845f0d1e09bc05189a32ef1117e2bf8557134a213c3d286e916f90ca62bf88c484a706f4260857f134a21443c78857100e213c3d2914b2ef2028c1cd822b0b720d842bf80a506ee1d2c129888322ce07640678267052e09fc1d683af126203ec69d838102ce2a5a0dec029037a2c942bc88c2837b02941bb822b037a15f44d2884f113e220c0ec80bf04de19fcba841bd80522c64461802916322694426882b0b3e130405285bd09a606f447d4253873608aca07813924ba082c067817700f22c4c14b80fa837b13849d68d3b0512090482286010da606f422f90908177167c22e84b9095d029612980290962183c05280bb065215fc4d2884d109e457c3d2893d06825b4c5b48a9b19da5ad463e8d8b189d0ca656280d90b3e3394426915f2dea06a40f38b0a8177094c05284e30c1e12c401484c10b3e223c2bf89a5109a213c455882b0f4a24f41a096d315364b4c36d957110fa313ca8288f6814b183c2588029014a167c26080bb0afe2694426884f22be20ac3d2967709d20ca406c96b519021df462885b7023613aa05dc59f09822c0c562857901b233b44d280bb0efa2c2c4268387023616dc41584eb15ed029601484b10c1e167c26082350b7a223c0bf857f06ce2694426884f10561e9444f97a52cee0d040cb89cd153a029443e87830e5a1af436086c7058a1a4c628870114051a4e1c48a190fe21a7c3508692911f00a42588b088c1f12c461744eb8e1213acb0a44b18982094c01484b10c1e223c2bf8557134a213c42b87a5100e1ba4b3b8341064e2354b698a51246a2d7246aca53246a2d7a461d11b1595223e2be859f2236170c42b8807157e1bce18f88ce8c1f12c412986f30afe167c4d2884d109e215c41587a5100e1ba41a083270c1e138cb699571151a5b6c43e894f18c5183e2bf89a5109e1e9442b8807064e0d04b3b889f109a20ac2cf835d0b7a223c43e88c3070a5b6c30748c398ce1c0446a488faac62a3a379c57d0962269442b8807064e558c57f44b1805212c4379857f0aae2d5a379cce1158512c6447857f134a2134415859f04a612c443e857f134a215c40386f3189921f69d680cf10f912c62bf89a5109e1e9442b8807113e213441583610b3e5864ba886bd0c161bcc258850907da220a258c8c308be12c2379d69b0c7b0a7c5d444b1988242ec544445f8a1e1ccc37c93ad294600bc067869d0d5612c4259845f0c7a1bca461c9992176230a447c02915e921f609c86f9294613ae295869d07fe12ca274cb6b16a259dc56242538982094c2de843389c6135484a87610b6e1be4477852500e64d3469d42538982094a194cced16d5094e12985bd005210cc26a90950ec21be42db832924821a9c1ef887d0ab615ac27484eb027a))) (q (ReplayFast.packedGroup 6 0x26c61a2834d0566351a4ccc45d133124b61c2916a89af135c496474d87321d32246c2af091926ae0ef817a935348e437d821d0e2d07061209538837f06fc0e087f0934316c42f2499d9b424574736499b83b200aa36bc4e30b1a220c36b931e93331694aa0477b97aa1dea39dc5b5293d12b61c485ab095a5b0439d83ff00061b6c2924993853e264a4cbc997063248624cbca5b063e29ea382c36f0e090b863a9829f05c1264e18c83a68a070cfc0cf440d8a0610324c8c2a91b05263e3728d5c931757f4a78497da65e2ad248fd13508623cd2281cbc508ed130e0578a3e88ef19348fb828e81ff2ae455580ff123e1a5c53b86892a5603247b083c1816202bc52040ff92fa03fc55c8aa10e9e0f0452b8bd50ef6292c55586e90f5220943d68547156a03345ea877b14962aac057817f0b0e4af422e85a51b4e11dc26c84db07a62ac42c6821d0a050f065ea8a9507020f0455540ff89862ae2006c0ff0019130e4be8aa109862aaa3bdc759019a26bc2c8877a9313061c1bd82b88987130c5ea8a9489870e04ac18a771ada130c52543c18eb20f021a5c6f9069525f64be898915562a8455c95831ada29da4c4cabd12fa2aac5508a4b070a5c5c4c2c29f14d1260e08d87c692fb2af44bdc7531541130e2618d1e8ef716ec1cf871f0ef525e63ab8c7a92eb15f4ba8491d8df64d9448e4973821a043c61c49718cde07724b4c0ad17d5259e118802a92cb1d4459949638daa1c724b0c01712bb14dc00149518656348a4a1c5a3078924763ad93c8919f08c44b7487b853a307a428c37704562e946c847d1864a233a3b4c34d067e0b72351c325175118e636d82f186c65b8c39641cb802e000a08fc6e10395005e08f8017155508de1c283bf06c650b417882372b850efe3fe83bf2d4d00b60f683570059047e00b887b0c72047c00b87688c73005c351801710a21f4431c83850702318a31cc01710a21f4408f96a50c720d8c4c683aa8fa312e42de876100461a5c08f82e910a2428cb7b8a908ed31a8c3aacd3b0b2a08748b246a38a7a327231cc3210d450ba61ca818706f20ba415784e1250a5a8c0e1461f8706187a08fc017123a047c31c874f0eaa551c58f4639923a005c08f802315ca0a7431c8817158e558c57c83810fa1047e00b891d023e1d3c3aa9547194d047e00b8023123a16f43f58943073616e48b38769023e34ec26084d304fe414c14e8c0a8ed324743b4857f1349250e0119557168d247625c85bd0046032400b8b0117e602b446c970890f71d3caa3891d10a3005c25c8c7a8ed3213c42b87a5100e452c0b5894e8d470c6c611463986be0d84572460f86be187a25cc0171556005c50a84b90ea2329a25cc4b9002e16f430783750982134c0d38bcb00fa3b5a307c0231816555c58e44b98c1e1d4425c460f942a005c65344b9802e2df4224c5a10982177208fd5571819045653895551489005e26085bd002e045408f83338e9e151c3b3411f942a16f42698023022a1a5c04c8689211d045608a9343004629da08ac115002e34ec34e93ad019e167c4a183a2822b12e408f80170af60454199895d06be0a744b28c70866715ec16080cf12ba0a74058860f01f1045608f857b0892045408f857b0b42170c42b8807109e1e9401186e915d60b5c514411f8982258c08f802317f6008c00b85bd06ea134c0d38ed700fa2e6a08fc9630046047c570846517f9047e4b0802308ca2baa08ad563002f045400b8a56822b0ccc08a811e8667047c00b886a817702ec53b411f898e005c01185a30af6170c427889f128102ee6f78a4a802f005c3a79547017621cc00b40bb802e1d3caa380ba823b307c3aa8bfa81ab1d5c4b440bb898e005c011809901760354909888681ab168c3c589670f1902ee01180170132131c3a78701110e484c3c6889f0e2e1af471440998ea2307a00bc0230b7a005c26384d30d2e423c03dc6891699005e00b857b0b46131c2e1884d105634ec34e80d901a9005e2638017171e008c2bd85a112a2170a00bc4c1002e008c2bd85a300f6170a00bc5a30af6005a03dc4c70b4621443c7884f10462134415915f0af628dc60f845d29560364b8780bb01620ccc0d480f70c7211ec04c811f023a01ec351887b0ed124b6455915f149224b408d95fa92df0e5494649698ea22c2a49bd25315bd1fae1b08969126e56043d181650fd525a68a58361126e05acac04967a2be1e9492b893e91c7238c01549638162154e2bd855292c328544aec023183d255e9a18b4e92ab494c5a74951909e227c4a6d2531699250e426882b01a91cd61b787349283494c53b493f95fe37bc5f8493d957a14f465849398b3e0e8a381c74f0e0524de2bf8d9891130c8444440d5897203520dec3670379231e2b388c68bab0e342ea44a3872e128a490c38912411d9e014876685ff0bfc8f944b1870612c2498c023000524be03193b485d30e5417448b1871222c2495c625175909361af824c92530d844a64927870634aa492c36f21d114461c08510924304946c047ed842a1fb2361c58d0d851db60ac876c805b0ddc016491d8eaa329a489c31b1225245e08692fe90ab1d4464046bb814621521ecd245109d0f5e1ec83d70d75154e36592530d12154ca41491386c259aa442c57d1109244627086d3038505260a4934c921303b476842719fa2) (q (ReplayFast.packedGroup 6 0x8ce4ef8363110a28b41d641eb82c216f426989611a960a042cf80c7052e06240f5829906f215f455085c310ae0d8c4428807075a0e0411990b5152908ce4b082328533258450e41eb8b7a134c4b08d4b002e167c0c4857d0006170c42688ab0176137c6df85d5144e07ac6d08a94817725842be80ba850305844b0859f1a96031c13a822b067e05844b082a50afa170c42782812bc25a1a140c33f069a2882119ca7903d725843658aac822b1b9c12080cc818f0584063801712c2289400140c782c225846a580170b7a031c06d80dd09a6167c0f5969310f208cc5c6929f10a229a408a83c11ef63a9410c8f7684675e5cab041eb82c2258406385bd09a603746a581eb125e1bac481902f0d2e12ac53b41eb82c216f406384d301ba005c0f582332ac1090e90193368467513416f41eb82c2258400b80c70b3e16f406e8d4b0da61b3c2be85c3109e227c0f5823309a60ddcb3295608467258450341eb84660a044648efb14d1031e1cd80c703d61e7c04441eb82c20e6c4818043122a167c46e8299278d031e0b08017073616f40f584d3018e0a2c8f183dd0b7a134c4b08d4b08aa51342808a68818f08ac11880c7055907ae0b085bd09a607acb5982ac83d705844b080170b7a167c2698d4b073606242be80030b86213445581eb03da0abc121928505330de450d41eb8d9e003c1cd8da32d5a22b41a6833f045608cc5078a2718be19e446484550956513481741b78ab6537a0b0c2b302c235341cd82d5019a09040f8854703d616ec42393ad25f206dc84e82891b46022414c8a3482c305843a5885e878f4a141214167a2aa0a920b0c883052e0acc8378ddd057a0e6c0c4857d11fe08ac498917f004616740b380cf01b6037413c8695006e412c803903b05d607ec52d84c102c1059e1cd81b10f920f1c76f8fe320960a540b387c5277200ba47fc2b31106364c152488385663774441839b031208ac1bb917f27de23c406d80dd041600dcb9948f187365adc0d84883a0be41bc51a821b041a086484e903b28e23b7a432c29d1735217e4ed88648faf14dc55844f18fae1c6a159c5bd056613c43b085bb275a19dc144874c89e30abc1cd818906e24a14121891885670acc373871f25f216ec0db8695275a5a3c1cd8a11054a28d44f884f12c7a1a94517849511fe502c46484e11b451a561cd818900461a52373c6d30d9e1c3450b42b38b7a28c415986c185461d82159c2b30e261b04a3882de8d830acc3888713073628c415283710b7a1b0400186e70362355439446e79b4652e4a058a1900e2125447846c1854a0a5c42f888319e2033c13c86c107d2055435a84c1148e251c53946c1854a16f426a84c10dce12a436042b3873628c41599487146e06c43a48279008621f49618a68946f0a943e4806519e21bac13c887d14690ace1cd8a31056628dc0d84a39a3720a52159ca31054a0dc451d8a391b4652e450c80dd07360dc416e834d05660f1c14a96090e3128ee2de86d31472368c0f192c911e128e61528cf1146f09e4b398a358d8229a2518c5bd25261d82517c6eb05bd28b61c08a96944f29b46d08a7893bf277c5514a258a5e14d45524a219b96292a50ec0c9022a0f047ae496792ce5ab2507d1e3141e0a3a50dc9610afa352c05dc5c30176213a3b8c5bb073606248b381b725f2036c13a93ed0ee11b9e1518a690dce0adca3884a8943321e4b6348fb86e2256a424c34d1091002e27181890b2623ec230800a942f0904a514a1185124a74ac3411788c6045a507c28b235e46b432683468cf319e4b664a0d9666555c60f485f8736217c196820b2d22045a2f3c5e70bc61c2a504d77f04b60b7a503c94115551d463a88c70940b5d5416f419586e21c7c0ca4a038eae2a82500d15f265e2a5205dc7a5017527fe3ab8b7092ab2c9429d8b14923b25545bf419592165c0433b891d0ad200ca02bc1ad001b015c006819493f705ac0b292fe82c3058469c49f992c22a1a35ccbe724a630ea15dc6b9057527d63a88c4c93e727b464243ef9a6a570c05183ee93e33bec93994bf0dd502ee05d8aaa93df1b9462a49ed8a5e31fa4f4cda118a927963728bb287d70fac38549e387221b546a2817b2522214cb26808c93c3156452a968689731e6425c49df9b422a2a4edc53713b314bc55849d78c1621024eac4c92aa9002e1f983f10015274e1bb89c093a3232438c49cf82825df24e6cc7106322f72116c22d26fd272e36a89c989ce4caa4e2c041256908fe1c287570afa221429784c7047d270636a960529d61c7438b82b32bfd08fe1b1859d075a45ec02987fd1156182cbe087390dba08fa4dfd3d92eee551240ec66f1039267e1b1899e93770e0c51a42398b6e34ec37c821d04711d9e3a781eb0ecd1f8615483650ffe26ec3f082d08f77164c3dd49bb8ffa1ffc3f8889f2cc10e661cc86fb061704c418549b98cfe53d241bc49924620fc441b4107867a041a4dbc013001e055a48fc91f136e08540fd90f0936f433410490b6923f44b486081ff21cd02964db80a5123d26de2158435086e3c9a4dacedb02d23f72169cfcb02c63aca167cf35084a3cb2122cb4b048a2d5215ac2b529a506461c0835f074e1ffc0bf8190849308cc8d94191821a0aa40c84245839a2cf211cd6bd07bd06463f087a503220b3c169824504720922253c4a72ab5) (ReplayFast.packedGroup 6 0x314afa82b7000627b489793d9160e590c2468ce6856f0adc25544c3868a0d3405b812d10ea33d40bb42b7804208a417483790b7a45e489793d9071e05d42ad855928be05ec08d8047069a4b9402082950d3a52248d684c109a6078c49d82b7176912ae6768c8c88ab2e042978b868607138437c8d3b0d4e1a9412089112dae1c62159d6df0ced08a6114857d08aa0acc573852f0a762ba4571830319da2bb2159c5a3108a12a415980030a5e2fd41b884c10b860ac4427838714162fb2159c021142a1bd415944a999da307a22ad55708aa12a418189548953000c23ac52f1649115611495570afa0f766768b32845308a406283c1aaae2b2a1dfc29d09625a9a1dec4b107590db6380889a8607138437c8d3b0bae0902114c0c516990346068822885fb5c0c53142b38dda2fa2158c4c1105d0a6609589268503224c0fb864908b109be0c688ce823b55149ec9643160e055a062c0c50736008408e9059022a0b7c3b4826f28e21c6438e86f70e7a236c152828c846f0a94b5641158d9e045208ec39b00422a7c010811d03df04dc0ba411d804209bc1cd9559018a000c431857d046e1b4c0f7942f20de40ec297811d042a07ec84e8a4f209507be06281ee84df05ec0104253a2ce08c4954423785be010c0f1940b0bce1c6208ec9a510ae201c42787a5023a2e5a119cc7d1b42313a08ed55f023a557c14e8ad2823b2b445698acd15ba0e24b5340c5873600848ad84fd21a20084062917927b22784aa240c5804237fc001859d0b7a04742be84c109a603242e18f5d109e227c11980c5046e24dc57c4237815e25a2119cd4f194d04760108dff0afa2834062802113c6338a062c0030dca0e2426097b88043047406285bd072600840f6802d0ad2376c3b0867704f61d32010c0c5126216740ca80210466352c2be8a570b8628044264233818a0e4c0ca802122aa295c55088451495072e29b8930832b14dc49880c5804203144b081951406072c5558a5714ee25045df852f113a229c5258ab122be1eac69b932f127d0656062869712c2005c01085bd0466063c5558a5714ee2ad42d186891a961b2c435819502a22bfc269812b203d08ce06289612d1e21ac5558a4b177e29da0f5ca1512b9058623088c8818b4f64062811d8e9e031c01480d5aa8e280c29b85d8818f0dc4a8940c580420354062857d14ae29dc5258aa106da0e0c1df915f2292046c0638abd12162a544be811b0df223bc0178ab1124a0bbcac040c787060efc11b81611529031606a80c5018e047429b8b2a823b1fac29b8c84818f008408e80c581aa031c2d181eb15d62c241b680c50e02505408d8adb064a249a0f5c7eb0a7a31fc36a96bd03b7150463a40c78042031a0b0c3950bd10356010968f01aa15f455e8ced14ad035606a895c823b14dc5c340d5ad1e035429e8cb10daa045eb5e85411935035601080c7022e14f418180d518262fc42c98c930f6225da08bc5411186146c58a40d58042031c18180d50daa164cb5e8c930f6225dc2a08c5a81ab14f42be8c6512ee1ec43d2954a818f14f45c086d52d7a15045bb40c58b461fac1c18aff0c1e2baa05dd1470d51012693f84748043012401080bb07360e4c014871f27de062411583772ada04540f68023018a045c17e40bb80920e4c05d8020818b0e6c0c4822b06ee55b41c9874f00521c7c2dd80cd087235349f7868f03b607c4276978b092209ba024c021009225843a7839b2a2a280a024c0210e9e0314b828021009221ac9ba809912ca221caaf80ad0982571a062c0490b2600843a786d5073616f41de80290ece033416a8241022e0fc49d6820b09ce142a024c0210e9e031c9ec80210e9e012406780c501aa5c140b040d590d6047426080d5128e14f414e885482c316f4010874f01ba0e6c01480cd0d4a1a9c6a682d50512070c0f888fd18690316010874f00920e6c1b883b904fe033406240c79b2602ea024c021009200843a78d92818b0084447853d10d502ee4b08a0280934eb401440218b7a0e6c06386d5017606240f68233002e25840b08d4b018a037413c84d3145e0124bbf802103a1012602484a91eba130c53040c5818e02ec11981610daa282405d8233002e06240f6839b0b7a06c42698da30f9252e40628f9c82c306240f686d503d60582024d29f1b4601240da8563129507ae06e80db03d65da45c641eb86ee08acbc0930f03d505860c481ed02c108ce05d818903da031c36a839b022e08cc12989cb0415094e36a839b0b7a4eb48b386c10ac65aec12942338176031c1cd86d5031207b408b81eb86ee08ac1cd818902c2036c06e820b0b3200e4b0e4161845623c208bc59307e647742858da31e7502ee08b801712c2352c001859d01764dd40634117818e4dd40f582a5018e0dc4158816104164eb406385bd02c2045c36a83710562082c48c839b2d0e1d242b294b902a6030c038973b05ba0d3451c41eb91f6031c36a839b0b7a05840f582af139e53dc3a4820b05fa00ac3b08231051647d438b41eb818e05842c986d503d60cfc478820b09ce28120f5c0c702c2045c36a839b05621d24105884905b9045e36a839b031216e428d89c900ba082c08b922282c31b5442940c782c225846a580170b3e031c14b818903d60ddc0f68393126215f42e1884d10ae22ac40382330e3e1dc208ac6d30229)))) (q (q (ReplayFast.packedGroup 6 0x131e2638b7c83ab1c6c38e862703a912ce28a84b28af30d7418f8379853e0e9a0ced2c703390b5668c8379106907061ce93ff2c160b546a286290381154e3ab8c2e8a8f14d463a453b8eae31fa296c75717f513d63ab8b088363103ca3c806f036113ae098939489af008454344c38ffe253a254c5bb0e99129615b8aa0893f19f40ea4449989a0c7c5ee43dda48a1ec21e0c35509ea1b621d1c367109e507442b42518072094219bc57d01fd0aee11a83c0832b05640ca4105820a0aea116c0b904590ade0ac89608557131caa99658825f04bc1e082b7055638745a685a3066e0e8c42787a52cb22baa19bc3c118160aac1ee84a90892127c1ee857f056e0f0406285bd17be2694260884f2db61d6c19b43ef896a0fbc2e144498892127c1ee857f05560f0425284a987ca15fc4d2859307df213c3d2889f07dd12966768c04893f0aac1ee857f0b2614d4001859f094a324c4274135814604d2224c12f07822d321eec3c1056e0aac70e8aea87830f041ee85a3098255521f7c3ef0e090f761e082b70556168c70e83dd16661d6c260857d0b86213c158889f070e5e8457f86bd0bf90f7622483c1856e0aac70e812f07810f161869169005503468af818107161e4c06887f085570aac609835f86be15e415582b7078a254c25443c58556151cb8a8aea86bf14b4155c12f05560adc1af8953093e0dd41e293d719390d7e2a982ab8556168c15b83dd06be15e44a983c50a5e000c43784c319da329a155c2b707ba04bc1558e2b114a1f641ba838f137a2cfc14b81cd04964f5c5be44c3ad62473405b86b687bb0adc1ee8a1509850f76aab84d70af20f7226bc0c5025e2d5cb8a8aca86bf04bc29d835f056e254c26b435f856e04bc29d852f06be285426bcb7719e6222a1afcb1110c22dd42d19554865b036445a42fd80da0a0215bc2b705fa2fea195c59d0b462db215bc2b705fa04bc4a18b708617168c2ee42b7856e31ec17ecce10a5a0bf414e805885fb04bc15b82fd09ad0ade672884d06be0cb409782b71056457c260859f16e20364b5a81a9023631542db84ea856f04bc19680030b3a2dc4427889f109a457c1af830b056e0364a5581a90656046c2ec857d0e5a1af437d81770a121c6495793da8bb3000c19689ec86bf33941af832d109a457cb7a8c8c86bf04bc5b8832d99ca0cb4097884d22be53a45a6432d902e0cb2168d15f0ffa0c9a0e7c2d10dbe073a196c12f06160d7c14e85d9098216f42cf857d110a170c5c78b81109e0cb444f82b50df625d439692af0cfe1af409697448bb30314097857916ae38ac45c88a68baf122c28245bf8ac654e2296c12f16990ad609882b484a7131c129430b861616fc584830b86162114097955716990c2e296830a8b7f555c5fd452d902e2baa285c6fb02e108e6271823889fb457c45586411491137e18f893285330c4c14c44d792722df2185c12f15950aae09780c516ad05c69578395061600aa097c171025e05ec00280450a120996132821d2945099610e8d0484b338ec8f34137826e59a2097c12f0ba9094e29685c2825f05c42de812f04a638743b084d304b20994605425984b20996263909484b331ec14e94b084a704bc26085bd09a61674062857d0d2e094c2e19065211e213cb6d8a9084a704bc58e934315d504be0b88815025d04d62b58258825f04d409781ef2aae2fc209ac12f03de2bfa097c5bd02e2135c155839105ca143c0628175026a04bc10591670ac613f4366825304ca259c0ba813505ca0ed438d84df0cce07dc4ca426584ca1c2a27ed32b02e1135e0ba80c502e2135c1be85bd05ca0aac12944df8a1e16f426a84c128f244f4289914087e7408428a913a85570fccaba817b09aa01049c842538736062409782ab04161acc12944d782e2214c26b89c90e91135e1cd812f04164cac2b19166894f138c25343b186ba135a0b8c50b02e2243c01d83b120b2000c2ce84df098213f43658c1289fb301c62e8c77053a25621d8c171121e130a0b8c4c109fa142c01d960d000603142be81710b7e0da408383b1109a213c455889f1b421cbc62e868917d916fe5f09343187105c660a9343193d041e8b981370b7e15640b8819c80775ac401d812f0f360aaa01dc39b0e9206d401d8563020d1756b0680028b7f45cc09b882c8b331d6cb574553aaae2c922a3c0c517cd142e28584fd2aae304a28dd5571829142e59284fdac1a130a270cda122ae0c9a26bc3131259130e297800286f30d1c33e4303a7b25514583964306f20c0c67344ab915636845144335866a282a22acac11c3a2d12006c89d114e457c3d581ab22be06040d681bf00190ade001884d22be08a69978a28818b218c06241d78afa075a062c0c5056e08a422a43bf8a5e2e02196c857100e206c1c08b64845303140108229056e0de42558b4d074215f4181832d09820efc3ff8805113e209c2e185a1123912ae06282b7045215f45b88953225e4f640518b4d05fa17c42d085bf0aa62dfa17ec84f113e25345be42b784520de425582b70006130c17e8a28898712ac00183c78a5e304a1bcc379030e0abc1ca83c729d512ae15b84ab0afa135a196d40f06f20cb42cb96c703420a9426144d786be130414e912089570adc1d0822906060ba42d1857d054a307c26b85fe856f08a415b8953060627ca15bc0210452) (q (ReplayFast.packedGroup 6 0x260148015056e002415e81a9003a0c8402d839f275a02642bf8537021a0d0447c9585000624c43d383310a7a0394ab1837d050a1f8cbab81eb0c7e1af49954099801206a400a805b275a4be41cf8189056e0af438f8099000624c4072956302860df4142863f06b21acc9958894813314dc00a405b803a0054014805b0afe1fac29b958512622cd202dc01d001225fc565401d802a00a42be809913460d0200ac01d002a00a402d8ce5130a1aba02dc01500b5007600a81a915410056014812f1262167400a85bd016a0d74082857f20b214bc15581a104ca13042e1884f07461e9444f8381003a1cbc63080a3026906860148c6519ca0e041d141358cfe5d12082c02920b22bfc2ed8ce4816b06a4004809906d215f4014812f126216742de80b50016164c672884f0f4a227c382801d026a1cba05ac029025e27b4498409983520024584405b8012292a00ac015005215f404c89312236016a04cc0150b3a15f41ae802912fe13042e1884f0f4a227c396872f0d7a19fc05a82ab003a2df40518098816b00245654015835200540148931025e2a8200ac1a916e206a4004801506d215f401489ed04523394158884f070e227ca6483690afa00a444f872d0d7a1e942c98009035216f40978853020a142c05a8af6820b08b404d9742816b1c1400e80598ad61b4200ac59d001715f40148b09055631ea004c0b500b216ec00481870e3e005415b83210a7a041429b800a820b00a40f58104802b01642dd8187034216540ed80030df2138c072956f002a14920edc1a100b20cac05a8009038215f41ae80290b7a167453b95831556099426088a10b860e044278a29113e1bec254929b0e5e090433f83f1077d068602c832b00522ac425e8e2a8017000c271922308c6002a05ac059065600248aa89310a6e15f42ce8029257a170c42b88070de629a202cc1a1001200a405a805900b60c8459a8105931a0eba02cc029025e00242d1810503820162082c35d0642261c49381e7000502d60d0800906ba0af4014802306f64554bb48003056e1674260857d0b86213c44f872d0d7a25fc52b9597016a4b444c4850b020906860d08023001225fc332805a8343000c2ce8009005213042be85c3109a457c29794e91701052644f88bc8013061c38f81a10b76076c37c80e5002e0ccc91188ef08c64c7400481488667076c01181a906d9076e0d0832b035200a42de8333094a2a842be836919ca213c44f872f0cfe0efc1f281da894b06a425243bf84ca5edc948856b09aa5daa195c029069e04ba0d0c1870e3e0efc0d085b7002e138c98f849123cd06860d48003034208a629b8aa0834306a41958003077e1654014812f22aa0dec2be9769034223642e180b5109a457c285822916e10efe0d4833300460db6014812f18fe14f45504333835227ca10ec02922aa04ba0f5c29d1825070614e8a76802f00a400b8023025d002e00591e6835316640f594cd00b600a40978a1500061d6c2978ce5156226a410e40998b7a5d141df405b805204bc52b4005a68e0012014c09900521d5c02d80990e9e551c0e089f280b7026402d8552813306a43a783330132364c439409983520e4c0d4833300421d3c04c838f10c6541c44789651afa1e8c8af84f500060db429644f583520ccc431852f111d0cceb4781a8843b2134427915f0f4a4cbc57f955f17e106a60d4805b13ea16645ab41a980b627d4a6681a900b627d450a80030e9e254c57a955f0f46457c997852f187e26a461541a997ce016e02d81a9005104460888b24835306a41ba805b09ea21ac15b82bd110e01f410e887322aa069c75e83330131087602d874f043a528404c421d83520dd427a82bd00b621ac15b8597046a087444381cd064601f4772964700c63eba0d4c4f500b621ac4b283410f521e3c3a794a1013202b40d4888689eb1d3caae805b057a1d3c049838f29420eec04c8887067a073427a95190ea20c544d5902889eb016c27a89648a5b5ad43a844f580b61d3ca50809910e6557c3d1915f2dea557c3d4878f015a130406c80f905362f72259d6b529d2315a1e7c59d0b422ada1ccd6b702ed0cce0e68eca843b4b1c0d041a98b821a1a06ad20d163a02b4605405b8352016c3a780d480b71d3c02d80cd043a06a449887570a5e17a463f405b8eae1d3c0d489ff043a24c401182bd00b613d41bd89890666346c082932f0f62208c4f991552b2e547c35d89788667544437d8399255e1564469405b83520da42be874f1a3227fc10e89310a5e31fc4d48d1b070e4cbcb0087b10a8e25e43d283e5003a4a44b6880a30d9a016a10ec1a90b7a0874199874f019a353437882410eae36ac4f9421d835227fc296874f079e346caa38003265e1ec4411865f0a8e19cc4bc89f325225b4410e85be879f06a43a79259000626a4297853a835316644a994cd03510f1e8a7801c85ab1ec4ad48a7683532854001874f03520f1c5658b4d0a5e4c240568b810f5214d441285e916ee19cc1e7924d16fa36ac37885630aca0f9416a8d3f2f6d0f1e2ee83c7096611d22eec5e9079e1b6c2f884b30bba2bfa2f8cbf118a62e6a2f4c6a5043a1f2c38b45dd879e1b6c6298ada89674c243d1915f265e130406c894705362eca0d4c9a9078e0efc91c869d08ea167498487a3098203648af882b096606a22ecc065029d) (ReplayFast.packedGroup 6 0x46bc8d6863109da1b64ab7859b0b8a0da40ed821d18020ff481a84510e2200bc28b8513124e0b24843424d8aaa0b1a125c4b116ce2d3c14e81a8847f11549a18b6884432dcc1a7803b043b2ff49a18c7c83b7255c5bf4107800a3124083837523423af40ed80c50f3200140e696dd03cf1a5c81941db800a468460e412f8ce61f6c1254119800a0c02083c0050fde041c0108005023200ec0978b8a8233001408c834f03824d0c6524119800a2e2c0028369023107060028c1c820f041c0e0802083af00145a5934316f5072eb01889c838300145c58005070620a42bc8bda83530da41d487910aa21f820d0c29d0d1202c41269252826b22748af932e825f00141ae83010e9e04662d4829918dd04167db872c81cb00146244007800a001a062c00517b502d63a98b8e81331ffc44f8e2b170102560028b8a80b720a46614037806e497a029c5fb170500de15a832f02e900a60028cac8047001465c4021800a322200bc39b036a158c2ac8506801708ac1bb8851006e099a002c00b005203140108253046a0af400b805b047e0a5c00283d919c90016005802104a616f40028029018a0e4c3b0802306ee014c4e0847480b700a400580c500460e4c00285bd0ec2274c4f94017801600a40628023072600142de876113a6016a005c00b0052026407280170b42025408289f917ce275405a8c36820b005c04a846501ca0264277800b1262072c08c8a8081cb026400582530b3a005c04a8465187602d429a8c368133002c61f800b0a7a14bc1298a86812b002c0298af4802f0414005c0290016005c04a809901ca000c097859319261e52097c0e5126200a4b8a81db0052555c53940e58a6a14dc2d080e513b5046629a85370b421f5c072caa7016b164c2bf81188133025400b85a100160da404c800300a602d429e80e5025e150458a412f8afa00a4b5e86bd11d903960298b248133014c29b8a4a812b005c00580950052119c15b8aaa812b0adc05a40178016014c0028029002e0254b8a80e51262000c0d496d32aae53ea04ac01700a600140149771149a14dc2a0857d06d2000c58b86752d79002e014812f2342025404c800b005204bc011852104a614d44f9813518e9002e04c80950afe094c2ce8029025e002c15183731bea46a44ad884f098e170a005c0950132094c2ce8029000a16f43b0800b070a5c441d187370db61c6c4b581d70cd255d40f2400b80a6002a04cc099012a094c29a800500b6326c09ac5930afe094c2ce811980520f941f784cc813302542bf82530b3a00a40028134812b00a40978095234215f40298099098204640cac29f15b5005e02982b7002d03960028537157902d60298a4a8133014c584409581ca014e02982b7012a065404c85370a82000cb698c368133025402981950a7a30fa04ac029000a014c04a83a1064216f41104095816a02542d08053056e0564014857d06d214dc2a0800303ce026440984c10b86213c44f872d0d7a5af45bb40998afa026404a4117864640a205ac369012a014c014853d0afa168415b85370a82000c63f84c10b86213c44f872d0bd631d204ac3690052014c29e857d000a0adc0ac80b5012a0684260859f0b86213c44f872d0d7a045a05ac53700a502660148cec80a702d402982ab09ae2a54189899e80a7026405a802100520874155838509ae0a140e0826f0ffe227c2be88851a7a014c71584b509921af433f8ab12b622a9a155c4c1016a026455080290616295c0f38e1d13b2000a142d155043b02642d080b5004200a419b92bd0b86215c4038285043a2a1a142c0b5066e00a404c85a1257a170c427889f140e08ac05a8337005202642d092bd0b8621341ca8aa1054647fc3a08a5684df5a9c13783ac843b0e142bc8a688133026405ac285056208741558029025e0d3c12982bb0afa0e141d08029098e5ee437280b485770cc41558253005204bc1a7822b06f60aec195823f053e2cda195c18706550cc61558029025e0d3c263857d09d20462195d3c7007225ba155c21d005204bc1a78331098e0aac19543318af621dc70e8b688657094c2ce8029025e0d3c00285c3109a22ac8d08b58855700a4097834f05562dc2158c005050a00a4097834f171d0a1610e857d005233b4014911b0302094c014812f000a0ac426080d9134a0e1c3be884d050a117463e8c6305570a8c2fb4285905616743fb8519108509be1ae8a6a84a700a4498812e845338ac55841e79bfe12e20edc79d068106a600280290a362c9a0d0c005196104d61558ca6802f04d40148005002e293455683cf04a504d6002857f0af62c7a082c005189903960028b328133001455e405980b21c1202dc005005232c449e835f0a5e24c2004c37b03a24662002c0290012031401080050e3e002401480c5073a4fbc0108015035224c42ce80b50132016a05ac02915fe2d944228c548133215c403884d22be4cbc5b888bb167d016e01484c10e0d001608a8004802b0ddc13782af278e599c4cd4009802a00242be802900b604bc54389a510ae201c00e405b801224c402d8537150d016e00489310b3a15f4014805b15ea005426085c310ae201c04c8c2b0a222ea204cc0090052016c57a8015108a41645ab405b92621674004857d002a00a426085c32236215c5ab8807069e2a1c00ec7d11751005600481a9185d))) (q (ReplayFast.packedGroup 6 0x51b20a4c8332a7504f6826813b92123d5a09ac069082504ce0028ed11ffa05e40b180fe825f00145974129933230fa093c36116ae162c00695c2822b1d4c59940b7a6161114bce4009801202645fd8107013202dc5b8410780a6175205bc10700a6000c05b81150b62152c46b85970b9a1d3c6748099030230bc1b28c8d071628a415480d918fe27743648e2b113a228c8af88ab0fe21f8c0d78ddf2a3a08941138129024e0bbc31b81ce816f5b4c09a80b6822b0264010410780a6000c08385b10b2217343a78009013231ec9a18bfa820f001404c800917f231e40998107025d026602980032c1a014c00181150b224b5409d81490b62152c46b80090b9a0d8c3a78ce9027a2cd45ab8099077905262718148827b04546748053000616c409d854b11ae12c400485910b9a1d3c0c7813d2b922f9c1938afe827b04546748053000616c409d854b11ae12c42c885cd0e9e287a09dc00900a6000c08a85b10b2217343a792d519d213440ad813b0279056e00480530006061ca9891e9263e1e141f68343248e24aa09ecb4d2b062df209dc3630706205cae483ad03d6307c4868be6822b0024029800300b6243c08c874f022a08e409d800500a6000c4878b8a822b04540ad813d2a61056e0eb813b8706001409d413d800a1af418096dd0e9e075c0e5872a8277072ca74915f0ffa206c5f28e2b182102deb588173272602dc43a41358b2a138c98f88d5119a21bc0ba813d025903be78090f701de3dd2099c00517f22ee4616411d800a091208ac0052ea5041e00296ca8143239c07580f31d5900268d08d6d000a014c00180090df21972041c6111bbd0026002865d00a6000c041834f045620841bd85b7073a34ec31f83df0a5257e443a80090141020e410837b0e0204fc0b888d10265016e002865c801308ac1bd80530006061c1ce8d3b24fe4a6490386a504fe0a24004826d101a1a442cb82c280a700dc029838f27b245e41c9912f0ab229d401b805307261234287811d02e9014e00280372a6e014c8bc855900b60e6c8b389bf022a197202dc00500a600dca9b83030cb9014e00280372a6e061cae6954522f2592c2ac855d0abe1974115839d08724fbc3b2924104c6127a01dc7531b4100de083952b006e041c0299155007633a46178b5717ce016c6264053806e020c155810719d204d4626875300a609bcaba8786826b04d43a98c4c826b313427e889d0d71020e01b8c2e80a72d0c9a18b52806f041ca95810719d2164401b81351bd62f1c2e8856301064554519814900a604ea0a4c5910bae4c7a09dcc7f0a6231d2041c107026a16446f580370556140c0ad8107006e04d4155813b0b2237ac674805380a61d4c0ed405380a6095405a8a29053e020a09dc135020e16446f580370276140c0a4815ba3d24c7c19d8b07054a5d8a0a4c107026a04ec2c88deb0ba212d463f8c7b16e22fec26d85830d1202c4491413b826a041c2c88bc70b3637ac01b8ce9031e47bc646814904aa2bfc63f8c7b16e20aa43728389062a136c0c0812b05f21fa46a44135820e33a401b874f027600ec8aa813523d20d6c98f859102b61af40ba817b00ca04b42738343030e1414248859b033a1c3451486e5005d06766468a2906260a64125415ba65614242b1848b0b9504d6083813b22aa00ec3a7803719d2014c0ed815b020d014e09a84b1145221ec189808300a504d662b8c81044204d47154145853e2f7209dc1070e9e00dc28782ab02761e1c0a2819d0292076e514898f166a0ec20a2d31f160e05120cec10702761e1c155874f006e33a42c88c8d033a0a941ae823f04a5051692f81752c86055a09dc1070b220aac281874f006e33a40c7823702760a940ed838502f6021c042826f03e61a740a289ad051905160fb8a4f0bde178c329814483b7041c67480370e9e0aac2c88503046e04ec0bd808703b609be2da849683b70d740ed823f8b520a645144233841633fa09dc13b046508de8f4931f2aea0cec58392ad046d08ce5fd9343046507ce2d38739115e227c7158aff131e2e020adc74f006e33a46468149917a12ac44e413b829222ba01bc1070b2204ec5e385d10ac6056c01b91ef263e14140bd8b0727e1056e083813b02b64554b588a3303e5056e083813b0ba252cc67485911ada140c152815b24bd087618f961a82b70e54583929916c60a2c8d791ad06aa1b640ad8717060a05e209dc1070e9e04ec2d3821d263e05d408d91e906b600dc2c891ef0a060e54a59818f054a2d8c34e823f070a1ce445b8807291253bc7638b3e847f522411f421d843a4554b58826f03e70a940f995f102f507ce0f9828484df041c10e826f016e497a155cd6d020d0876083925f020e16446b685030d2e04ec2d3874f072a52cc1528b630d3a08741c28739115e227c7158f6f03d6415a10ec21d06d20aac509858318fd0aae5b49343168908767b78e2b113a22aca8e8b708277041c3a794b319d204ec01b91ef23d205d41ad811b03b608742d48449124d04ee083813b24bd094e5a084df169d04ee0838d6d04a602dc13782a5050a04ec15f81f2850b5ac4046817a83e70e540f9931b2ccd09beb58854b078a158c2754253820e35b4a598b072532094c26882a52b963002129c107296635b458392992c861644281874f072a33a42878187033a0a945b1828b141e) (q (ReplayFast.packedGroup 6 0x3dfa0e8c5e3199107160e2816d02d63ac20e2cec302d23f3205dd1f90175069e60f8689194d01ee03d8b7c831f048c0928b64830b1a64b5a415386a200e416c41418b62000a074c0e919e2054c0a080db0505054e3cc952b02a60b8434b84d30489054e07483910b7206d43cc952b038a0a8c26995728283010489740e981d2000c02983912a560dd40c78741034e0eec3a7814100462bfc15880c51b1a1b9418e807d001a3c7cb85870d054e0b720a0c0e90006014c9d692f900d609d411c815281d30614001805306ea051cb23814705325a1c2ac91cb0282074439386970282051c393952b05325a1c2ac91cb03a20b840a3829902821c9ca958edb09a63e9c074908e8533000c0298141028e1c9c07f952b225e074497282e10d2e26d2122c129211d08e61c88375030e08e40da810106b2157c9d042398ab24e82094c4bb050903d622784d081cb113402283fa819b05ac16d4057885e4714404400d81ca015c5ab80f50e7630bc0948c2b01ca03d42c680cd188a0034543805716ae16d4a4895010e9e31346d0915705ad04a607280f5019a31140068a8700ae2d5c2da8129259e14e461b412981ca2f5462680f500ae2d5c2da949f185e0e140948af529221d3c0068a8718761a8c68f412980ae2d5c1cb80e501ea16d4a4f8c2f036a0504a48874f2c9a4c7c8f7812d17ce560c61d40f5987e003454380cd0a663112066c0e5019a0c2c0068a8702522bd439a810f047230bc072805716ae388406780cd001a2a1ca4d8fd302da163c61d8093052e03d211cc12915ea015c5ab95631856003454380e507020c6c4a28753135e3132094c245019b03943ac80e500ae2d5c0668af502521b5c61f412981ca015c5ab80cd15ea54ac617800d150e558c615874f05ae1ffc44f8d6d001a2a1c072805716ae1ae44b6853f186d0336626874f00ae2d5c072956318560e2414c800d150e039418d8913128a08e43ff400d80ae2d5c19680e500ae2d5c1958af5019a1d3c0068c3f296630ac3ac8c4d1b422ebc45740cd801a30fc02b8b57025230bc6ff8c4509b60394710839106562bd40bf85830b6a17342e8858f096a30ec057832f019a31342d3952906e62a44460432f819e1a742d2845d28ce5c3a094c05716ae04a4196d60d188904a6072805716ae0cac57a817f001a30fc2c18deb0b1e30ec37481290f450caea9581da801b015c5ab80e5001a0d4a181c5a90246202a02bc3030132015a08fc66f0d56182c08f430baa1630fa181c0e5060631142d8801d15ea0264617830b0f621e9437482f718750c0e04c8c2f29d20c0c6268099185e007457a87b1113e162c3a9863902110c0e04c8c2f003a2bd407285b306161ec43d286e91876494400e8af50f621e943748c3b0f661ddc3da877901ca16cc2658c3701b20c0c34e87450e8e1b6caf28c2a86170264a748c2e86071ed43bc832c86031d4c0934005800a2c8a07fc00501fd0be6002854c85e300144f342ef800a3bf2170c0052db90b6e0028e74859300148ed42c7800a150a161c0050a890afe0028548857700145aa42b7800a2f92158c00515710aae0028af2850b0014652424b800a31ba11fc005193106ae14d967c813300146248099189a153c34e8cc70eba08fc002801d15ea162caa587a9104a1e8c415915f189216cc06c96b50ce630ac61d87090b1e31142e788b5099630da04cc01d15ea0e2c0d58a8701320034a5587b10f4a4c2411fd4a117cd026661f801d15ea02642c2838b29422f9c9d5954a83570014624875f0716007457a80d929561ec43da87b30f4a1e3c3bc87771f62043c61f9659261234d461d8be701460dcc6938c3710620a5c9e48d03185604840d58c450dca35920d5c58d0b6235cc27197b10a0a270c240892a803b00141258c490b22526c11f8c4d188a00740d58753185d06ae002952b18910076125823f189a58b4615801d2a1e30ba00ec23f189a06ac543838b003a354a125c74f013230bca74801d83562a1c8af87fd00390916002873f189108fe0028c492a4630bc0d58a8717aa30ac18d8363047e311431e89ba847f001425b8c48835706ac0298c448357001462485b10bca08fa093c38b0b5e08bc45787b11bbe06ac36d898280af00146248c2f0eb231341708ba8801b001427781590e9e31244d3824b16ae015c00185a900a62bd404c8c2f07060d843ac8127189a162c084800d0f6e1b8436e917512e2547204cc0050ebe312202bc00504962d5c624858d09de05643a789a70b62138c04c8c2f0eba38746268af50e6a162c2d7838b0e0a37dc3d887a300ae06aa04cc0051892092c5ab858d09de05643a783a10706026457a83610eb231342c585af0489092e1258285094d092e0028c490006014c57a824b05331d7c617424b850a129c1254285800a3124129d57504dd092e002800306c23124a598c2b0b1a4a843a784d10eb231342c581050d7a214c1374245801a5bf211fc00503b6312211cc22f187d07fe11c823f03fe406428a911e847f438428a900e8473402c85e423781b60b6a113c75318fd089606d84a2844331d40fbc753193507ce04d970c83d70e143a989c683b716448bc800883af16c42a541cf868e0a4207ac589015e03d20e5c7210e46070a0d7ceff05e102c60d78acd01622b520d7c0ad015e2e520cec66902c71d640a4815b873a) (ReplayFast.packedGroup 6 0x227c0d74253850a1d3c3ac8baf0986329a119d49b1945087e63d8b1d03ce04160f0810483cf0c645e541e1853e2f2a082c2850b1a0e041b083a70ffa041465184e31a82003415481e103ce2df2082c8ab22be0a149978b7d0b6a0d4c082874f1b42329a10ec3811325079e142858d2a02329c6c18301194507861c082850b6a0d4c082874f194e5c441938da10ffe08bc65141af835e1c72088c111001907361c2898a838b0a94af741ab86ea0b320d2c75f018d064e36a97b082f35c4439b86370b160dbc0bf8d3d075a336436387ff0cde1d8c3d2870510e234d426c868b08d61fca0a3d6770f4e1f8c0de87a90f1e051c23480af01fe4afc9538297096a1eba0a3c2a92b560c540a38bcb2cee1e8c8af858f146637acb5a8b770a622e1a0a4c74f2e29051e08c85b105ee2f2a08fd715074222343a9819318e104762c588f8820b1d64a48409987062fbca04408f855e1ff419a87fe80ef30640478b4d01320704a598a77020a2fec03b953715d62f5460f82bd13022e6c08bc75306c60e142d38325053e251427996c91252047cbe04077838252cc53b810517f60e5c2da800d0642045c66e936d22ce1d3c25a80cf17360a7c03b4117838252cc53b811d001904160e0875f01d2364c082800c81332fc40478b4d1832070404c8aeb01d233745fd874f0eb2307c2709537001902660e0808f169a16d404c8bfb1c421d7c2e685d1019e163c25a8c0b015e549c3fa409997e2023c5a68c190382051c3d188ab01321d3c3ac8da1183d02660e085b52922304c08b8a7704a602620a3cbf1011e2d3460c81c1028e00344468c1306a61634a80874f09c2307a0a3c08f169a5964605814718261b544e48853046607020a3c1c1011e2d342da8c190a9602662988c02811f0074575808f17f6070404c8b9b028e2fc45ea8c1f0292218c6098753055e0e547b587a3113a29620a4cbfb043a00320a3cb9b011e2fec1c1801d15d60d8460c932f0632457c3fe837881330a94047c1c10ebe051c53b92bf01322fc4a86808f1735026660c801d15d6070404c8c1f0ebe0524063800c8293264418a8b9a813307043af85b32d1e2f54a48809917e251bc609414783821d7c00e811d001a0dc40a3837f07160e1c1dc8c1f05662fc20a3c1c1003a04740068c1902460564575875f034a0c0c60984790daa054416f871d28e2071200ecc190b5207040a48bfb0ebe0dd4a91814728ee307c53b8bf10a661b9460983cd26ea00720a4cc1900a629dc1c18d530f6a1de42d481c10292307ca9d869d01b222d4b878c031002302a0a4c1170706354c8af87fd0ea60b5c4c38a291a6e00720a3c053183104a627185b10b1a1d6437c834b05262e4432683490a0e55bc173411d95d6043408281c1169a04742c69501183e0e2c2d781291832048c97f41298b1a540460f950b0e9e049a08ecaeb038204145a6810d182659dc299853f0f461e9c60c8c0322be1f8c08e8bf105520c5c68e411d97aa1c0460f8a4902364c8416988d1088a4b52082c1c115d604a408e858d0209047608e8aea825316d4575949f023b045c001956318262fc436482a9062e56aa08bc53318250416a808c1f0eea2fea070c75f1b25023e04782a3071e1d7ca949507254e26ac082827b04f2388408b80e10b1e28cca4d85cd0252051c08e86532ca5051e3cb81d126f213c2094c563067e0cf4b3381f5023a552424782b526fe1eea08ec33f28560b9c1e0861911661c6a070c2790d2e0a5c070811d206641a410a909681c3032434b829701ea04747538fa701c23b6a08ec1a7169a302c90682fa822f4a9c3af87170e3a47d41878178820b4a9c3af81051bd6121c2c7957509a1041615189ab071e54a419f833d254e1d7c04781050b1e28cca4d85cd0be6158c08e8117052904768d791ad291e1b6438d8ee927722354b33808c822f2dbcac4410590fa03d424a408f85460e3c2a7875d28da09ec0a481f1135621f200bc1190e9e041495286bd0236005a002c2a3018a0704003800d000a04643a781e1054607348148315011e1e64158824b025e1d6c0f796db00461dfc04a408f85c2079a027c75b004500161c782a303c204641da875b0506001c00282bb023a045a002c15903c2046403e821f0122001c1da82a3071e03a496180052ac633c42dc827504f218fc43e80338e22576a002c1591d42024420b807d02321f240a38089008a00cc43e87110e26113c01793650a12013c09484992b6a0a54067808f064600147e9408f800e0adc0d582aa8067062413c8273011e00ca10fc159076a33446678495043e09e4908939f19e20f22141c07d034a0a0c667821e850704640ac807d034a0a0c14c80070e9e0244a438ea105b21c443898447089a5774463852b0236590403293650066142404482f90022522434e861285b305640488007034a21f413c827327c64b0c97082ff060a0b7422282d885bb0114463860106b2134c2b48aaf08650a660d2829885b30bbcb7c429982b24b0c472963502a90a0e0ac8187043e591c033806900ca21f4388852b0e52000a10fc15919a21254768921102ca0bfc75f41e18546001c963947f03be04641da8ebd03c203140e0812f001a02b410f811300525d74170421f9e923d0c10f8e9c83c30a8c00381df28fe07840628edb20d2087c84b424584e600ca11ccf4b02d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a4097836702fe0e4418b82a90292007c01487a309c622ac3f888b10e72088c901869d2b49005e00482b1018a092c0038021002e070414e8317032204bc08c874f07021d840d081a910ce00d435e80290eaa000c9488539047d005e01081190e9e00241588007018a092c1c0811d10ce04bc8f78028800f001c0064009802e04643ad800702321d3c062824b00420e04006800905520c4c193812f29fa13cc3ff858b1a3e00a433f977b003a164c02c4017818a092c01181ad000604643a78da1116e201c0cc8005002d066608c874f018a092c0108007064e003200bc023035a000c02982470736031412581190e9e3684457889f0f4a04bc94991a1076e00340e0835b055202b4a4a858b0e5a00a40cc82cb002d091e08c874f018a092cb168094835b03141258023071204643a782472c1a02542d78249004200141c789bd025e06b43d887a51bea4c240e0424982321d3c062824b000e5004168800c848f033c06c955b01290316003800d021a016c04a80c50042091c004812f11d653a2123c05b012a03140108383021a001c00686610561031612380c5025d091e08c805b012a04343ad80230b160014b748df50f46552c0e040c586ea0e3400283b680b7016c82c805b018a052c48382c0818b0ac4003800d00b6031401083210b76043400186fb0e9a1a94444802904ca4a6c4e8823f09aa4dbc25f971e818b03a4062405b80b607bc06282b080b703a402d410d8e9e0462062c0c5025e001c006810d06463f4a11ed0f50a2a404a11dc45d107d08ce23b8410843f055407f4217a4064812041cb3f17ba020c5e841eb8516092414741e7839626ca0f0c0350d122e6a0e2c235241a02b45864111801a043408841afa692173202bc4f700ad069663b80af1605051e3478146830f19ec24d414787ce4b020a0d02f042e5d9c77c4129825210dc21a84211e5d04a6167843b084e44e2092c46d0069047e1308358822f156ca024113932e4b1453e410b821644fc28b901c8217144c28a9022820b0cec51540d1a22e44a42378f7e812f0b4c0b4815f1d7d023e2ae938c806b0a1400e8c7b034a0a1401a80ff011e007463d811b218e2df40918ca30b62048463080970e021c6c3e388d10a52093c38b86190ade5d3204bc01d18f61d7c142408f803a31ec142875f011e329c04b8b7d0b5e0e2c006801d18f600d407f828501a2245c58e837514921ecc3f38233011e329c00e8c7b006a03fc490947718c103460478ca70b5e0e2c01a80ff050a16442c68b1d12e64bfa04bc00d050a007463d80e9163a16d401a80ff293e32743648533028e328cab18c60811f023c006801d18f60a14a918b1d059216cc01a80ff003e1e9c3f1809718c206f43649492812f007463d9695050a007463d9523163a331c36d803501fe2df4047800d003e1e8c3f2866d17aa3182047c01d2d1e31ea00ec01d194e00d407f8097163a0a142c89179001a356c64e8d6d18160a741d08bcb0786071200ec08f1946025c58e8187006a03fc142871f073a0d8c068874f02b61b6c5ea877b18c22df418d964f1aba26ec153800d053a45fc00e40d1850a025c58e8363011e328c01a80ff17aa1dec6308b7d0b52187a047c285011e12dc653408f811e025c58e828501a21b5c5be40d1811e138c14285b1012e2c7401a80ff2d4a003419087531a0e18ea047cc9d050a025c58e8591006a03fc047874f111245e4006408f86c60a1404b8b1d006a03fc66e8b7d01a2329c3a98d5b14ce023a068c4b70509025e04b803501fe0a14068800d0eea329c5ea8129023e3272068c0d10f46457c08294e916f9041606887a50ffe025c01a80ff050a1d2c4d78c61194e1d4c48940d1812e00d407f82852cde064c64e4097806a03fc1428ca301a2025c5be83832f261ec43d28303003e327400686d50d850346651803501fe0a143a78759194e0e143ba858b01a2003466a829718160ddc01691a92c72318204bcca3006a03fc4fe8097194e1dd408b8bca81a300d407f8775001a0e143a9858b19aa302c1bb8ca306c20eb4be087ff0dca282c6304097994600d407f828517aa353463086db0702049404b800d0b1613ea04bc03501fe0a146518533193a14e4648819d12c5023e00682e918c100de3ba800c806b00d404781e1001900d6142808f001a54dc58e8c7b006a3184a59803716f900d663d81e70069023e15e808f050a31ec15e809718c252cc1c68b7d257e54a45ea81ab052e0dcc6538b1d18161a5c064838b0b1600d40568f61048e26ac11d8f50812f00d418a8bca811f003401a831f179500de1b0828517aa329c1c58753011e0eb45318297005a302a01ac1af050a00d404b8b1d0bca00dc0a04097850a00d495f8297254e12d43af81af0b16025c39d8b7d01b2528444b8c0a812f003464e81131fa500d60d7800d050a31ec01a8bd519d2318458e821f111a327201ac1af006a002458e403598f6329c3a981af001a0e141b483ab0ffe227c7158c9d0ffa27f4142817f0b1607ac1e8892909e6041401a810b058a31843e994b3012e08f433880d116f906be0d781e1834a0a120d7c2852a6e2c7463d81e1194e1d4c4a781af04a6327410f8c612966023c5be41e198f60a14a9b8b1d06de2f54630838103c20e9c3ff87a51a6a02b460595cd02c506be2c583850ea6253c49487ff0d7a) (q (ReplayFast.packedGroup 6 0xd9675480f3052e0a6c1b2809305b20b147df8fc326063f221b2c36501260b641628fbd1f82224c861828f0696523a1b2c22b09161dbc696833b2d590d7e020958880a7014c001435da10203ac7d14359849642021a9c2310456030a1a8c29724890d3e0578034867f549c0024013800a33fc06d839b2ab209bca598297257e000c00981b106820cfc85f8a4f00820d3c14dc351053e0a6c5fd435190ca2eea1a7d1b1179e09aa19fd0c3005e0cfc1a589e517b90d2e3ac815a867f020419f401380260c340bd43418d5a0c2a19fc24b1da90cf60ed8004866f31fc14f8bd0866b0cd478382d922050cd616882e71e090cce39e87c2866316c4462432f83ae0012196c54b00090cae2d89222862b0c5483a432998aa04845b843279c1e4ea466091d881f30e5407c40b381661a2423d4325966e2e8c1828ace86470a3c46e87432771062e0c6818b06190c2e1859083059641d2190c2ef057641ca18ac2b121190c4e83f82ef21390466022811886170b5c177907086133e8c1658fa0860b02bc06c84bb01ee1e2c3c6915f0f4a2544a554303808a0fdc2c6972286034404165910485ff0b5c87e40b5816a2dc217dc50909c64cac70642f9a2320b2c89142f7882e196a163c417058d0afe20b82be85eb105c1f042f3882e101a049c43101250bbe21780928103020404942eb898a024a174c42d01250b9e21b809285c314e404942dd8a62024a16cc42701250b5e212809285a7108c04942d18842024a167c41f01250b3620e80928597106c04942c98832024a162c43b01250aee21a8092856f5bd42594225844a33fa124c6470491054e1a1815281cb186c07242b5864a0ace190831b1739044e4cb811314b906467fd81911e8d00762d7858b13f600741e842b18856024a157cc7f001a5c5458442aba5da138c3c14009855600247cb82eb1f750026176800885573e3c7da42a98a7e024a153c5d100090a6628a8513202d0a562658004850b405428b9106849b062c2c785750b6a49fa0d7c5b1035d01fe03f8092835703a42c880ff03560a1495384b50996024c52b85af01b20a543a7949b00061b94200812b241e0934736429581d2295c06c8285035626844ce8002852712fc0494285aa462af20d5c1ab15290a0e2e992d4848f163c0024075800a195403a85b123c90286050904c81df03bc1238ea284eb019498992e7029d09960bd821e814b029422d809284c311c488942538072487ca2384812445092e20080928493110c91e42178736480c10b840d25b659720ddc1b5037622fca5c8da30185091e07980ed1ef508fe480826a845f179c6e1412988b204a4049422381a23de42368f7a844310a404941978b26162c1b787a5113e1c140cb95c30ad626e207cd3ef0029024e04980f883f31c04157871b10765dd49c141f78b1e37aa0ecc7df000906b638083290e35057e0579682812707742f981dd2942024c30c866b0c921c3c0178005198e07dc95381dd02be163ca4d951319360e3c19e8309035a000a0afd4850c3219ac32480f5092a2f0a0aed4bd0009024e0fb81dd03b25284a42809302be032434b8f5f1eae3d847a8821503c1024e00281f703ba528404992a7096a0a5c0ec8b150b1e05740068b771806162c05680d9078d07de0ee80c683d30e1cb0041dd8ebe00120ecc0052a5603e663a80f91936362400241cd896e00120e2cd7b000905e6aa1800481f303e45bb8753102e0e8400281c5162a076c3a9817914de5bd48af87fd0fa22e4a0e2c75302f20e142c58cd5180503e60bc8c03000a0e143a9881b0ffe1e949848b150742076c401878f113e1ff4455829d2b0616d40e280031b42316c1cb953725c6033c0068e2b192a1a6c25a80f901464c7a0e2c3850ea60014ab18c5b19222a9c9ec831b0dae30dc2fd8c9482f31ccc1d0822102f22c540decd6d000905e60bc8c37037a316c1b181c5043a2f0a0e2c7ff000a06f462d87fd11563684001822f113e570c33f87a51a6a028c8af8377192a1bfc6dc94e903b22a9c1378b76837b05e4006837706c60e1450587ff12362f0a0bcc235070a00141d081cd03b62c540de97152e2207144f58c9516ee16342d781092a3a049c00186dd17860a7c0bc41c5839a00141d081db162a06f4b8a94b318b6138419381c50ffd073639983a104420e1400281cd03ba35b458a41dd8b1623e4b8a8aa4839b0e148f78b150b1623e4553411d9ada0a92027c31b0ea60e141b1811d009d071664b822f192907062c58704837b1ccc0fb41ad8dca316a0d4c55b1fed009e2d8802683430c7461041999fe640bc87181f90ed9064623984711ff1057e0e288f4829316c408b80468197032c002412fa5aa001208cc3f924f20fda086c117000903162e58004812b16c40024059a5120012027c929128a5b240e684f30d5619bc37181dc8053052c011c533000500760af8926802f4be403593ac80130bcc7c84007a37e06f2002c1190e9e001c01481c106ca031412580090562007404a8121070e060400b8317055200141c7875b00465224524869d0f621ecc3f382f5291a1f4a014c119002e013c00481190e9e031412582b1003a02540908387002e001c18b82a92912292434e87b30fce0bd40f483ca803b046400e875b002d007608680230012005c00382b1018a092c6c68003023200142d585b90712) (ReplayFast.packedGroup 6 0x419c7fe93e3009a18cc28a903f05e64bdca6e406d800a00240768297251201b4a43806f00064c4c060808902062dbc1cd829b0456090c3008729149e4ee48d84103801201b406093b524c503ae08180eb07e6145c289901a8207040c28b85131f250306036806700d2018c004948700de4c4c0019289052e0a6c035828f04564ee4156836d070e048c692406f852e03b4004928900da0a6c037822b00d616c42e8974f0182019408b8d0081830024076829701124ed437589030c02099c13582b30e26293c33382fb06f6232c09d819880df08ac449840b08124ed4375826704d60cec8fc91b080db0554004806b94d20a7c5504009801200140ed801301da01ac0a388010bbd01ae09e8009000a076c00980ed052e051c93f814901360c34036806b00de0424060819a8293004c0e440f38996177c1984009827a03b419f8087010a002400281db00260a5c14d836d030a08ac14796ad0646192c19d839d23f209a48d681e5281e133c09d823320ca08047d9400983e6002400281db01da051c07980651a5a132c19f40f381e604f4076800503ae16c40f98009052e0cfc08b81490a4a04ec9ee8441040a2382079c02f028e07cc004800503b6004c0768297000603cc0ab971b0996144c1ae41f38012004c03581c9a532051a0b2d71b02ad040e7e385151f2d03ce44993b3051d00260028013052e0e1c1b6834b027a03cc08181850e9e0a3c004869d295e31c209ec013070e051c00281db01da0a5c26585df04660d6c14f837f161200d4095c36f2c01040e002834b00260db40138103000503ce07680f30006033c00281db0026051c2ef8801020503ce00980f30136051a081c013070e00140ed837d053e31546468b09025639b437287b106724082079d5f901bd030600284b5067e03b4060858d2dce026c14d80f307ca02fc229806f039200aa079c0c10b1a12d419f96e701e64a841c385df2532076c035806f01fe433cb2a800281835b9c002817b096a0cfc07682fd027603cc14b810305660a6c40080c1027a01ac03780dd1d9a042209ec0bf013600ac09e8453090a43bc4fb8117049904f604d80bf10f203041a9813d24060e6c94c413d87aa364406f413b827603fc25a813d02f600140ed80eb052e3e7c0f99724827b04ec07f817b027603fc076800503b6004c18284b5027603fc00281db002603ac0f981851f360804119413b81d60a5c0ac813b0566099414d890301125a4c03281651f1904ee0818159096a0a5cb9280eb125e3e7a081c0f31da103b60768393062e040c07f807f1da1040e0028103062e0e4c09d4103827a03b4081831d24fe5a5c1b684b505360e4c05180c109164a64037822121860d2c1c88108827b040c1b6829b07263a7c060836482070a6c115831707260a5c2da820b020602fc09e420b87365adc0dc4103852e0c5c1c9813d04160c7414b829b073616d42c78483091e27dc081431d853608ac2c7831707260a5c19f831d0736085c19481cd00060a4c125911c865304a4a47968b23610c761c980ed29aa4b54001815106fa0a7c0408aa106523afa18bc0ed062e2a8418b831d062e2eea18ec31d18a90c5e076829f14d20a7c18d8bb28567044c0d0829f0565068608981a117560c5c5cf41a1a58a06821c9c0ed01210e1e2748b70867f0a5c60042ad852e23c20c2c893052e004c002833f01da076c0c2829b053e08ac5848b71070e0a1c46e82ad0252028c0ce8d3506da5bac6464387867e004c5b8800503b62c2414d829723d6051c1b68c8d01461a643c9418580260a5cabc80a3030a2cfa1adc0c90456350a0a3c013000a0cfc0ed80ed06b60e1c14b829b028e2ecc56d8b3f2d6a1ec43d28d27066e59dc00683dd02c609521c3c35b0026001419f81db01da0a7c5b88c552d6a1ec4584889f0f4a0a6c00282970b160dbc7d88d27066e59dc00694110cfe13e4398435b800a004c19f81db01da0c16198836d04660a7c5b88b09006a0c1425d80af00f2080c79e82fd1ee10cc614b84cb053608cc14f8b711612315401a83872d6a58043d8835b1046466433f815e84672eec01a8bb315b62cfc1c0866281db08cc0768331002646449314233866203b4b77408381060032076c233067e0cc41cf839307460a6c14b88f70cd6191c1b480ed01260b647c043a3873e0cdc1d183a9012613dc75d43a99e4e03b47c143a3858a0e861778ed28467004c19f8331073e0a5c8c8836d04660c221cfc39f052e0a6c268848904d50e7e14b8e0f2bd22a0ca08423f847e0a6a0f4cad316762eac5db836f03d10e4e19f8331000a076c00984d107260a6c115829704b24ec4347868d0ac6138c27281c300060df41ce86a727f249021c9c29f16e22c2462a96b50b160dbc3d8889f04b25c6428441859766061456d410986fa000c29586db17762f7456d8109167d0e4614f808116e21ef4646437d84aa0df2198c33106ce05ea1becbdd176658b459f4367808257c2198c005067e076c0098367008252ec0468d2d06fa0db4034839100ca0a4c7ca8fc3059614547df8003066203921c8c3911f920b447e2439185760b5c7e1437d808202340348067052e122c1b6822b051e23741ce948f06fa3ef41778fc486fb0b2c16b8fc086cf0d9c19f801306db0db41bcc0d916e10db614f80d9167d0da676a82cb1da50d9e002833f03b6))) (q (ReplayFast.packedGroup 6 0x1213ac2750009064e0c98004860b47640024301a752001217fc5f9000906be0d78004835306a40024027804e001217ec94900090bee39d800481c30384002428385060012047c08f000906760ce800482c7058c0024127824e0012137c26f00090bce5e3800485db2004002405580aa0012175cd9500090ba66f5800485ab331c00242d389fe0012167cb9100090b365198004859333fc00242b7a952001215ace2100090ace97180048563526c00242afa9220012156d2bf00090a6692f8004850b4bac002426da5ae0012135d2cf000909a62e9800484cf4b040024265a5420012130d2a7000909362a780048487478400242338b1a0012117c5b3000908a62da8004844b1d6400242238b9a0012110c5c9000908762e2800484331644002420f841e42041659072841f0b441589070830f0014327858f0ff6061c0e140bb800a163c32180ba833f345c0024199aa0200120a9c55f033e054a0b4ce430a2639520a9c16902f600142b383570ae215b42af85cd03321c8439188c902d211142258153041e2994006420f800a159c2af85cd0ada1c342928003041e085e73885131d19083e0ac8d6705b636d20b4c15302d1082e31a87ce82d300142b883570ada159c2af85cd0e0603fc1058d6702d23342105c0050ae20d5c2b685670abe173438180ff0332112cb3c81111acd050e002805d0e9e2412089c1430225081603493b28403115c11041f383fe08540fd901082fb216c00240c18402030487e414d829a409c0f9817c829b083c10c814c8407206410082050432080c16790e0840b0b2c1d242018182024c78241f383f6084c77841bb858a44120d0c38f03ba541a04fc9a10009026e04f809b23c105b631083fc823b0a4c42e4115822a2c22083c2e705a20ac479140e9a23e0394888403b8076000a05ec2990509018e002810700c6165c0cf806322aa16d42cb833b2c9a06d407480bd254103a69c98063820e03fc0748021000a018c08e816d20990476074811c80c7018c0748021023a3b3a0a1c2b5034104b6767905700fa078205ec5910b6a02f4096848308fa050c4d681ba83cb3374002406380c601949da925e80c716d49c581b500c60cecb23414f9a5a5c6c0a741db8b1e4bc20adc6430cd6523c97581f102b5075e5ea800483934e1c20885e3050506e6175803483630da404982d920e106ae176802e807f00fc1f1419b83363c9416c91328337024c1658f2c83331d3c2e38580832f430c1554185aa1600120abd3dd20c505260398096828f25ec06e413d8b62224c0238d00827756641de41338e22149208bc1df28e208bca1740d181a20984111410985ae3b52081c3a11db100761c28361003903b618985c706420c52071c13f0e02234204cc09901c641d4164908281c70ba4169907081b7144c83140b38b1237bca4580b28133420483982cd211901ae06e809912f601ac54a809915420e1400280db11be03fc23480e314ee206c3fe87ff01da22ac44f8a4b1b424f6455a800d0dae08a2071c099154201ac54a88df01fe11a48aa8a4b01c603b62d583850ffa1ffc45587a5113e53c439c86df0c6e1a7c07940e381322a841b1821d14d101ae06d956301c616ac04c8aa1070a2ad4035969b2f821ff43ff88030dc21b74455878f0e721a7c07640f3a2ea570c98489d681db2ad406d8397000a03fc07684b50996092c97181b1044a033c07d82dd01261fe455840ed913e1e9446f800501fe11a49b68a4b032e45d4ae1930915621b1442040e3813225ea06dca5701ba0264550897b06c65bd48af87fd00d65d6a04cc0050ebe037400281ab1496036c52b809905aa5bd206dc00503ee03fa04cc0ff0b1e036ca4d800329422af44bd8a571542038c1b1806b0131038e06c8a5681bb2af406dc005109603fa060c2d905963c0a051c30105de0bfa036c24b20a1016e19d8898806f144c82840298b625e8a010c29b006e0a7c02d8d6d1612062400581ed00b635b405180211b721ea43c7803700fa0a7c02d85b509de002c1cb82af0e9e0aa401485f9037200d41a7806c8147004c035404d8ea65c52010c037053e008419b801300d60a6c11585b500160a5c026821700de052ca63406f85c2000a026c00b2ac60a5c14d80370b1a16d414f818900061694026817f0b1601bc2e4874f099a00d4057965908ba22043d187a90f5a1fdc33f8825115213644fb823b22ea15d41e986bd294d01be2c5817f099600d4057965908ba1e8c3d487f7104a136411d83d32761016e02d800a806f002c02d80130312002c5ea806b053635b40f68bbb17ba00dc56d406d819e12ec07b404d853635b4584400b800a0a6c1158297001601342da820a809b0a5c03684b501da001400484cb01fe0a6c115800b009a028c1c3836d00de3e7c0b68ea880df01e446e80f7073a1e2c8af82b6809b002c076806d053608ac004806f05660132037c0ed00da001414d822b052e0ddca08826d136221448a98330801703b403680050536002426580ff052e01bc07180c101ba036c005892f02a9038e0028d6d053501be076806d000a0024159806f16de49fcb4b9693099604ca060c06d01da03cc002406f80120acc076806d000a0a6c11a80dd099603fc0aa844f08961bac7e9906720c24694814404d852e23c47cf80e701c63b447ab8cef089e58dc02093b520c6) (q (ReplayFast.packedGroup 6 0x9262ef847f0191082e1138cb083a7074c0f5c1eb036247dc124849483d7017404841d38616024c1ff8033012107260478300838f0e04b4c413f8c4a09a4a0b8cfd2702126c9e1413b86ee4bf2098c2e7027e0aec28b8ec4822f23a406240cb85a20b9c78a8ef703f63b9a04cc0a50196026206dc36f01b2160c0c0838b2dea52bcb0087b10d421a7c3d2889f12be1cb435f80f281970ffc01940838196014a015c175048e0f9419682650b3600ac24e81010236077400182250e9e1104226800b01b600bc38691f5022e0b7c43e8082822f0894af4811706ee2aea06dc13b0262036a09dc9ef191904c625889cd0dca2bfc5b28361027500ae196856707ce01940ee80030882113402282e5026200ac0e480b905d603e434695e9038e00bc289906321063f5c3f6902c8393023c19182a50536409c82690550fda3f420ddc0450376091c097800303920a4c1ac41bb821a0c0a0dcc11100d504860c78c6b02422e1a0dac1071db106ae75d82d71d71065e04a8196811b138c119809511aa2314046419b83ba0b320c8c095044105b61ed82a482af08641238d2c827f0aec1738f36826f0e540f5402584660092099c13305b206ea099cf0505ae3c22092c5ad049647f473641099db20b64841410391ca49aa049c103058a024c83a4107858a0422074c16b03210396083819a8033049426882470c92190c32285ed0bc617bc07281af05d2000c394817b0032458c09983b303a5039604e82a50c8a049426880e501d2000c167805d002206c2074c7130c8a04942688649049603a4394904320c607ec103902d1daa01949dd40e985ba2f44429958881cb1c4c092821d013a0a9411a84d10bde19640c49173073609bcb0681b510a64d1c00180e5026e0944125960d000609bc429846903620b745e8805f98fe04e417c80e9217a017c7f84139863e0c646124125854e1c4c092810d041e141c072c0e502f504962f18233048e0fd4107409d824a09840ee86490c8603d40fb9191013904ce03289b7011904960d880e382f60114ac44011845650fc324864309425dcca238011001e0414309409daa260e3c8ca405d80660ffc04a8247065a088c01f874f09c6235419382cf00ba027201fc0e300660ffc092803f027d038e0718125807a0a9a071c03f003204e401983ff06161c4c35a8b8122c60364184403f8346091c04a82230e9e0174022803f02ea027604a88750a3e05b201fc045007d015e04a804783ba088a01fc0e522e21c6201ec2b1048e1342019c04702ae00fc019803d05de023c004830100ae4194092906880af143c0ac809d00ae3f6204ec087011e002418080cb0a1e056415f883923ae4d9c41e886d2b1a086c10a81251ec240cc04e9056807b00cc0ab803f0012011c2878159007a418483b8603057e20f4436958d05ee082410d862f2082413c13d9078807b00cc0ab803f008e0c82019c047006641d49ee809502ae00fc153810d026500ce04a8157007e011c153810d035600cc01e84510812021c04a80c50ac2157c047800900b2038c0ba852304c2002c38c8627282e47b4a17917f12224e8c13e905481c7025407180c4807b00240dc850f02b23f6c27b803d05ea204490482c68373185430690cc8357055c01f808f008e002418081ab27ba06e484641ab854e043404a85250e220c2a0abc047012a01940348085063a156c111813f86520c2a01fc04702b204fc043803f02ae3fc47f793dd05de3fd20abc50f02ae015c830415782ae419a01fc13f02ea021c46b8043008e143c0ac803f1126148c9ee820b04da0a0c0d542c383ba1c6a141c87d0f021efc90484f7058506ae13690750fda06ac820426d9fb60bbc7ea420b84163f941778fe6841740ac02b9030807f010c8168fd7008e0164043804111ae082c52790710c2a0a648218f5b03f613dc3c08ad70f8202bc90e803e8417021c1a0413f811a111422781752106011c83881590a1e011c105813f011a181c02b82bf107a21b47208fe911b618b417b420ba222447c02b8ff0808f0254023826d118a4fc2023c045008e18a415b8282808f0cac81680470656418a023c0e50656420c07280950656011428781590c120854ac4923502ea112c15f810d107a011c436820b21da3fa4859926524360afa0edce0f289a02e40ed432b808a01a4220808c823b16b408e424f8faa026c21e40c3812a15ac2ae824f0cf6149c1998220813b096c06180c9013a0c02194c7110a5500660088019011909c606c8b80831b43d478290d7101e441a0b6c247031a464a09ec4bb006903b61b0975a80b3138c18b4009854e03b4389800901da1af402c82a704c2583491a874f025e15dc086813d10fa2eec258800b22f5002607682a704da1c340bd9235025e091c0b695df04c200bc004827081db03b40bd8175025e091c136816d012a043444882a705be0ca402187190a46579a194c095065103b60bd8095054e043407683298e224f7429240ed84da04bc12382a702f605b43a780ed02f605d4097824704da05b422885230e323744201409b8c3207c438b4005813600120edc1db0009056e0ad800483930724002413d827a0012076c0ed0009046608c8004864f433c0024323864e001218ecd0100090c0e1818004862f4ec4002431586560012014c02900090c4ea90800483ef07dc002430d8696) (ReplayFast.packedGroup 6 0x16c0338a4f0c924f6c0f7800527324de48c8804104b20b741388308800b01b4019805b149e07bc03393db0c9200f414a8087000a017c15288cb099e117c275405f80da00cc02d8a4f03de019c9ed8005010e0a5432483950056027411588cb045a133c148845f0ddd016e0368033048e017c015809d0456018414a818b089a0994002828f00b60a2c05d834505710016002916280c3056c147828d0736464202fc06d00660024046829500be00649bc405f852a056c030803d054a08ac11a805d000619641238469012e4644af8836705d2155c12c8713014a017c83040a585ba07bc01e813918fd017e0f7803d05960b7402f4097852a056c01e82a502da0d7c0824061807a0a942458d7900c204140b6408d819a00f415281c904c6023c1824083a04e08f41098f050a2a3b02039cf050a263c3a036c06d00e60a9a03ac28f072a0a341a68231231e0c42039c033001201b4058861b0e2201cc1f480830cce232424a8075068e02340c38289050e0294bc7809d0a1a5e7404b40a5817205c41cc409d807a0a6a04bc003006601cc464849500ea0024076408d80ea0024058861b068e50ac249957280eb00f4152827b1add01ce019800900da02c430d866b0c92032c0fe406d8066002414a81b1052a186c335864900320532019c009006601b4094848b040101b6019803d048e010402e817500ca0d7c14a818b065a09942b396c5206a181401582a504be133c080921110f901a60ff806d00d100ce019887c80db08541049009216501a603481f303f614548764069a1961454806403380d2002414a803300da00ac280807300ea08340788f6880eb03c47be4073843608440788f6680db01a4004829508a20f9c019818b010a180401e805d00060a94139827704f2133c02890350ca601cc10a872902d201b2039c05d0006042c10b806d8202047c17540698012027201fc03d06f100ce0948295010206d2007c23f02650026007803f006601a4036832b00121954774400980e600f4007806d07ce0cac0198069007e0a5412381c300a2118403a849b0012478a039c00f00da0cac039832d012a47940a4806a80e7003c019806900da0cac32a803f1dd101b60078033052a023c1214069887e05841214033801e01a401f803300da01ca03ac2a505363b8a039c2a5065a01d4939406d8336003a034c00f052a09840078033007e0a940348075065901a69ee814c8067003c04680330c8e232c0394033811a00fc007829507fe01b403493b50066478c939826311d20cb2036c08d00da003a046c32b007e003c21f8247052a02fc05c83e7090a02348f18ee8811b0254b6c840b0396238a028c2470386232c7b6403f801e014401f4073852a0722023c247008d014614a82470c8e10fc30e81c3008f11848a38cc1060900fe007829507fe091c02380690882010c375803304ca478c10291e50bc6078c01f828f000a037a023c00f052a029402883e707d23bec9c0951705d500fe12e825b04cd00c61238046801f00fc018800f2cf6024a01fc03123ee00fc9c38ee8807f00c4007803f03a6029201fc091011a00fa018c00f2f5207ac00795d50391003e98180e500621934063800f012e03d4123849b269a01cc061936e81eb0cac0a1937723ee37cc9b78095048e04342ba40978c52511c9c08836801f4dbc04a832b23ee003c7018252801f5f1c240934d001e4dbc19591f71be60c541fd81cd235900c601891f706563ba2018c0f5090200e415b86290096078c6b781c30ca2025c04a83150062344a04bd479065605cc04b806a81eb039408480f50c5204c69c082ea81eb0cac8fb814101ea0466123812e82130cac8fb8cfd0526050207ad4ad28f204c400140e5865647dc77d40c78c420c1a058c45301c9028e1b881f8813310540bb406d852a0292015c0b1096a01b4063802b001e021c04c840f0145031e022802b80da09b4ac480c700ba02c425a802b054d031e09e80b180da031c134806d018e056405840c7818e112c82940c7818e01b402e93870211031e03680f509a2442406382d7008a0fe488185e3026903d6036803302320ffc051406d80da000c02e818501ea414a0c2c05d027901b60c2850f270a01b20c2c44f0a1e4e1415380ed8e2200dc01740cd889a06ea063d0ff221243dc0668fec816343cc87c82db1fd5027e1b080ed2d3a2e3a01ec03d04c1022e09e8247018900f605884b5055a0a5c01e817b00a601e4001808b010e0a542258445089e031c1b9837103be09bc04f81a700f60e2c171409f81aa032434b8f870a2a027c2898f4f23ea4282063c1dd2a25022e01e817b270e022c04ec0e30615022e0bd803d270a022c04e8f1a81630ab401e817b00a6093416a83132d1e58cc13d836b061e091c1b984d101921a5c22581df013e21f40f0409f923e02c47c58f871f0a44c47b9403d813e077401e8260813f0cbc13a817b00ba00cc1ff818503ba027c161871d2f3a1bf43e688db2342031c0ef828390fa032434b81e101623e147c58f7f019a3d2a0c2c03307fe025411984e3030a4ae49b1427584c203d40bd426984d23f42136cfd1209a09a682a80cd209d094612882331a8a4ffc0bd844b0189042682882d720a9041e083810884a3038c9ff41f182223d02045c61903e2077438b401b84523cc404581b3003609d20a9c34302a5)))) (q (q (ReplayFast.packedGroup 6 0xe60ee802f0e020b0c22181ae806f0dc451182451075009e29580270886093a017c00103ba004401782ff00dd00be017800103ba0bcca5080c8805f0774bb28001005e00dc00881dd05e6000c34b80d5047201ec0918f3f02d63d32017c00100220e340ee82f3007a0ad401782fb01c20eec10f8373138a03540f840378022055401e803680130abc000c0950006000400882e100120004008803925860004008803d008100e60008009043a068414a8095002200f4114803902a2053ca3b950d006a0dcc90681f080730004961801080130984000c001012a00e40298229159600240008095000608a41178b8f16e20e142c58cd5169a011c5b286e509c23684be0800d06a222ba023c229000200245b8822f171e0e142c58cd5169a15a42b385590ac64604006804d170207043ff83872d3500260008229045e02d2000c0950072014c1178001191a2ccc1c1836129d258043d8915f006a1e943fe80470012307c0568d7d023a36b46584047845e025401c8053166632341b08567008e0e9c02480f91399012611784491919011e11781451919010e8af87fd0f621a0c1ee800c80030254000838b0072014c2ac856300862c24a5587b1008e070463f40478072025402980db1611010e04a800300020e2c0c0803900a60364a5594af1c9e1ec48af869f0d421b743d2889f0ffa0d8cb4d895f053e2b6c37480f2800303641c594ab0f6a1de4021878f00020a6c3a7809500ee50ec1668034800303641c594ab0f6a1de4021822f04aa00e4117809500a60454a5587b10f4a0dbcb008035000236b4105967702760032021c74f012a000c117859b04960a4c257845d006a0954000862326a500e603580392585010604a82290ac60c5c0aa844b020500e60358155012a08a401bd4870bb100be0ee81f6805b033c1644011807a01aa007c0410531002660f829d19190016245829880030004004800f052a04a4058861b0086091c3338005002201441668711018a04bc24a802f0ad2000caf48f1d006e07b4005401181620a94707814c800b003c002832f000500160048043001e000414a8129016223241f4800523ea01c414095d31aea0044152829b00e6409c10980ef014208dc94c4011801e0a5400080710502002409488c91ade00e41448c00800b00240028043001e000414a812901622324008817d048e011c6b7827b005a0cdc299806a805b04a4058808300be00b4af44047854a0a6c707808280230bb4007c00500d601bc0078247025e12240e9400f8002003c86180090022011c05840118002010c00882a505361a4a008c0090002003c861852b00860204002804903a6430c167861b09160adc33586ff00220ddc0a581b902263ada007c04900860004002800902520804244848b0902003c025808100d6333c1708003012a0c5412983430dfd003e10082a5001d012e1008129056e1bfc1bb8081037206aa024c04b000200240248201091612240218057001d012603180430002001400490c302b6016c0cb800300ae0184324828f00ea012400580bc80b7010c0b380010096002402d80618cd6186c0d8405b8c92080c32482b70299012e03180430096015e0de82a48097000400481290162186c335864902b6430c021833500ea002a023c2cf033e437c0db40438336091c02b800500de01aa01cc2950002002413d81f51ade070c1f380b0802b01f40354001800a010c123812f00020014021824704c900060028c29000a00540488043008e00e4000804b0932016c152404b848e4cf408b4001800a00e400a809100860a8c1c7808f04860c040208ea10c2e2abc00093e306ea0ecc0e881e6808f002400a8005290e1764021809108a218049f183e7000601a4aef8130802b00540228009000a010c04893e301125a4c1f3828f00ca090408c80030096011c05e404b851e000c0758047826e582200ac009000a00540218451000a024200ac04300720052021c295012100e62268090802b00e400a8043051e293c3248395039d010e49783050aca0cb40484039848e185c4748499125e4ed4033828f0cd20a141104015848202ea002c009000a00cc14a801508a2011c464401580660a5400280090c52012caf48e0f06ee0054116806100a201b40948085031621e4b948039197a192c55d828f027e159417f40399c1e57a41bb803922fe00f407c804304fa484432b406d800a18a4707803300c20a54333805080c3001470782570c524e0400a95e9048e00cc14a8039007a002407c80612d5a33d4b5b829102520904005805e80c3001401c95e91c1e03e4314938100660a5401e800900c2010c0944061873a0d2400280392bd2383c07c8015045a0af4025824700660a5401e815900121134005805f1afe21d414780032772063403982f121f6081c86e405f80be000c1f580bc80bf0ca40c8401580660f940028247052a099400a81db080a037a00ac033052a00147078015001204a402dc667119500561238033052a099400280391c1e57a493f8015007a0214b629207093633f4021c00b005500ce0028009006642fc021803d040218740ad936b0cd6016c060809d2e4e002a02dc019040100ce0028033008757a412894468067001400480430066080430e936b0cd600641474043801200140ad82010067010cac44005801200cc036805d0006) (q (ReplayFast.packedGroup 5 0x88c06284d100320d04137401980321c4c071862326f20d7c35a80a700662f4a00dc0010312012c018815900fe21a42688247003606640168ed105c20aa418d8d770006558c01782ab18cd00b60ac8090804f00740238026803700041238223065a1c4400d87892f09006e0008247018a0cb40c481070616120402285751e62006c28f81b2804f000400e8027009600ec1968035005a02a201dc03b00f205ec03f806a807700ec0258011008600b407d878b115601ac0f7960d13d2000a021c1590122055201dc17f070a0d84b4e87fd0ffe22ac0df87a5113e58440218858804f0074013804d03de004cb4d87fd15fe22acb06803a809b0074013804b06c60b2406780472d3a200c3c780fb002a2b6a025c001096a022a023c0110041009e0088b08803b004400e8b09004e007456596f522be0d8c3fe81952d39007600e8027008e00445b88935070a162c66a804d0f461eb445588a92c2221648ba95c30c6e182c355804b10390136000801116e20dbc6918035065a05ec02e93870006092c83182dd17020944006831f167d011e0bf838b2dea03641b787b1295e393c4af87a5113e010e350869f22ea1aac02340278022009c5848b33159616b40cc81c5039a0604a748247164a000c3dc85730069009e00e8011004e066411281cd03ae05d41238035015e3d940ab8164804f32345c783832956205c8af8c1f0ffa010c14b809e803b0044035801d004e32345998b8f0b160dbc1c185ad2956205c47c861f0f62307c006862b18e100760358011003a2c2456596f522be1ff43e88ada803b1ccc0358011003a2dc449a83850b161dd42d58cd5001a013c5a6837716ca282c3ff8387013d0076000801106de01ac1c5801d01b6580463f8035024e013200ec01d00d50136135806e804f08940e681d700060544013404980020122017c001048e0314017810701261474a22404b8dd21e943ff8361070e5a72024cbc528f206ca023d65901e5009e287802680830d3c08a403d8222051a00ec753003900e61128eaa806f02dc46b403182a636fa017c153028500a601e833c804f0484803401180020774157802f03ba1c7400881550062189c00081dd294200bc38e802905fe009c17987cd0062178c46d8282806307741c7802f2a2a0d52017c029002205542278260805305740008030804f00040ee803d005e1c0416187170136009c07f82ff014606b415586b10db1009e0ee802f0e020b0c04d8717004e028c3358647059e0f02013c001005e077438082c3004e026c38b956303ae0bcc17f8667039600e417e822103521584014813d006e4c0c36c85f5235e00d412480e901a1) (ReplayFast.packedGroup 4 0x6f45fd4001802200d42c3845d039a32342d589dd02b21d3c0f28115008205fc1b7801f0166006c3d187a90d021a1439288ab10561fdc3c7882509b208ecab883d318aa0e240038001001a1a84012820b09ba207c2f087dd002603dc3fa80150541009e00180050e9e076200fc011003e36e40068193044d003e0088005028e004400181cd000a175405a8029022a1d3c15882a7006e091c01a836f001e12c4b00402386c2071a00ec0af0dd2453407e401b9a46522c0af4019839a075c0a84001800212b200bc0010445004e069876b0306034c06b83d70ee602ac11d400f806a16240578b71027a00fc0078c8d071604aa007c45d0b5a07340eb800318aa39b409287b5033a3312002c013001e00a400292c301fd003e0148017001e58d200bc029000a03fc00881bd0d2e0a6c152812c800b000410c80c500520cb4002806b2586005c04994330361005e014800f24d5004e008801d004e00646468011033207140e692f9002e00b412380030026037400d853303490066013801d0032008c599802d844a211a011c01301ba2ccc0e281cd00462c9200cc027003a004401080188037089401c971b1ec900660008019065a012c16480cf11e600d200cc04700360374b06804902f60064123823309a2068c1074019800200acb0680490332))) (q (ReplayFast.packedGroup 3 0x3e1648018801700143a78055061a058c003819d03ae0044005871d0bd21894369800f007a044c7f5400f80560264100400d831e0002003c00309a205e40024003800a1d3c12380168003000c002874f03b2004400181cd0002003c002874f027a00d4006800703ca045401088f2801b1d3c06780d9016a0794160887f022a33ec08d80af0b121ba418d87a90f4e1e9441287a10ffe08ec01183d301ce05bc08780590415001e00080110006073400280b50706003c09e94ab0f6a1e3c003829f04a9001e0ac80fb002a0952000c005004e00d409e801100060734646800f000202d4b7a87b10f4a208cb2c8673022a) (q (ReplayFast.packedGroup 2 0x596401a400993321e8a003c0050e9e001c0ce80550d4a0754002874f05a6001400180110016001c3a7805504f6002401a839d04fe0acc14b830d0db6058c0ce81d7027a05d408d887d03d21c74369817b00f20074192871515a10026002874f00aa09fc0eb8003000203fc29980092e0a00340078d091701) (ReplayFast.packedGroup 0 0x143a78017000e000c0088001000a08642bb8233006a0454105817f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39165 : (runProg 6 (evenMask 217) (s39165,get4 s39165 0) p39165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h56 h62 h72 h74 h80 h84 h87 h92 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R (R Z7298 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z994,(R (R Z4607 u56 56) u120 120),Z994,Z994⟩,⟨(R u39 Z1770 39),Z5468,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2522,Z6404,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z160 8),Z3841,(R (R Z7453 u16 16) u80 80),(R u8 Z160 8)⟩,⟨(R u87 Z1186 87),Z4982,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1951,Z5737,Z1951,Z1951⟩,⟨(R u62 Z2742 62),Z6614,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4152,Z7646,(R u65 Z446 65)⟩,⟨Z1402,Z5139,Z1402,Z1402⟩,⟨Z2179,Z6028,Z2179,Z2179⟩,⟨(R u124 Z3035 124),(R Z6818 u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4353 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),(R Z6212 u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,Z6992,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,Z7375,(R u65 Z28 65)⟩,⟨Z1015,(R (R Z4679 u56 56) u120 120),Z1015,Z1015⟩,⟨(R u44 Z1823 44),Z5587,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2554 113),Z6454,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3875,(R (R Z7481 u16 16) u80 80),Z244⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5008 u56 56) u120 120),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u39 Z1983 39),Z5802,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2804 39),Z6719,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z518,Z4203,(R Z7700 u92 92),Z518⟩,⟨Z1425,Z5172,Z1425,Z1425⟩,⟨Z2233,Z6068,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6838 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),Z4447,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,(R Z5342 u84 84),Z1606,Z1606⟩,⟨(R u45 Z2385 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3434,(R (R Z7072 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R (R Z7413 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1108,Z4906,Z1108,Z1108⟩,⟨Z1848,Z5637,Z1848,Z1848⟩,⟨(R u49 Z2591 49),(R Z6498 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z293,Z4062,(R Z7517 u92 92),Z293⟩,⟨Z1310,Z5058,Z1310,Z1310⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5958,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u62 Z2953 62),Z6767,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z550,Z4252,Z7817,Z550⟩,⟨(R u93 Z1487 93),(R Z5207 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2260 44),Z6122,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3254,(R (R (R Z6902 u16 16) u74 74) u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4499 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z5376 u84 84),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u44 Z2452 44),(R (R Z6325 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3495,Z7131,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u1 Z104 1)⟩,⟨Z1136,(R Z4943 u84 84),Z1136,Z1136⟩,⟨(R u109 Z1905 109),(R (R Z5676 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2652 u60 60),Z6548,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4106 u56 56) u120 120),(R Z7579 u92 92),(R u8 Z354 8)⟩,⟨(R Z1358 u74 74),Z5091,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2096 45),(R Z5988 u92 92),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3016,Z6793,Z3016,Z3016⟩⟩,⟨⟨Z573,(R (R (R Z4298 u56 56) u84 84) u120 120),Z573,Z573⟩,⟨(R u29 Z1503 29),Z5252,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),(R Z6172 u74 74),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z6941 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4539 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1736,Z5436,Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6352,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,(R (R (R Z7200 u16 16) u74 74) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,Z7307,(R u1 Z11 1)⟩,⟨Z998,Z4651,Z998,Z998⟩,⟨Z1799,Z5475,Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z6414,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3848,(R (R Z7459 u16 16) u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨(R u87 Z1193 87),Z4990,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1962,(R (R Z5743 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u62 Z2754 62),Z6660,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z460,Z4163,Z7661,Z460⟩,⟨(R Z1408 u92 92),(R (R Z5144 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2186 u74 74) u108 108),Z6040,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3044,Z6823,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4367,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),Z5302,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2338 45),(R Z6224 u74 74),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3363,Z7011,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u65 Z32 65)⟩,⟨(R Z1065 u23 23),Z4692,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1828,Z5593,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6462,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3879,(R (R Z7486 u16 16) u80 80),(R u8 Z258 8)⟩,⟨(R u29 Z1255 29),Z5024,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1994 39),Z5838,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6733 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z529,Z4219,(R Z7707 u92 92),Z529⟩,⟨(R Z1439 u60 60),Z5178,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2238 u108 108),Z6082,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6845,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4454 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1628,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1628,Z1628⟩,⟨(R u45 Z2395 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,(R (R Z7078 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R (R Z7421 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1117,Z4916,Z1117,Z1117⟩,⟨Z1856,(R (R Z5643 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z6510 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4075,Z7530,(R Z297 u72 72)⟩,⟨Z1322,Z5068,Z1322,Z1322⟩,⟨(R u8 Z2048 8),Z5966,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u62 Z2965 62),Z6778,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z556,(R Z4266 u84 84),Z556,Z556⟩,⟨(R u93 Z1491 93),Z5216,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6130,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3260,(R Z6911 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4515,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5384 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2482 u108 108),(R (R Z6332 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3503,Z7146,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R (R (R Z7439 u16 16) u80 80) u92 92),(R u65 Z118 65)⟩,⟨Z1143,(R (R (R Z4948 u56 56) u84 84) u120 120),Z1143,Z1143⟩,⟨Z1924,Z5693,Z1924,Z1924⟩,⟨(R u124 Z2668 124),Z6560,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z360 8),Z4119,Z7594,(R u8 Z360 8)⟩,⟨Z1365,Z5096,Z1365,Z1365⟩,⟨(R u109 Z2121 109),Z5996,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3021 u60 60),Z6800,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4312 u84 84),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5259,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2321 109),(R Z6180 u74 74),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩,⟨⟨Z936,Z4563,Z936,Z936⟩,⟨Z1751,Z5443,Z1751,Z1751⟩,⟨(R u113 Z2509 113),(R Z6360 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3579,(R Z7218 u74 74),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7326,(R u65 Z20 65)⟩,⟨Z1002,(R (R Z4659 u56 56) u120 120),Z1002,Z1002⟩,⟨(R Z1814 u103 103),Z5489,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z6428,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3855,(R (R Z7465 u16 16) u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨(R u87 Z1198 87),Z4996,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1968,(R (R Z5757 u56 56) u120 120),Z1968,Z1968⟩,⟨(R (R Z2781 u120 120) u126 126),Z6680,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z475,(R (R Z4174 u56 56) u120 120),(R Z7688 u92 92),Z475⟩,⟨Z1412,Z5151,Z1412,Z1412⟩,⟨(R u44 Z2194 44),Z6052,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 Z3083 124),Z6828,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4428,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5314 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z6240,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3397,(R Z7057 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R (R Z7405 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z4696 u56 56) u120 120),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u44 Z1833 44),Z5607,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2577 49),Z6476,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3883,(R Z7490 u92 92),(R u8 Z263 8)⟩,⟨(R u93 Z1286 93),(R (R Z5038 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2001 39),(R (R Z5849 u56 56) u120 120),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2927 113),(R Z6748 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,Z4234,(R Z7731 u92 92),Z541⟩,⟨(R u29 Z1473 29),Z5186,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2244 44),Z6096,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6853,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z771 u80 80),Z4467,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1632 u16 16),(R Z5357 u84 84),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u109 Z2409 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3462,(R Z7096 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R (R Z7425 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1122,Z4928,Z1122,Z1122⟩,⟨(R Z1865 u108 108),Z5656,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2615 113),(R Z6520 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4083,Z7565,(R u8 Z302 8)⟩,⟨Z1329,(R Z5076 u84 84),Z1329,Z1329⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5972 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2986 124),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z561,(R Z4280 u84 84),Z561,Z561⟩,⟨(R u93 Z1495 93),Z5236,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2301 45),Z6138,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z3267 62),(R (R Z6932 u16 16) u80 80),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z901,Z4527,Z901,Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6338 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3521,(R (R (R Z7190 u16 16) u74 74) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R (R Z7444 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1147,Z4957,Z1147,Z1147⟩,⟨Z1940,(R (R Z5704 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u49 Z2688 49),Z6580,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4128 u84 84),Z7618,(R u8 Z369 8)⟩,⟨Z1376,Z5120,Z1376,Z1376⟩,⟨(R u44 Z2138 44),Z6008,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3026 124),Z6806,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R (R Z612 u74 74) u80 80) u92 92),Z4331,(R (R (R Z612 u74 74) u80 80) u92 92),(R (R (R Z612 u74 74) u80 80) u92 92)⟩,⟨(R u93 Z1527 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),(R (R Z6190 u74 74) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3326,Z6963,Z3326,Z3326⟩⟩,⟨⟨(R Z962 u23 23),Z4587,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1755,(R (R Z5450 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6368,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R (R Z7239 u74 74) u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7347 u92 92),(R u65 Z24 65)⟩,⟨Z1006,Z4672,Z1006,Z1006⟩,⟨Z1819,(R (R Z5495 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z6440,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z218,Z3866,(R (R Z7476 u16 16) u80 80),Z218⟩,⟨Z1212,Z5002,Z1212,Z1212⟩,⟨Z1973,(R (R Z5779 u56 56) u120 120),Z1973,Z1973⟩,⟨(R Z2785 u126 126),Z6704,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z483,Z4188,(R Z7694 u92 92),Z483⟩,⟨Z1418,Z5158,Z1418,Z1418⟩,⟨Z2204,(R Z6060 u92 92),Z2204,Z2204⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6833 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z696,Z4441,Z696,Z696⟩,⟨(R u93 Z1592 93),(R Z5321 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2381 u126 126),Z6256,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3417,(R (R Z7068 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R (R Z7409 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1101,(R (R Z4718 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1837,Z5618,Z1837,Z1837⟩,⟨(R u49 Z2587 49),Z6488,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,Z4050,(R Z7501 u92 92),Z283⟩,⟨(R u93 Z1299 93),(R (R Z5047 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2032 39),(R (R Z5865 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2939 113),(R Z6755 u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z545,(R (R Z4239 u56 56) u120 120),Z7770,Z545⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5196 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u44 Z2251 44),Z6108,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3235 u61 61),(R (R Z6886 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z776,Z4490,Z776,Z776⟩,⟨(R Z1654 u92 92),(R Z5368 u84 84),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u109 Z2421 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3467,(R Z7120 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R (R Z7430 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1132,(R Z4939 u84 84),Z1132,Z1132⟩,⟨(R Z1869 u108 108),Z5666,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2628,Z6536,Z2628,Z2628⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4099,Z7570,(R u39 (R u8 Z309 8) 39)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z5082 u84 84),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R Z2997 u126 126),(R (R Z6787 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z565,(R Z4292 u84 84),Z565,Z565⟩,⟨(R u93 Z1499 93),Z5247,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z6154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3296 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z926,Z4534,Z926,Z926⟩,⟨Z1730,(R Z5407 u84 84),Z1730,Z1730⟩,⟨(R u49 Z2493 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3531,(R (R (R Z7194 u16 16) u74 74) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R (R Z7449 u16 16) u80 80),Z141⟩,⟨(R u87 Z1180 87),Z4965,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1947,Z5720,Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z6592,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4142,(R Z7637 u92 92),(R (R u8 Z377 8) u16 16)⟩,⟨Z1383,Z5129,Z1383,Z1383⟩,⟨(R u44 Z2152 44),Z6018,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3031 124),Z6810,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4342,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1532 93),Z5278,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),(R Z6198 u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R Z6982 u92 92),Z3335,Z3335⟩⟩,⟨⟨Z990,Z4599,Z990,Z990⟩,⟨Z1761,Z5459,Z1761,Z1761⟩,⟨(R u113 Z2517 113),Z6388,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3596,(R Z7249 u74 74),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,(R (R Z7299 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z995,(R (R Z4608 u56 56) u120 120),Z995,Z995⟩,⟨(R u39 Z1782 39),(R (R Z5469 u56 56) u120 120),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2523 49),(R Z6406 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z165,Z3843,(R (R Z7455 u16 16) u80 80),Z165⟩,⟨(R u87 Z1187 87),Z4984,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1954,Z5738,Z1954,Z1954⟩,⟨Z2744,Z6620,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z447 65),Z4155,Z7652,(R u65 Z447 65)⟩,⟨Z1403,Z5141,Z1403,Z1403⟩,⟨(R Z2183 u108 108),Z6030,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3037,Z6819,Z3037,Z3037⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4354 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1556 29),Z5297,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6216 u74 74),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3355,Z6995,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,Z7386,(R u65 Z29 65)⟩,⟨Z1042,(R (R Z4680 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1824,Z5589,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6456,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3876,(R (R Z7482 u16 16) u80 80),Z247⟩,⟨(R u87 Z1229 87),Z5011,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u39 Z1984 39),(R (R Z5803 u56 56) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6720 u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z519,Z4208,(R Z7702 u92 92),Z519⟩,⟨Z1427,Z5173,Z1427,Z1427⟩,⟨Z2235,Z6070,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6839,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z722 u74 74),Z4450,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1617,(R Z5343 u84 84),Z1617,Z1617⟩,⟨(R u45 Z2386 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,(R (R Z7073 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R (R Z7414 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1111,Z4911,Z1111,Z1111⟩,⟨Z1850,Z5638,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z6500 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4069,(R Z7519 u92 92),(R Z294 u72 72)⟩,⟨Z1316,Z5060,Z1316,Z1316⟩,⟨Z2041,Z5960,Z2041,Z2041⟩,⟨Z2956,(R Z6768 u92 92),Z2956,Z2956⟩⟩,⟨⟨Z551,(R Z4254 u84 84),Z551,Z551⟩,⟨(R u93 Z1488 93),Z5209,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2264 44),Z6124,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3255,(R (R Z6906 u74 74) u92 92),Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4500 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2459 u16 16),(R (R Z6326 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3496,Z7137,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u65 Z115 65)⟩,⟨Z1137,(R Z4945 u84 84),Z1137,Z1137⟩,⟨(R u109 Z1906 109),Z5679,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6552,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4107 u56 56) u120 120),(R Z7580 u92 92),(R u8 Z356 8)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5092,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2110 109),Z5990,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3017,Z6794,Z3017,Z3017⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4299 u56 56) u84 84) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5253,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2318 109),(R (R (R Z6173 u16 16) u74 74) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,(R (R Z6944 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4540 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1737,Z5437,Z1737,Z1737⟩,⟨(R u113 Z2506 113),Z6354,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,(R (R (R Z7201 u16 16) u74 74) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R Z7309 u92 92),(R u1 Z16 1)⟩,⟨Z999,Z4652,Z999,Z999⟩,⟨Z1800,(R (R Z5477 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z6416,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3850,(R (R Z7460 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R u87 Z1195 87),Z4991,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1963,Z5746,Z1963,Z1963⟩,⟨(R Z2757 u56 56),Z6664,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z465,Z4164,Z7662,Z465⟩,⟨(R Z1409 u92 92),Z5147,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2187 u74 74),(R (R Z6042 u16 16) u80 80),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3051,Z6824,Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4422,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6228 u74 74),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3392,Z7022,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R (R Z7401 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z4693 u56 56) u120 120),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u44 Z1829 44),(R (R Z5594 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2574,Z6470,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z260 8),Z3880,(R (R Z7487 u16 16) u80 80),(R u8 Z260 8)⟩,⟨(R u29 Z1261 29),(R (R Z5025 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1996 39),(R (R Z5839 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2895 49),Z6736,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,Z4227,(R Z7711 u92 92),Z531⟩,⟨(R u29 Z1468 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2239 u108 108),Z6084,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6847,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4455 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1629 u16 16),(R Z5352 u84 84),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6304 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3456,(R (R Z7080 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R (R Z7422 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1118,(R (R Z4917 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1857,Z5646,Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R Z6512 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z298,Z4078,Z7533,Z298⟩,⟨Z1323,(R (R Z5069 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2067,Z5968,Z2067,Z2067⟩,⟨(R Z2970 u60 60),(R (R Z6779 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z557,(R Z4268 u84 84),Z557,Z557⟩,⟨(R u93 Z1492 93),Z5217,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6132,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3261,(R Z6912 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z883,Z4519,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6334 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3505,(R (R (R Z7173 u16 16) u74 74) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3797,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u65 Z125 65)⟩,⟨Z1144,Z4953,Z1144,Z1144⟩,⟨Z1934,(R (R Z5694 u56 56) u120 120),Z1934,Z1934⟩,⟨(R (R Z2677 u84 84) u120 120),Z6564,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u8 Z363 8),Z4123,Z7596,(R u8 Z363 8)⟩,⟨Z1368,(R (R Z5098 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z5998,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3022 u60 60),Z6801,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u44 Z581 44),Z4318,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1508 29),Z5261,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R Z6184 u74 74),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3323,Z6954,Z3323,Z3323⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4573 u56 56) u120 120),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1752,Z5445,Z1752,Z1752⟩,⟨(R u113 Z2510 113),Z6362,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3581,(R (R Z7227 u74 74) u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R Z7332 u92 92),(R u65 Z21 65)⟩,⟨Z1003,(R (R Z4660 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1815,(R (R Z5490 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6432,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3856,(R (R Z7466 u16 16) u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨(R u87 Z1199 87),Z4997,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1969,Z5768,Z1969,Z1969⟩,⟨(R (R Z2782 u120 120) u126 126),Z6692,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z478,(R (R Z4175 u56 56) u120 120),(R Z7689 u92 92),Z478⟩,⟨Z1414,Z5152,Z1414,Z1414⟩,⟨(R u44 Z2197 44),Z6054,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3089 124),(R Z6829 u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4431,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1583 93),(R Z5317 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2360 109),Z6248,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3399,Z7059,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R (R Z7406 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4706,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1834,Z5610,Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z6478,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z3884,Z7492,Z267⟩,⟨(R u93 Z1287 93),Z5042,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2002 39),(R (R Z5853 u56 56) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2928 113),(R (R (R Z6749 u16 16) u74 74) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,Z4236,Z7733,Z542⟩,⟨(R u29 Z1474 29),(R (R Z5189 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2246 44),Z6100,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3211,Z6855,Z3211,Z3211⟩⟩,⟨⟨(R Z772 u80 80),Z4468,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1641,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1641,Z1641⟩,⟨(R u109 Z2411 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3463,Z7099,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R Z7426 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1124,Z4930,Z1124,Z1124⟩,⟨(R Z1866 u108 108),Z5658,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2616 113),(R Z6524 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z4087,(R Z7567 u92 92),(R u39 (R u8 Z304 8) 39)⟩,⟨Z1330,(R Z5077 u84 84),Z1330,Z1330⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5974,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2987 124),(R (R Z6783 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z562,(R Z4288 u84 84),Z562,Z562⟩,⟨(R u93 Z1496 93),Z5238,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),Z6146,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u62 Z3268 62),(R (R Z6933 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z906,Z4528,Z906,Z906⟩,⟨Z1712,(R Z5402 u84 84),Z1712,Z1712⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6340 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3524,(R (R (R (R Z7191 u16 16) u74 74) u80 80) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R (R Z7445 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u87 Z1175 87),Z4959,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1943,Z5710,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z6584,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z372 8),Z4130,(R Z7633 u92 92),(R u8 Z372 8)⟩,⟨Z1380,Z5122,Z1380,Z1380⟩,⟨(R u44 Z2149 44),Z6012,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u124 Z3028 124),(R Z6807 u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4334,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5267,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),(R (R Z6192 u74 74) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3327,Z6966,Z3327,Z3327⟩⟩,⟨⟨(R u87 Z979 87),Z4594,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1756,Z5455,Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6378,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,(R (R Z7240 u74 74) u92 92),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,Z7362,(R u65 Z25 65)⟩,⟨Z1007,Z4673,Z1007,Z1007⟩,⟨(R u44 Z1820 44),Z5498,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2551 113),Z6444,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R (R Z7477 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u8 Z1213 8),Z5003,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1974,(R (R Z5785 u56 56) u120 120),Z1974,Z1974⟩,⟨(R (R Z2786 u120 120) u126 126),Z6713,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z512,(R Z4192 u84 84),(R Z7696 u92 92),Z512⟩,⟨Z1419,Z5159,Z1419,Z1419⟩,⟨Z2215,Z6062,Z2215,Z2215⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6834 u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4442,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨Z2382,Z6260,Z2382,Z2382⟩,⟨Z3422,(R (R Z7069 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R (R Z7410 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1102,(R (R Z4719 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u44 Z1838 44),(R (R Z5621 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2588 49),Z6492,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z290,Z4051,Z7506,Z290⟩,⟨Z1304,Z5050,Z1304,Z1304⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R Z5894 u16 16) u80 80),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2942,(R Z6758 u74 74),Z2942,Z2942⟩⟩,⟨⟨Z546,(R (R Z4240 u56 56) u120 120),Z7774,Z546⟩,⟨(R u93 Z1484 93),(R Z5197 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2253 44),(R (R Z6110 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3237 u61 61),Z6889,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4494,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R (R Z5369 u56 56) u84 84) u120 120),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u109 Z2424 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3488,(R Z7126 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R (R Z7431 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1133,(R Z4940 u84 84),Z1133,Z1133⟩,⟨(R Z1870 u108 108),(R (R Z5668 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6538,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u87 Z340 87),Z4102,Z7572,(R u87 Z340 87)⟩,⟨(R Z1355 u92 92),(R (R (R Z5084 u56 56) u84 84) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2084 45),Z5982,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,(R (R Z6788 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z567,(R Z4294 u84 84),Z567,Z567⟩,⟨Z1500,Z5248,Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z6156,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3297 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z927,Z4536,Z927,Z927⟩,⟨Z1733,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2496 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3533,(R (R (R Z7196 u16 16) u74 74) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3821,(R (R Z7450 u16 16) u80 80),(R u8 Z152 8)⟩,⟨(R u87 Z1181 87),Z4979,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1948,(R (R Z5721 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z6596,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4144,(R Z7641 u92 92),(R (R u8 Z378 8) u16 16)⟩,⟨Z1384,Z5132,Z1384,Z1384⟩,⟨Z2156,Z6020,Z2156,Z2156⟩,⟨(R u124 Z3032 124),Z6812,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108),Z4343,(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108),(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1534 93),Z5280,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),(R Z6200 u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R Z6984 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z991,Z4600,Z991,Z991⟩,⟨Z1762,(R (R Z5460 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z6392,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,(R Z7267 u74 74),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R (R Z7305 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z996,Z4619,Z996,Z996⟩,⟨(R u39 Z1783 39),Z5472,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2524 49),(R Z6408 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z176,Z3845,(R (R Z7457 u16 16) u80 80),Z176⟩,⟨(R u87 Z1190 87),Z4985,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1957,(R (R Z5739 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u62 Z2751 62),Z6624,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z452 65),Z4156,Z7654,(R u65 Z452 65)⟩,⟨Z1406,Z5142,Z1406,Z1406⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6034 u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3038,Z6820,Z3038,Z3038⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4355 u56 56) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1557 29),Z5298,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2336 45),(R Z6218 u74 74),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3357,Z6996,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R (R Z7398 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u29 Z1050 29),Z4690,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1826 44),Z5591,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2556 113),Z6458,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3877,(R (R Z7484 u16 16) u80 80),(R u8 Z249 8)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5014,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z1987 39),(R (R Z5807 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u87 Z2828 87),Z6723,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z522,Z4211,(R Z7704 u92 92),Z522⟩,⟨Z1430,(R (R Z5174 u56 56) u120 120),Z1430,Z1430⟩,⟨(R Z2236 u108 108),Z6078,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 Z3169 62),Z6840,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z724,Z4452,Z724,Z724⟩,⟨Z1624,(R Z5345 u84 84),Z1624,Z1624⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6298 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3452,(R (R Z7074 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R (R Z7415 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1114,Z4912,Z1114,Z1114⟩,⟨Z1851,(R (R Z5639 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u113 Z2603 113),(R Z6502 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4070,(R Z7521 u92 92),(R Z295 u72 72)⟩,⟨Z1317,Z5062,Z1317,Z1317⟩,⟨(R u8 Z2043 8),(R Z5962 u74 74),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u62 Z2963 62),Z6773,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z554,(R Z4262 u84 84),Z554,Z554⟩,⟨(R u93 Z1489 93),Z5211,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6126 u92 92),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3258,(R Z6907 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4511,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5381 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2469,(R (R Z6328 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3498,Z7139,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u65 Z116 65)⟩,⟨Z1140,(R Z4946 u84 84),Z1140,Z1140⟩,⟨(R u109 Z1917 109),(R (R Z5689 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6554,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4108 u56 56) u120 120),(R Z7582 u92 92),(R u8 Z357 8)⟩,⟨Z1360,Z5093,Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z5992,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,(R Z6795 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u44 Z575 44),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1505 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z6174 u16 16) u74 74) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,(R (R Z6945 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z933 u84 84),Z4551,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1749,Z5438,Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z6356,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,(R Z7205 u74 74),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7314,(R u1 Z18 1)⟩,⟨Z1000,Z4656,Z1000,Z1000⟩,⟨(R Z1812 u103 103),Z5480,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),Z6418,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3852,(R (R Z7462 u16 16) u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨(R u87 Z1196 87),Z4993,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1964,(R (R Z5749 u56 56) u120 120),Z1964,Z1964⟩,⟨Z2770,Z6668,Z2770,Z2770⟩⟩,⟨⟨Z471,Z4168,Z7681,Z471⟩,⟨(R Z1410 u92 92),Z5148,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z6044 u16 16) u80 80),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u124 Z3079 124),Z6826,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z5306,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3393,(R (R Z7053 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R (R Z7402 u16 16) u80 80),Z35⟩,⟨(R u93 Z1076 93),(R (R Z4694 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5603,Z1830,Z1830⟩,⟨Z2575,Z6472,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z261 8),Z3881,(R (R Z7488 u16 16) u80 80),(R u8 Z261 8)⟩,⟨(R u29 Z1266 29),Z5028,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1998 39),(R (R Z5843 u56 56) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2916 u61 61),(R Z6737 u92 92),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z536,Z4230,(R Z7718 u92 92),Z536⟩,⟨(R u29 Z1470 29),Z5182,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2240 u108 108),Z6092,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6848,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4456 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1630 u16 16),(R Z5353 u84 84),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3458,(R (R Z7081 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R (R Z7423 u16 16) u80 80) u92 92),Z88⟩,⟨Z1119,Z4920,Z1119,Z1119⟩,⟨Z1860,(R (R Z5649 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2613 113),(R Z6516 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4079,Z7552,(R Z299 u72 72)⟩,⟨Z1327,(R Z5073 u84 84),Z1327,Z1327⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5969 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R (R Z6780 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z559,(R Z4270 u84 84),Z559,Z559⟩,⟨(R u93 Z1493 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z6134,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3263,(R Z6921 u92 92),Z3263,Z3263⟩⟩,⟨⟨Z894,Z4525,Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5397 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6336 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3506,(R (R Z7177 u74 74) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u65 Z126 65)⟩,⟨Z1145,Z4954,Z1145,Z1145⟩,⟨Z1936,Z5697,Z1936,Z1936⟩,⟨Z2681,Z6570,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z365 8),Z4124,Z7599,(R u8 Z365 8)⟩,⟨Z1369,Z5101,Z1369,Z1369⟩,⟨Z2133,Z6000,Z2133,Z2133⟩,⟨(R Z3023 u60 60),Z6803,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u44 Z585 44),Z4326,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5262,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2323 109),(R Z6186 u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3324,Z6956,Z3324,Z3324⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4575 u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1753,Z5447,Z1753,Z1753⟩,⟨(R u113 Z2511 113),Z6364,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3582,(R Z7230 u74 74),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7334,(R u65 Z22 65)⟩,⟨Z1004,Z4670,Z1004,Z1004⟩,⟨(R Z1817 u103 103),Z5493,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),Z6434,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3857,(R (R Z7467 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u87 Z1200 87),(R (R Z4998 u56 56) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1971,(R (R Z5770 u56 56) u120 120),Z1971,Z1971⟩,⟨(R Z2783 u120 120),Z6694,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z480,(R (R Z4176 u56 56) u120 120),(R Z7691 u92 92),Z480⟩,⟨Z1415,(R (R Z5153 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u44 Z2198 44),Z6056,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6830 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4434,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u87 Z1590 87) 93),(R Z5318 u84 84),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u109 Z2362 109),(R Z6250 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3412,Z7060,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R (R Z7407 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1095,Z4708,Z1095,Z1095⟩,⟨(R u44 Z1835 44),Z5611,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2579 49),Z6480,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z3885,Z7495,Z281⟩,⟨(R u93 Z1292 93),(R (R Z5043 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z5856,Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z6752 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,(R (R Z4237 u56 56) u120 120),Z7742,Z543⟩,⟨(R u29 Z1475 29),(R Z5193 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 Z2247 44),(R Z6102 u74 74),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3232 u61 61),Z6857,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R Z773 u80 80),Z4475,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1647,(R Z5362 u84 84),Z1647,Z1647⟩,⟨(R u109 Z2412 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3464,Z7105,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7428 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1125,Z4932,Z1125,Z1125⟩,⟨Z1867,(R (R Z5659 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z6528 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z305 8),Z4094,Z7568,(R u8 Z305 8)⟩,⟨Z1342,(R Z5079 u84 84),Z1342,Z1342⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5976,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2988 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z563,(R Z4289 u84 84),Z563,Z563⟩,⟨(R u93 Z1497 93),Z5242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z6148,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3274,(R (R Z6934 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨Z907,Z4531,Z907,Z907⟩,⟨Z1723,(R Z5403 u84 84),Z1723,Z1723⟩,⟨(R u49 Z2490 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3525,(R (R (R Z7192 u16 16) u74 74) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R (R Z7447 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u87 Z1177 87),Z4961,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1945,(R (R Z5713 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z6586,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4132,(R Z7634 u92 92),(R (R u8 Z374 8) u16 16)⟩,⟨Z1381,(R (R Z5123 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u44 Z2150 44),Z6014,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3029 124),Z6808,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108),Z4335,(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108),(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1529 93),Z5271,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2328 109),(R Z6194 u74 74),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,(R Z6971 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u87 Z980 87),Z4595,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1759,Z5457,Z1759,Z1759⟩,⟨(R u113 Z2515 113),Z6382,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3594,(R (R Z7242 u74 74) u92 92),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,Z7364,(R u65 Z26 65)⟩,⟨Z1008,(R (R Z4677 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1821,(R (R Z5499 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R Z6450 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R (R Z7478 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u8 Z1215 8),Z5005,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1975,(R (R Z5798 u56 56) u120 120),Z1975,Z1975⟩,⟨Z2787,(R Z6714 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z513,Z4195,(R Z7697 u92 92),Z513⟩,⟨Z1421,(R (R Z5161 u56 56) u120 120),Z1421,Z1421⟩,⟨Z2230,Z6064,Z2230,Z2230⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6836 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4443,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u93 (R u87 Z1594 87) 93),(R Z5340 u84 84),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u45 Z2383 45),Z6280,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3430,(R (R Z7070 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3730,(R (R Z7411 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1105,(R (R Z4720 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1845,Z5632,Z1845,Z1845⟩,⟨(R u49 Z2589 49),(R Z6494 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z291,Z4055,(R Z7513 u92 92),Z291⟩,⟨Z1307,(R (R Z5053 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u39 Z2035 39),Z5954,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2946,(R Z6761 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z547,Z4250,Z7775,Z547⟩,⟨(R u93 Z1485 93),(R Z5203 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2255 44),Z6114,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3242,Z6893,Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4496,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1656 u80 80),(R Z5373 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2435,(R (R Z6318 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3489,Z7128,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,(R (R Z7432 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1134,(R Z4941 u84 84),Z1134,Z1134⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5673,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6540,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u87 Z343 87),Z4104,Z7576,(R u87 Z343 87)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5087 u84 84),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2089 45),Z5984,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3011,(R (R Z6791 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z568,(R Z4296 u84 84),Z568,Z568⟩,⟨(R u29 Z1501 29),Z5249,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z6160,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3300,(R (R Z6938 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z928,(R (R Z4537 u56 56) u120 120),Z928,Z928⟩,⟨Z1734,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2497 49),(R (R Z6348 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3546,(R (R (R Z7197 u16 16) u74 74) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3823,(R (R Z7451 u16 16) u80 80),(R u8 Z158 8)⟩,⟨(R u87 Z1183 87),Z4980,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1949,Z5724,Z1949,Z1949⟩,⟨Z2731,Z6608,Z2731,Z2731⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4148,Z7643,(R (R u8 Z379 8) u16 16)⟩,⟨Z1385,Z5133,Z1385,Z1385⟩,⟨Z2161,Z6022,Z2161,Z2161⟩,⟨(R u124 Z3033 124),Z6813,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z618,Z4347,Z618,Z618⟩,⟨(R Z1552 u126 126),(R (R Z5281 u56 56) u120 120),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6202 u74 74),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3339,(R Z6986 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z992,(R (R Z4605 u56 56) u120 120),Z992,Z992⟩,⟨Z1763,Z5463,Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z6396,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R (R Z7306 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z997,Z4620,Z997,Z997⟩,⟨Z1789,Z5474,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6412,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z182,Z3847,(R (R Z7458 u16 16) u80 80),Z182⟩,⟨(R u87 Z1192 87),(R (R Z4987 u56 56) u120 120),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1961,Z5742,Z1961,Z1961⟩,⟨Z2753,Z6656,Z2753,Z2753⟩⟩,⟨⟨(R Z455 u74 74),Z4162,Z7658,(R Z455 u74 74)⟩,⟨(R Z1407 u92 92),Z5143,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6036 u74 74),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3042,Z6821,Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4356 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6220 u74 74),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3359,Z7004,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R (R Z7399 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u29 Z1051 29),Z4691,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1827 44),Z5592,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2557 113),Z6460,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3878,(R (R Z7485 u16 16) u80 80),(R u8 Z251 8)⟩,⟨Z1254,(R (R Z5017 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u39 Z1989 39),(R (R Z5813 u56 56) u120 120),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u87 Z2831 87),Z6726,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z524,Z4215,(R Z7706 u92 92),Z524⟩,⟨(R Z1437 u60 60),Z5177,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2237 u108 108),Z6080,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 Z3175 62),Z6842,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4453 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1627 u16 16),(R Z5346 u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2394 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3454,(R (R Z7077 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R (R Z7417 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1116,Z4914,Z1116,Z1116⟩,⟨Z1854,Z5642,Z1854,Z1854⟩,⟨(R u113 Z2604 113),(R Z6504 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4074,Z7528,(R Z296 u72 72)⟩,⟨Z1321,Z5064,Z1321,Z1321⟩,⟨(R u8 Z2045 8),(R Z5964 u74 74),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u62 Z2964 62),Z6776,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z555,(R Z4264 u84 84),Z555,Z555⟩,⟨(R u93 Z1490 93),Z5213,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6128 u92 92),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3259,(R Z6909 u74 74),Z3259,Z3259⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4512,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5383 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2475,(R (R Z6330 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3500,Z7143,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u65 Z117 65)⟩,⟨Z1142,(R Z4947 u84 84),Z1142,Z1142⟩,⟨(R Z1920 u103 103),Z5692,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2662 124),Z6556,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z359 8),Z4118,(R Z7583 u92 92),(R u8 Z359 8)⟩,⟨Z1362,Z5095,Z1362,Z1362⟩,⟨(R u109 Z2116 109),Z5994,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3020 u60 60),Z6797,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z579,(R Z4311 u84 84),Z579,Z579⟩,⟨(R u29 Z1506 29),Z5257,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z6176 u16 16) u74 74) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,(R Z6948 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z934,Z4552,Z934,Z934⟩,⟨Z1750,(R (R Z5439 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R Z6358 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,(R Z7209 u74 74),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z7321 u92 92),(R u65 Z19 65)⟩,⟨Z1001,(R (R Z4658 u56 56) u120 120),Z1001,Z1001⟩,⟨(R Z1813 u103 103),Z5488,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3854,(R (R Z7463 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u87 Z1197 87),Z4995,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1966,Z5754,Z1966,Z1966⟩,⟨Z2779,Z6676,Z2779,Z2779⟩⟩,⟨⟨Z472,Z4172,Z7686,Z472⟩,⟨(R Z1411 u92 92),Z5150,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R u124 Z3080 124),Z6827,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z671,Z4427,Z671,Z671⟩,⟨(R u93 (R u87 Z1581 87) 93),(R (R Z5309 u56 56) u120 120),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u109 Z2357 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,Z7055,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R Z7403 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R (R Z4695 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1832 44),(R (R Z5604 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2576 49),Z6474,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3882,Z7489,(R u8 Z262 8)⟩,⟨(R u93 Z1281 93),Z5036,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1999 39),Z5846,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2921 113),Z6740,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z539,Z4231,(R Z7726 u92 92),Z539⟩,⟨(R u29 Z1471 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2243 44),Z6094,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6850,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z750,Z4466,Z750,Z750⟩,⟨(R Z1631 u16 16),(R Z5354 u84 84),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u45 Z2398 45),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3460,(R Z7084 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R (R Z7424 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1121,Z4924,Z1121,Z1121⟩,⟨Z1863,Z5654,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z6518 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z4080,Z7560,Z300⟩,⟨Z1328,(R Z5075 u84 84),Z1328,Z1328⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5970 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u124 Z2976 124),(R (R Z6781 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z560,(R Z4276 u84 84),Z560,Z560⟩,⟨(R u93 Z1494 93),Z5221,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),Z6136,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3264,Z6927,Z3264,Z3264⟩⟩,⟨⟨Z900,Z4526,Z900,Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5398 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2485 u80 80),(R (R Z6337 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3512,(R (R (R Z7188 u16 16) u74 74) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R (R (R Z7443 u16 16) u80 80) u92 92),(R u65 Z127 65)⟩,⟨Z1146,Z4956,Z1146,Z1146⟩,⟨Z1937,(R (R Z5698 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6572,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4126 u84 84),Z7606,(R u8 Z366 8)⟩,⟨Z1370,Z5117,Z1370,Z1370⟩,⟨Z2136,Z6006,Z2136,Z2136⟩,⟨(R Z3024 u60 60),Z6805,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4327,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5263,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2324 109),(R Z6188 u74 74),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,Z6958,Z3325,Z3325⟩⟩,⟨⟨Z960,(R (R Z4576 u56 56) u120 120),Z960,Z960⟩,⟨Z1754,Z5449,Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z6366,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3585,(R (R Z7238 u74 74) u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7341,(R u65 Z23 65)⟩,⟨Z1005,Z4671,Z1005,Z1005⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z6436,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R (R Z7474 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1201,Z5001,Z1201,Z1201⟩,⟨Z1972,(R (R Z5775 u56 56) u120 120),Z1972,Z1972⟩,⟨(R (R Z2784 u120 120) u126 126),Z6696,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z481,Z4187,(R Z7692 u92 92),Z481⟩,⟨Z1416,Z5156,Z1416,Z1416⟩,⟨(R u44 Z2199 44),(R Z6058 u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6831 u92 92),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4435,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5320 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2364 109),(R Z6252 u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3413,Z7066,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R (R Z7408 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1099,(R (R Z4717 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u44 Z1836 44),(R (R Z5613 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2586 49),Z6484,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z282,Z3886,Z7496,Z282⟩,⟨(R u93 Z1293 93),Z5046,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2031 39),(R (R Z5859 u56 56) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2934 113),(R (R Z6753 u74 74) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,(R (R Z4238 u56 56) u120 120),Z7747,Z544⟩,⟨(R u29 Z1477 29),(R Z5195 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2249 44),Z6106,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3234 u61 61),Z6872,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z774 u80 80),Z4479,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5364 u84 84),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u109 Z2420 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3465,Z7110,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R (R Z7429 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1127,(R (R Z4933 u56 56) u120 120),Z1127,Z1127⟩,⟨(R Z1868 u108 108),Z5662,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2626,Z6534,Z2626,Z2626⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4095,Z7569,(R u39 (R u8 Z307 8) 39)⟩,⟨Z1351,(R Z5081 u84 84),Z1351,Z1351⟩,⟨(R (R Z2082 u72 72) u120 120),Z5978,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2992,(R (R Z6785 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z564,(R Z4291 u84 84),Z564,Z564⟩,⟨(R u93 Z1498 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6152,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u62 Z3280 62),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z908,Z4532,Z908,Z908⟩,⟨Z1729,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1729,Z1729⟩,⟨(R u49 Z2492 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3528,(R (R (R Z7193 u16 16) u74 74) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3816,(R (R Z7448 u16 16) u80 80),Z139⟩,⟨(R u87 Z1179 87),(R (R Z4962 u56 56) u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1946,Z5718,Z1946,Z1946⟩,⟨(R u113 Z2713 113),Z6588,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4138,(R Z7635 u92 92),(R (R u8 Z375 8) u16 16)⟩,⟨Z1382,Z5127,Z1382,Z1382⟩,⟨(R u44 Z2151 44),Z6016,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3030 124),Z6809,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z4336,(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R u93 Z1531 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,(R Z6196 u74 74),Z2329,Z2329⟩,⟨Z3333,Z6974,Z3333,Z3333⟩⟩,⟨⟨(R Z986 u84 84),Z4596,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1760,Z5458,Z1760,Z1760⟩,⟨(R u113 Z2516 113),Z6386,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,(R (R Z7243 u74 74) u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,Z7372,(R u65 Z27 65)⟩,⟨Z1009,(R (R Z4678 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1822,(R (R Z5505 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2553 113),(R Z6452 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R (R Z7480 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u8 Z1218 8),Z5007,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1976,Z5801,Z1976,Z1976⟩,⟨(R u39 Z2801 39),(R (R Z6716 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z517,Z4202,(R Z7699 u92 92),Z517⟩,⟨Z1424,Z5164,Z1424,Z1424⟩,⟨Z2231,Z6066,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6837 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4446,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u93 Z1595 93),(R Z5341 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6293 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3433,(R (R (R Z7071 u16 16) u80 80) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u1 Z45 1)⟩,⟨Z1107,(R Z4905 u84 84),Z1107,Z1107⟩,⟨Z1847,(R (R Z5634 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2590 49),(R Z6496 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,(R Z4058 u84 84),(R Z7516 u92 92),Z292⟩,⟨Z1309,(R Z5057 u84 84),Z1309,Z1309⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5956,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u62 Z2952 62),(R (R Z6764 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z548,Z4251,Z7785,Z548⟩,⟨(R u93 Z1486 93),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2257 44),Z6116,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3245,(R Z6901 u74 74),Z3245,Z3245⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4498 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5375 u84 84),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u44 Z2440 44),(R (R Z6320 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3493,Z7129,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,(R (R Z7433 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1135,(R Z4942 u84 84),Z1135,Z1135⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5675,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2651 u56 56),Z6546,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4105 u56 56) u120 120),(R Z7578 u92 92),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5090,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2095 45),(R Z5986 u92 92),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3012,(R (R Z6792 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4297 u56 56) u84 84) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1502 29),Z5251,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z6162,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3309 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4538 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,Z5433,Z1735,Z1735⟩,⟨(R u49 Z2502 49),Z6350,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3563,(R (R (R Z7199 u16 16) u74 74) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3830,(R (R Z7452 u16 16) u80 80),(R u8 Z159 8)⟩,⟨(R u87 Z1184 87),Z4981,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1950,(R (R Z5734 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2734,Z6612,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z4151,Z7644,(R u1 Z408 1)⟩,⟨Z1400,(R (R Z5134 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2170,Z6024,Z2170,Z2170⟩,⟨(R u124 Z3034 124),Z6815,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4352,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z5284,Z1553,Z1553⟩,⟨(R u45 Z2333 45),(R Z6204 u74 74),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,(R Z6987 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z993,(R (R Z4606 u56 56) u120 120),Z993,Z993⟩,⟨Z1765,Z5464,Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6402,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3615,(R (R Z7297 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39165 ok39165)
