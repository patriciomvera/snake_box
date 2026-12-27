import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s36082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 140753864867950) (lf 57349)) (node (lf 1269787) (lf 7379508356586416799760) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 7895990184446622285868) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 16375676936) (lf 1843423) (lf 1843423))) (node (node (lf 22541666230281) (lf 107212048023568) (lf 22541666230281) (lf 22541666230281)) (node (lf 2751782949) (lf 8264916047727113371672) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878448541828) (lf 7896071253637961613364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 91268994875406) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 107215269134376) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 6715398554930970476572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980237) (lf 1062934733606715404) (lf 13758980237) (lf 13758980237)) (node (lf 16443539636) (lf 130853024677926) (lf 16443539636) (lf 16443539636))) (node (node (lf 810733704834072708) (lf 5756068777307456864272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 7896017198347805163550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1044926383417786406) (lf 135804116164759) (lf 135804116164759)) (node (lf 3424537) (lf 1099008062457217060) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 990895282651873428) (lf 900799095546380304) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 7527136367765052981292) (lf 12953559197) (lf 12953559197)) (node (lf 17248821465) (lf 7231952413996934955016) (lf 17248821465) (lf 17248821465))) (node (node (lf 110511187435657) (lf 107212584894488) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825541129) (lf 7084369463003828371480) (lf 3825541129) (lf 3825541129)) (node (lf 40136939708425) (lf 7527172402059630149686) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 8560172033800502018062) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96217938911371) (lf 1008900885470511148) (lf 96217938911371) (lf 96217938911371)) (node (lf 368657) (lf 7527091322972686172188) (lf 368657) (lf 368657)) (node (lf 12322848423038629232654) (lf 1071941932995690510) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 206716105588792) (lf 130855037943876) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 118207768879251) (lf 6641530507245635469328) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 8265105202209998159902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1107993270875504708) (lf 5973401673) (lf 5973401673)) (node (lf 3162407) (lf 1098986073566511160) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 7526974227183351070744) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 7527082325669036064814) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 8707836055084459556872) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 878307490923020316) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 8265105198911463276568) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906183) (lf 8265060189303468556360) (lf 128107668906183) (lf 128107668906183)) (node (lf 893005) (lf 1153040261795479572) (lf 893005) (lf 893005))) (node (node (lf 9731940489) (lf 1008905283517022260) (lf 9731940489) (lf 9731940489)) (node (lf 93089501971846011145191444) (lf 1008892084881047580) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 679955) (lf 747682760361295894) (lf 679955) (lf 679955)) (node (lf 140753462083774) (lf 129757942218856) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 7896026205551489900690) (lf 711647911196475408) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542169) (lf 963865983540641832) (lf 35737953542169) (lf 35737953542169)) (node (lf 123159866687640) (lf 134155989114984) (lf 123159866687640) (lf 123159866687640)) (node (lf 3522871) (lf 1098997069488259140) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 1026915284114751620) (lf 783709901133512728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 7896107279136445759534) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 16375709708) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 810737553727979550) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 864776894657396764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7181295691) (lf 972862740790706184) (lf 7181295691) (lf 7181295691)) (node (lf 7449976937) (lf 8560117995003019984918) (lf 7449976937) (lf 7449976937))) (node (node (lf 1946361877) (lf 963880277192015939) (lf 1946361877) (lf 1946361877)) (node (lf 134702322458773) (lf 7379472335485979164702) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 16509747227) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 7969741127546529169444) (lf 3227913) (lf 3227913))) (node (node (lf 10330573028832560988168) (lf 7084324422609508073488) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717040857240) (lf 105558351282216) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728715) (lf 8559928836122088685576) (lf 1728715) (lf 1728715)) (node (lf 3211591) (lf 1153049061244076102) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 1286299) (lf 8264952072126085890064) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 7379508371979579588652) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 6789140484234552836104) (lf 1826975) (lf 1826975))) (node (node (lf 79790579942186610048679940) (lf 1008885487811190800) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3825541159) (lf 7379481339386699038744) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 8265042163909842763828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 118756785979406) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750411) (lf 112163272884264) (lf 25840603750411) (lf 25840603750411)) (node (lf 385069) (lf 783712102304301084) (lf 385069) (lf 385069)) (node (lf 15906480325) (lf 140747891376140) (lf 15906480325) (lf 15906480325)) (node (lf 16577880279) (lf 107764488110136) (lf 16577880279) (lf 16577880279))) (node (node (lf 30238650343447) (lf 6420151563962208682000) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 7527091324072197799966) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 1107976778201088038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3473693) (lf 1153022670817132582) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 10551816850382935736334) (lf 8265060158517142978576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 7527172396562072010796) (lf 1564735) (lf 1564735)) (node (lf 843811) (lf 1153022668803866632) (lf 843811) (lf 843811))) (node (node (lf 900803497552822404) (lf 711654507528044572) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 7379562404179991855128) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 8265060179407863906358) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638249672) (lf 82473304375316) (lf 15638249672) (lf 15638249672))) (node (node (lf 783705509597364358) (lf 819750800632234030) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 532497) (lf 7379562406379015110684) (lf 532497) (lf 532497)) (node (lf 15101173961) (lf 698140415546802196) (lf 15101173961) (lf 15101173961)) (node (lf 25502253116) (lf 118760544075846) (lf 25502253116) (lf 25502253116))) (node (node (lf 100615582834823) (lf 7526974222785304559632) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 864785690750451752) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 1062958374113345606) (lf 6510288921) (lf 6510288921)) (node (lf 3309863) (lf 8707908139066776682552) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 711652306692849688) (lf 1368227) (lf 1368227)) (node (lf 1564831) (lf 7084369475098456277038) (lf 1564831) (lf 1564831)) (node (lf 8929278100447367282850) (lf 1099005861554880520) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 918841536836894748) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234829) (lf 6641539521041959993372) (lf 7315234829) (lf 7315234829)) (node (lf 15638012101) (lf 1008918473160114252) (lf 15638012101) (lf 15638012101)) (node (lf 130307900154029) (lf 108861718052886) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 100060793061411) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 810734797835272222) (lf 101716973740197) (lf 101716973740197)) (node (lf 5570600981) (lf 1071941933532561430) (lf 5570600981) (lf 5570600981)) (node (lf 3162371) (lf 17181769832) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 783705503087001616) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 900818886352863272) (lf 3825639449) (lf 3825639449)) (node (lf 778323) (lf 134156391768174) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 1153049061109858372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 711647910458277904) (lf 9597689991) (lf 9597689991)) (node (lf 30239724216359) (lf 900803493189976088) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 8265060175009817395246) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 7969732107153134878732) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479126669) (lf 918821190502998046) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 963856087935942684) (lf 7449468967) (lf 7449468967)) (node (lf 15772246155) (lf 134150821576712) (lf 15772246155) (lf 15772246155)) (node (lf 202317522370664) (lf 1153051257046138902) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 3556941829) (lf 112155421147203) (lf 3556941829) (lf 3556941829)) (node (lf 9002839869819446395028) (lf 8264916051025648255006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 882795697320525860) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3457291) (lf 1153012775078117412) (lf 3457291) (lf 3457291))) (node (node (lf 119307280507017) (lf 7895981161854204739600) (lf 119307280507017) (lf 119307280507017)) (node (lf 499763) (lf 1008916274136809512) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 7231799291609604079624) (lf 15101305037) (lf 15101305037)) (node (lf 3375433) (lf 1099005866923589720) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1286173) (lf 819734302253563920) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 8264952087519248678956) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818520) (lf 1098968478158979080) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 79791760605869320014209030) (lf 878287699444989976) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999399) (lf 8264925054926368129048) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575462789314) (lf 963869282075787316) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 16375726094) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 878297596391964716) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362461201) (lf 7084360458003596869660) (lf 4362461201) (lf 4362461201)) (node (lf 15906480269) (lf 738675560569667598) (lf 15906480269) (lf 15906480269)) (node (lf 16577650871) (lf 129754720993336) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836371475) (lf 7379382255796850196496) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107859607) (lf 7527136360068471586846) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1044936279022436408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408159) (lf 8707908129171172032550) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 5829873772398985314328) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 7896125292435443646508) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 8707745983091911983112) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 774704902311346204) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 8265006119719660945432) (lf 11611234443) (lf 11611234443)) (node (lf 12101532535098123534404) (lf 7896107289032050409536) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726059) (lf 127553281785876) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 819754099167117364) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 8265006121918684200988) (lf 12282405043) (lf 12282405043)) (node (lf 15034056904) (lf 882790749048438804) (lf 15034056904) (lf 15034056904)) (node (lf 17249001711) (lf 135253218738246) (lf 17249001711) (lf 17249001711))) (node (node (lf 118208171532435) (lf 711647908646338576) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 963864884028997672) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 1107994370387132486) (lf 6510288969) (lf 6510288969)) (node (lf 3211569) (lf 1108019661100728376) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 6715326495137909162008) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728441) (lf 7896026214343152943150) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 963877533110681628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 7526983236581629083676) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 698136016694919176) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 130851950936086) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 918839882200670272) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 918821190502776862) (lf 134702322573461) (lf 134702322573461)) (node (lf 186922882973716) (lf 12349300792) (lf 186922882973716) (lf 186922882973716)) (node (lf 3416479) (lf 17181802604) (lf 3416479) (lf 3416479))) (node (node (lf 31337759301641) (lf 900799095143464976) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825541145) (lf 1008905279020367912) (lf 3825541145) (lf 3825541145)) (node (lf 1558297153620230170) (lf 17181868187) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3522881) (lf 8707836089169320017990) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 878296495001272336) (lf 10134610055) (lf 10134610055)) (node (lf 100617059360903) (lf 6420241640352802766872) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167980613) (lf 7084369478396991160372) (lf 5167980613) (lf 5167980613)) (node (lf 7047274567) (lf 8560172032700990390284) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835717) (lf 1008893184392585246) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971431) (lf 6715389547731715719196) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 698140415009931276) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 127554355527716) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657349) (lf 1008918473160097859) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796967) (lf 7527055295275178770462) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 1062939682415673380) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 8560262117887677497380) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007061) (lf 7084333429808762830864) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564861) (lf 123151745400872) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 91268592222216) (lf 1826911) (lf 1826911)) (node (lf 3391821) (lf 1108019663248212056) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 103914386137229) (lf 7527136352371890192400) (lf 103914386137229) (lf 103914386137229)) (node (lf 499757) (lf 819749695416352812) (lf 499757) (lf 499757)) (node (lf 17248821471) (lf 8560036922513145774088) (lf 17248821471) (lf 17248821471))) (node (node (lf 110511187370119) (lf 918817891968114712) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046766629) (lf 7527082313574408159256) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575395639430) (lf 7527136373262611120182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 860233) (lf 8560027918612425900046) (lf 860233) (lf 860233))) (node (node (lf 96216999387275) (lf 918828892922937388) (lf 96216999387275) (lf 96216999387275)) (node (lf 3020234769) (lf 7896017197248293535772) (lf 3020234769) (lf 3020234769)) (node (lf 43435743043599) (lf 891797947900542990) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986683961) (lf 108864805060676) (lf 7986683961) (lf 7986683961))) (node (node (lf 84023517438318590189256710) (lf 5829873768000938803216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322663) (lf 918821190637289502) (lf 135802505322663) (lf 135802505322663)) (node (lf 729175) (lf 1044942876092203076) (lf 729175) (lf 729175)) (node (lf 3178789) (lf 1153052357631524902) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459926) (lf 6641530511643681980440) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 8265105209906579554348) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 8560181037701221892104) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 878301993364799516) (lf 9597722763) (lf 9597722763)) (node (lf 15771984011) (lf 7896125281440327368728) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 8265060184905422045248) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071986469458493610) (lf 17181081620) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1140957193) (lf 98961281417251) (lf 1140957193) (lf 1140957193)) (node (lf 16308953267) (lf 918820091125661724) (lf 16308953267) (lf 16308953267)) (node (lf 15034024080) (lf 1071941933398343700) (lf 15034024080) (lf 15034024080)) (node (lf 16577847487) (lf 130856380121176) (lf 16577847487) (lf 16577847487))) (node (node (lf 118209782210711) (lf 6715326490739862650896) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772715033) (lf 864786790262095912) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622509721) (lf 134154915373144) (lf 123709622509721) (lf 123709622509721)) (node (lf 3522869) (lf 8707755023276515573828) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 711652309242986520) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 864786791201767470) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 108861046964236) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 774708756708950046) (lf 112709673787531) (lf 112709673787531)) (node (lf 846771849111306380) (lf 774704900767809564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906121) (lf 747682759421771784) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449731119) (lf 8560027923010472411158) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944596496403) (lf 1008911876090257472) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025317) (lf 6420241643651337650206) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 15570526312) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 16510779510) (lf 3547567) (lf 3547567))) (node (node (lf 48929945329673) (lf 1008885487810969616) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 963870381587218472) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 6051171642093026263048) (lf 1810587) (lf 1810587)) (node (lf 3227973) (lf 1153040265150922822) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 864770297789153296) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652258) (lf 7379472332187444281368) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026932878649893058) (lf 8264961099116549947444) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798663) (lf 8781713105571002810380) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046280383705464964) (lf 107214061027368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664260774) (lf 774704903049543708) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1495254455082893324) (lf 882790748511567884) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16443654372) (lf 101166210285606) (lf 16443654372) (lf 16443654372))) (node (node (lf 6641530511650192507012) (lf 117660831105102) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 7084360459103108497438) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 828753601303609382) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522835) (lf 8707908128071660404772) (lf 3522835) (lf 3522835))) (node (node (lf 972878684850667668) (lf 7895990169053459496976) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564851) (lf 7084333445201925619756) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 118756383326216) (lf 6376054863) (lf 6376054863)) (node (lf 3539277) (lf 1108019664321953896) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 90117) (lf 90117)) (node (lf 237595) (lf 7527082309176361648144) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 8264925065921484406828) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 135249057988616) (lf 15101321375) (lf 15101321375))) (node (node (lf 40133852274697) (lf 963849490866135056) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174565) (lf 6641611576436974796824) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 101164599672846) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 109962102112296) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154485289) (lf 7084333436405832597532) (lf 3154485289) (lf 3154485289)) (node (lf 112713566560397) (lf 1071941932861472780) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 16375922726) (lf 2023543) (lf 2023543))) (node (node (lf 810733705035423876) (lf 5829855753602429288464) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93696104703966975552176150) (lf 8264952079822667284510) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068487) (lf 1062940781927301158) (lf 135804653068487) (lf 135804653068487)) (node (lf 3375389) (lf 140753864261668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 990895282651873420) (lf 7896107262643771342864) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 864785691690139692) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 7305739390291907379208) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 684626317392527492) (lf 963853888912908312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046897705) (lf 7527091320773662916632) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745223) (lf 8265042165009354391606) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638249700) (lf 8560262105793049591822) (lf 15638249700) (lf 15638249700))) (node (node (lf 96217938911367) (lf 1008900880973979692) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362412049) (lf 819740899323330588) (lf 4362412049) (lf 4362412049)) (node (lf 12322920480632667160590) (lf 134150821625870) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1693418338057388088) (lf 16376168516) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 87421443301511) (lf 6715317483540607893520) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 783720896249823272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 140750642962500) (lf 5973401625) (lf 5973401625)) (node (lf 3211559) (lf 7969885253729721565240) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 352291) (lf 702645109988229144) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 810743595673223214) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1153040260990173192) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 900805692213452828) (lf 13624500363) (lf 13624500363)) (node (lf 4094009381) (lf 711654505716105244) (lf 4094009381) (lf 4094009381)) (node (lf 119310502125705) (lf 1008916274136858696) (lf 119310502125705) (lf 119310502125705)) (node (lf 892973) (lf 8707908119275567382548) (lf 892973) (lf 892973))) (node (node (lf 79724123619464) (lf 1008905279020490804) (lf 79724123619464) (lf 79724123619464)) (node (lf 11363464596172608782372) (lf 8265105201110486532124) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16309215443) (lf 882790749182656534) (lf 16309215443) (lf 16309215443)) (node (lf 135255903944894) (lf 130857453863016) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 7896026202252887867526) (lf 7895918111459421437968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543157) (lf 1008901980485435432) (lf 4362543157) (lf 4362543157)) (node (lf 119311374549144) (lf 1108013062084804712) (lf 119311374549144) (lf 119311374549144)) (node (lf 3359035) (lf 1153040265016705092) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617434119) (lf 684626310546522128) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682161262724) (lf 810731499300388888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 614467) (lf 8265042160611307880494) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 135249326424076) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 864777994370547742) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763625100) (lf 900805692213231644) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302214667) (lf 1044920334828765192) (lf 5302214667) (lf 5302214667)) (node (lf 909421) (lf 1098997066401251350) (lf 909421) (lf 909421))) (node (node (lf 3556974613) (lf 963880284506996808) (lf 3556974613) (lf 3556974613)) (node (lf 6936804533563976614036) (lf 7527046288075924013086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 16510050422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 8560036937906308562980) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 7379472327789397770256) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532897432) (lf 963875879145439272) (lf 105565532897432) (lf 105565532897432)) (node (lf 1728667) (lf 81372987424776) (lf 1728667) (lf 1728667)) (node (lf 3227975) (lf 1153052359779008582) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 1302683) (lf 7084369458605781860368) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 7527082324569524437036) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 7969732104954111623176) (lf 1843297) (lf 1843297))) (node (node (lf 79791760533807327459983364) (lf 1008913528579162128) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782921) (lf 7527055291976643887128) (lf 2751782921) (lf 2751782921)) (node (lf 127008023060679) (lf 918833285265195060) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 127552879132686) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794827) (lf 117660831105064) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362461225) (lf 7895990175650529263644) (lf 4362461225) (lf 4362461225)) (node (lf 13758931085) (lf 698139315632504846) (lf 13758931085) (lf 13758931085)) (node (lf 16577880247) (lf 108863999754296) (lf 16577880247) (lf 16577880247))) (node (node (lf 47830836387863) (lf 6641512492847125954576) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669491) (lf 819741998834958366) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 140748629696550) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490077) (lf 8560262118987189125158) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 963849490866487312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 7896107278036934131756) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 7305793433487435923464) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803498022609030) (lf 878288799225069596) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3154485291) (lf 7527136356769936703512) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 8265105215404137693238) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638233288) (lf 101165002326036) (lf 15638233288) (lf 15638233288))) (node (node (lf 783713206245908618) (lf 864786796906020910) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11215908652483279650832) (lf 7527136358968959959068) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 13758963857) (lf 10403086356) (lf 13758963857) (lf 13758963857)) (node (lf 3113020) (lf 127556637229126) (lf 3113020) (lf 3113020))) (node (node (lf 118207768879239) (lf 702640711941718032) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 900814488306286632) (lf 35737953558581) (lf 35737953558581)) (node (lf 729161) (lf 1071965573368102982) (lf 729161) (lf 729161)) (node (lf 3326247) (lf 1099005864776106040) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 6346391613663047041048) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 7379517380278345973806) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 9076842994153359736840) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 85767142006812) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 6715326497336932417564) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495625) (lf 8265105227498765598796) (lf 13490495625) (lf 13490495625)) (node (lf 130307497500845) (lf 118757322850326) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 900825483422752832) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 819741997224230942) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973254165) (lf 134150821691414) (lf 5973254165) (lf 5973254165)) (node (lf 3195139) (lf 130857722298476) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 810727101253877776) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953443865) (lf 918833285130780712) (lf 35737953443865) (lf 35737953443865)) (node (lf 778315) (lf 1108016360619688046) (lf 778315) (lf 778315)) (node (lf 3375425) (lf 8781713136357328388164) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 878288798419763216) (lf 10134560903) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 83568118530072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 963865983540903982) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 8707691942095406694412) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552868493) (lf 86866653634590) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468943) (lf 1008892084880736284) (lf 7449468943) (lf 7449468943)) (node (lf 1053954476615417994) (lf 1107970729612066824) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577896691) (lf 91270471270436) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657363) (lf 112163272900684) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 6641611579735509680158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 891802896575283236) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178765) (lf 8560118002699601379364) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007063) (lf 8264916043329066860560) (lf 119309428007063) (lf 119309428007063)) (node (lf 499739) (lf 963882476215304232) (lf 499739) (lf 499739)) (node (lf 15101304989) (lf 7969669054559328321544) (lf 15101304989) (lf 15101304989)) (node (lf 3424585) (lf 1153049062452035672) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 10478020865789331144716) (lf 7896026197850478526480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 7084369473998944649260) (lf 4094074909) (lf 4094074909)) (node (lf 23623114846) (lf 1153011673687425032) (lf 23623114846) (lf 23623114846))) (node (node (lf 79791760605869320014209028) (lf 774708756306296856) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 6715425574329711493144) (lf 57727112241161) (lf 57727112241161)) (node (lf 963880284776317062) (lf 1008905279020580916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 135249460641806) (lf 1908841) (lf 1908841))) (node (node (lf 81604190059559036492267526) (lf 819749701120606252) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 532527) (lf 7379508363183486566428) (lf 532527) (lf 532527)) (node (lf 121509793800333) (lf 747682759824424974) (lf 121509793800333) (lf 121509793800333)) (node (lf 1112522164304265398) (lf 16376070200) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832446984211) (lf 684626313432203280) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669479) (lf 864777995108745246) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 134152767889464) (lf 1777753) (lf 1777753)) (node (lf 3440927) (lf 1099005863568146470) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 105014031999119) (lf 702645107438092312) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 8265060173910305767468) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 9076680864566774104072) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 878296495806578716) (lf 2885787659) (lf 2885787659)) (node (lf 15772000427) (lf 900803493592891416) (lf 15772000427) (lf 15772000427)) (node (lf 13490512069) (lf 8265042170506912530496) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 129752305074196) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 864790095440904244) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 7527172387765978988572) (lf 12148170899) (lf 12148170899)) (node (lf 123158994157712) (lf 891797948303196180) (lf 123158994157712) (lf 123158994157712)) (node (lf 17249001663) (lf 17181491270) (lf 17249001663) (lf 17249001663))) (node (node (lf 118209782145171) (lf 6346391609265000529936) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558569) (lf 1008900880973791272) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 140750777180230) (lf 6510288921) (lf 6510288921)) (node (lf 3391797) (lf 140753864425528) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 7084261376612771282968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304824) (lf 8264961095818015064110) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 7969633027961332547596) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017453136398098436) (lf 1008892084880957468) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739125901) (lf 711654508266242076) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638143177) (lf 698139315229851656) (lf 15638143177) (lf 15638143177)) (node (lf 130307833036972) (lf 16375791638) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 14161436819) (lf 105558351282211) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447589) (lf 86866653413406) (lf 103916265447589) (lf 103916265447589)) (node (lf 186922882859028) (lf 13154607172) (lf 186922882859028) (lf 186922882859028)) (node (lf 3449251) (lf 16376512622) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 918813493921382416) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719541) (lf 864791188308672552) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 76974940848136) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 8781623065464292442182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 878297594512916496) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 6641602569237720039448) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 7379517383576880857140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 8560181039900245147660) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552966797) (lf 94568939094056) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971407) (lf 7084324429206577840156) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 10403020812) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 129753378816036) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339658901) (lf 1008918479804039244) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 783713201815928862) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 1071946881670430756) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 8707836070477622345764) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007049) (lf 7379481334988652527632) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548467) (lf 1008923970718318632) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 101164197019656) (lf 6510338135) (lf 6510338135)) (node (lf 3440973) (lf 140753864687704) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 121506572181645) (lf 864770298527350800) (lf 121506572181645) (lf 121506572181645)) (node (lf 499741) (lf 7896026213243641315372) (lf 499741) (lf 499741)) (node (lf 15101305049) (lf 8707610875103090622472) (lf 15101305049) (lf 15101305049))) (node (node (lf 84122371432581) (lf 918841536568459288) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833158153) (lf 810731501045317656) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 864791189248278582) (lf 1646665) (lf 1646665)) (node (lf 860201) (lf 8560036925811680657422) (lf 860201) (lf 860201))) (node (node (lf 87420906365063) (lf 918841537910636588) (lf 87420906365063) (lf 87420906365063)) (node (lf 368681) (lf 8264952078723155656732) (lf 368681) (lf 368681)) (node (lf 52232104501263) (lf 972862741193359374) (lf 52232104501263) (lf 52232104501263)) (node (lf 7047159865) (lf 118760409858116) (lf 7047159865) (lf 7047159865))) (node (node (lf 84023517546404981246148614) (lf 702640709391581200) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 7896125284738862252062) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 1062957274601717828) (lf 5973401625) (lf 5973401625)) (node (lf 3195173) (lf 140753864278054) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 999903581552459918) (lf 6715317487938654404632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 6715425586424339398702) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 8707754990291166740488) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 864776894657355804) (lf 11476770955) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 8265060162915189489688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270279) (lf 963875879145553984) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 7305739396888977145876) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 98961281540148) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 7896125283639350624284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123158994157712) (lf 134150821675028) (lf 123158994157712) (lf 123158994157712)) (node (lf 140753999085790) (lf 16376332376) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 118209782145159) (lf 7084261372214724771856) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655849) (lf 900815587817930792) (lf 3825655849) (lf 3825655849)) (node (lf 119311441666201) (lf 1108004265991782488) (lf 119311441666201) (lf 119311441666201)) (node (lf 3359031) (lf 1153030369411907652) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 7895918115857467949080) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922744) (lf 7896071250339426730030) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 118756651761676) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 774706001822973982) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674276) (lf 783712100156768284) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262138234951729288) (lf 828747552714588168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943791) (lf 8560036930209727168534) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 1008913531800387648) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025301) (lf 6641602572536254922782) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 15838961772) (lf 65426915254295) (lf 65426915254295)) (node (lf 3383707) (lf 2097396) (lf 3383707) (lf 3383707))) (node (node (lf 48932092846101) (lf 6420241635954756255760) (lf 48932092846101) (lf 48932092846101)) (node (lf 864792845495992472) (lf 1008906378532012072) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 6124958618387998687240) (lf 1827027) (lf 1827027)) (node (lf 3293509) (lf 8707908146763358076998) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 918813493921603600) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583015338118) (lf 7527046284777389129752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 918844288368394372) (lf 7379562419573154644020) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798631) (lf 1099008060846604300) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980976582794) (lf 98966985670696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071952929991475342) (lf 7895981168451274506268) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12249124496039062568972) (lf 891797947766325260) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 134706416615604) (lf 118758396592166) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 702645114753925252) (lf 123151745400899) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638307581975) (lf 7379508364282998194206) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 882796796832153638) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162391) (lf 1099005863433928740) (lf 3162391) (lf 3162391))) (node (node (lf 7969822186296669536392) (lf 8264925050528321617936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564843) (lf 7379481350381815316524) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 127552476479496) (lf 6376054815) (lf 6376054815)) (node (lf 3359055) (lf 140753864818792) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 90119) (lf 90119)) (node (lf 253979) (lf 810727102998806544) (lf 253979) (lf 253979)) (node (lf 855787295240175770) (lf 6715425585324827770924) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827031) (lf 17180983304) (lf 1827031) (lf 1827031))) (node (node (lf 40134926016521) (lf 963849490866397200) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 6715398552731947221016) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834058006599) (lf 900818886755680308) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 107761669537806) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 109964249595944) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362461229) (lf 7379481341585722294300) (lf 4362461229) (lf 4362461229)) (node (lf 130305886871693) (lf 134150821609484) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986896951) (lf 135251071254566) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 684626310882066448) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7084369466302363254814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 1071947981182058534) (lf 135804116066455) (lf 135804116066455)) (node (lf 3391773) (lf 8560118003799113007142) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 8265042144118633463824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 7896071249239915102252) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 8560117987306438590472) (lf 843877) (lf 843877))) (node (node (lf 7379382255801213173892) (lf 963877532842246168) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7046766601) (lf 7896026202248525037592) (lf 7046766601) (lf 7046766601)) (node (lf 48933166964745) (lf 918834384776822838) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542600) (lf 1153040261392826382) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6420178585566483398790) (lf 1008913530458210348) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 532521) (lf 7896026204447548293148) (lf 532521) (lf 532521)) (node (lf 12322920488879339945998) (lf 1107970730014720014) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 206715166064696) (lf 135253084520516) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 100615985504407) (lf 7084252365015470014480) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 810742494416699432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 972886381565771846) (lf 6510288969) (lf 6510288969)) (node (lf 3227943) (lf 8560181064089500958776) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 7895909108658213191704) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 7896017207143898185774) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 8707908112678497615880) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 900827138327379996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 6346391615862070296604) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147913) (lf 8265105225299742343240) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 140753864130580) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 1008913530995081268) (lf 1543675923) (lf 1543675923)) (node (lf 11363464596172608782356) (lf 774706000279437342) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14430134419) (lf 891797948437413910) (lf 14430134419) (lf 14430134419)) (node (lf 17248821441) (lf 16376463464) (lf 17248821441) (lf 17248821441))) (node (node (lf 7896026205551489900678) (lf 8264852992934283558928) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638497305) (lf 819754091852234792) (lf 31339638497305) (lf 31339638497305)) (node (lf 1008925627905540248) (lf 140753058881640) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3391803) (lf 8707908145663846449220) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764917767) (lf 684626312694005776) (lf 4764917767) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 819738698689347608) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 918829986730311726) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 17181016076) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 900806791725080606) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 918820090991149084) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1062934733338279944) (lf 15772262603) (lf 15772262603)) (node (lf 909417) (lf 1153040261929697302) (lf 909417) (lf 909417))) (node (node (lf 1946329093) (lf 1008916274136809539) (lf 1946329093) (lf 1946329093)) (node (lf 9002857885867424759972) (lf 774706002561171486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 2097307) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3293449) (lf 8707610890496253411364) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462613) (lf 7527046280379342618640) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532881048) (lf 1008911876090232872) (lf 105565532881048) (lf 105565532881048)) (node (lf 1663131) (lf 8559955857719852957704) (lf 1663131) (lf 1663131)) (node (lf 3293511) (lf 140753864540230) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 1269907) (lf 7379517363785671557136) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 810742496161595436) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818520) (lf 8560027915313891016712) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 79791760605864921497911300) (lf 734172511369134104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766631) (lf 783709903281045528) (lf 7046766631) (lf 7046766631)) (node (lf 118210990497927) (lf 7896125296833490157620) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 129751902421006) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863536651) (lf 123158389325864) (lf 43433863536651) (lf 43433863536651)) (node (lf 3154452497) (lf 8264925057125391384604) (lf 3154452497) (lf 3154452497)) (node (lf 15906611405) (lf 698140415144149006) (lf 15906611405) (lf 15906611405)) (node (lf 16577781975) (lf 118759604551736) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447000599) (lf 6715299469142098378768) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 8264961087021922041886) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 882806692436803640) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522845) (lf 1098997067474993190) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 1008885487811280912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 8265042159511796252716) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 7969876220142187741192) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609028) (lf 89620666974236) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90068884478223274941366282) (lf 864774696573861912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 7527172407557188288576) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 108861583835156) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206245908614) (lf 864786790463569966) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466419) (lf 864776895597117468) (lf 1466419) (lf 1466419)) (node (lf 15101173905) (lf 738675560972320788) (lf 15101173905) (lf 15101173905)) (node (lf 25502253116) (lf 129755660517446) (lf 25502253116) (lf 25502253116))) (node (node (lf 118209782161559) (lf 7895909104260166680592) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 918828887084204072) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973286937) (lf 134153706717211) (lf 5973286937) (lf 5973286937)) (node (lf 3309867) (lf 1153049060304551992) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 6420178589958019465240) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 7527091332868290822190) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 1153049057083326472) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 107212853329948) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238057828838834188) (lf 7084261378811794538524) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906181) (lf 1008923970718318670) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307833233612) (lf 127553416003606) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14161191059) (lf 900827140743299136) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025331) (lf 864777994169024542) (lf 134702591025331) (lf 134702591025331)) (node (lf 186922882973764) (lf 11007123492) (lf 186922882973764) (lf 186922882973764)) (node (lf 3219847) (lf 16376496236) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301653) (lf 819734300642836496) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543145) (lf 98961281417256) (lf 4362543145) (lf 4362543145)) (node (lf 778267) (lf 140753461534830) (lf 778267) (lf 778267)) (node (lf 3408193) (lf 1153052359644790852) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 89619861667856) (lf 11208302727) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 963853888912687128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 1008901980485697582) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1098979473543856140) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 107212987547678) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049777679) (lf 6420241642551826022428) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 698136016963354636) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 101166076067876) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190675) (lf 963882476215304259) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 6715398556030482104350) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 972867689868099620) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 8707691955289546227748) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 6641611572038928285712) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 1008918473160097832) (lf 516147) (lf 516147)) (node (lf 14832738461) (lf 8559964864919107715080) (lf 14832738461) (lf 14832738461)) (node (lf 3457353) (lf 1099008065946878040) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 1279055281468424212) (lf 8264961079325340647440) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 499765) (lf 7379517379178834346028) (lf 499765) (lf 499765)) (node (lf 23623114840) (lf 6789149491433807593480) (lf 23623114840) (lf 23623114840))) (node (node (lf 84122371432583) (lf 810737553325326360) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825541157) (lf 7084360455804573614104) (lf 3825541157) (lf 3825541157)) (node (lf 1035937878814244998) (lf 8265105214304626065460) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 860263) (lf 17181032462) (lf 860263) (lf 860263))) (node (node (lf 81605370723237347941498886) (lf 864785697394393132) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 385041) (lf 7527082315773431414812) (lf 385041) (lf 385041)) (node (lf 130305886822541) (lf 828747553117241358) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986815065) (lf 135252279214136) (lf 7986815065) (lf 7986815065))) (node (node (lf 47830836371463) (lf 7895891089861657165840) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669463) (lf 7896071241543333707806) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 891820488761327684) (lf 6510288983) (lf 6510288983)) (node (lf 3473695) (lf 9076843010646034153510) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 855771350710796430) (lf 6346382606463792283672) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 963864884029276204) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 1153029265873731592) (lf 1876131) (lf 1876131))) (node (node (lf 5033287691) (lf 878297595318222876) (lf 5033287691) (lf 5033287691)) (node (lf 11745452171) (lf 8265042148516679974936) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 918839882334961728) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943787) (lf 16375775252) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973581) (lf 864790088998453300) (lf 1140973581) (lf 1140973581)) (node (lf 16308936883) (lf 7896107269240841109532) (lf 16308936883) (lf 16308936883)) (node (lf 13691846800) (lf 972862741596012564) (lf 13691846800) (lf 13691846800)) (node (lf 17248936159) (lf 127557845188696) (lf 17248936159) (lf 17248936159))) (node (node (lf 100615985488007) (lf 6420178585559972954128) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 810743593928343592) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 1044953871208480856) (lf 5973286937) (lf 5973286937)) (node (lf 3424565) (lf 7969885260326791331908) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 7379409281792660979736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 7379562416274619760686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720907) (lf 1008913529384468508) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884133) (lf 7895918118056491204636) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270217) (lf 10402988040) (lf 14564270217) (lf 14564270217)) (node (lf 130307430383788) (lf 135249997512726) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7748434236364146507923) (lf 105558351306816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 963857187447570462) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 13288824902) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 135255903092846) (lf 3482023) (lf 3482023))) (node (node (lf 48932092846103) (lf 79170072018960) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974297) (lf 900819985864507432) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 7969624018563054534664) (lf 1810643) (lf 1810643)) (node (lf 3178821) (lf 1098997069622476870) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 819744752043212816) (lf 13355835527) (lf 13355835527)) (node (lf 127005338427527) (lf 6715389545532692463640) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713432342661) (lf 7527091336166825705524) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 8707836057283482812428) (lf 7449927751) (lf 7449927751))) (node (node (lf 6346382602072256233604) (lf 107213926793256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 7379472334386467536924) (lf 131403384938639) (lf 131403384938639)) (node (lf 1495254455082893380) (lf 738675560435449868) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16309182643) (lf 135250937036836) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190661) (lf 117653516173347) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 7895990176750040891422) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881943) (lf 134151425712164) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 1098997067340775460) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 7527055287578597376016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 6641611587432091074604) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 107761266884616) (lf 6510338127) (lf 6510338127)) (node (lf 3457357) (lf 1099008067020619880) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 846763051944411276) (lf 7896071233846752313360) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 8264961094718503436332) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 1098969577670623240) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110510650499205) (lf 83568118489112) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999397) (lf 7896017195049270280216) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 7896071254737473241142) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047028777) (lf 1153012773601722382) (lf 7047028777) (lf 7047028777))) (node (node (lf 96216999387271) (lf 94568939372588) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362444817) (lf 7084369465202851627036) (lf 4362444817) (lf 4362444817)) (node (lf 61028197523471) (lf 1044920335231418382) (lf 61028197523471) (lf 61028197523471)) (node (lf 206716105719896) (lf 127556503011396) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 87421443301523) (lf 6346382602065745772560) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 8265060166213724373022) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 1071964473856475204) (lf 6510288983) (lf 6510288983)) (node (lf 3227941) (lf 7305793459875714990136) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 7084252369413516525592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 7084360467899201519662) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 1153030365385375752) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 864780749122306076) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 963853888912998424) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 1008911876090347584) (lf 15638012103) (lf 15638012103)) (node (lf 893035) (lf 1098979474080727060) (lf 893035) (lf 893035))) (node (node (lf 9731956877) (lf 963869287243235380) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 10403102742) (lf 1728595) (lf 1728595)) (node (lf 140753999085758) (lf 135254426697816) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 6715326495144419672198) (lf 7379409277394614468624) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655833) (lf 918829986595848232) (lf 3825655833) (lf 3825655833)) (node (lf 123709622395033) (lf 1062977065811017832) (lf 123709622395033) (lf 123709622395033)) (node (lf 3424567) (lf 8560262135479863541828) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543626759) (lf 3506557) (lf 1543626759) (lf 1543626759)) (node (lf 810742502000967812) (lf 8264852997332330070040) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140750441906360) (lf 8265006131814288850990) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241445) (lf 127552744914956) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 878296495940796446) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062944631225090188) (lf 810733698323644444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 882790748243132424) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1153012774138593302) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496389) (lf 918844280247222339) (lf 15944596496389) (lf 15944596496389)) (node (lf 103915996881045) (lf 6715389548831227346974) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 15973179502) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 17181884534) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846089) (lf 6641602564839673528336) (lf 48932092846089) (lf 48932092846089)) (node (lf 105565532897460) (lf 900825483422728232) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 7231763262812585050120) (lf 1827019) (lf 1827019)) (node (lf 3342661) (lf 8781695123058330501190) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 79170071978000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 774702704026288152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 7527136372163099492404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1153051256375050252) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980775231620) (lf 100059182333987) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260750) (lf 8264916049926136627228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980293) (lf 972862741059141644) (lf 13758980293) (lf 13758980293)) (node (lf 16443654324) (lf 127554489745446) (lf 16443654324) (lf 16443654324))) (node (node (lf 810733705035423890) (lf 123158389325902) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424633159703) (lf 7527082316872943042590) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 891803996086911014) (lf 135804116164807) (lf 135804116164807)) (node (lf 3277079) (lf 9076843009546522525732) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850667656) (lf 6715425569931664982032) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564827) (lf 7527055302971760164908) (lf 1564827) (lf 1564827)) (node (lf 6375989279) (lf 129751499767816) (lf 6375989279) (lf 6375989279)) (node (lf 3408207) (lf 1153052362329145452) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 221203) (lf 7896017190651223769104) (lf 221203) (lf 221203)) (node (lf 1548349) (lf 7084360466799689891884) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 6125057697579801018376) (lf 14967038111) (lf 14967038111))) (node (node (lf 40134926082057) (lf 963877532305375248) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 7084333434206809341976) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 7896107282434980642868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 108861181181966) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863553039) (lf 112161125400616) (lf 43433863553039) (lf 43433863553039)) (node (lf 3154485265) (lf 7527055294175667142684) (lf 3154485265) (lf 3154485265)) (node (lf 14832738501) (lf 1107970729880502284) (lf 14832738501) (lf 14832738501)) (node (lf 7986667575) (lf 17181229094) (lf 7986667575) (lf 7986667575))) (node (node (lf 17044108140563) (lf 6346364587667236257808) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107957927) (lf 7379517371482252951582) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 134151559929894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3440925) (lf 8707691956389057855526) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 1302559) (lf 7896125277042280857616) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 8265006130714777223212) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 8707691939896383438856) (lf 843843) (lf 843843))) (node (node (lf 900799099506311300) (lf 1008889885857701912) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728185999369) (lf 8264961083723387158552) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 7896125297933001785398) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 1153052356020912142) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 711647915559436422) (lf 810743593928343587) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 335889) (lf 8264961085922410414108) (lf 335889) (lf 335889)) (node (lf 12322920488879339913230) (lf 140747891392526) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 3113068) (lf 17181474884) (lf 3113068) (lf 3113068))) (node (node (lf 118208171548823) (lf 7379400270195359711248) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 819749693805658152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794713) (lf 1044943975603830854) (lf 794713) (lf 794713)) (node (lf 3260711) (lf 1098997068682952760) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 8264843990133075312664) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 8264952088618760306734) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 8781695088973470040072) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 918820090991370268) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 6420178592157042720796) (lf 7315234853) (lf 7315234853)) (node (lf 14564270277) (lf 963882476215320652) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 101165136543766) (lf 7315497005) (lf 7315497005))) (node (node (lf 82814444134824463330082835) (lf 864791188510081078) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11363464596172608667668) (lf 783713199668396062) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1089988771729391762) (lf 1044920335768289302) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248813248) (lf 135255500439656) (lf 17248813248) (lf 17248813248))) (node (node (lf 7896026205551422750854) (lf 774698303698042896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639465) (lf 864790088797028392) (lf 3825639465) (lf 3825639465)) (node (lf 123159866572952) (lf 1071986464089030764) (lf 123159866572952) (lf 123159866572952)) (node (lf 3473723) (lf 1099005865581412420) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4765048839) (lf 878287698908119056) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 864774695634141208) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 7896125293534955274286) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 6789140486433576091660) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293082253) (lf 900827138461597726) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154436111) (lf 85767141785628) (lf 3154436111) (lf 3154436111)) (node (lf 13758980235) (lf 1071941932593037320) (lf 13758980235) (lf 13758980235)) (node (lf 893033) (lf 8707908120375079010326) (lf 893033) (lf 893033))) (node (node (lf 3557007381) (lf 1008916280780783688) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759956) (lf 7895981169550786134046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 747687708499165220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 1098969579549671460) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462601) (lf 774698305979777040) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 963880277192015912) (lf 516157) (lf 516157)) (node (lf 999920077649821850) (lf 82472499068936) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3342663) (lf 8707908156658962727000) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 1269899) (lf 7527091316375616405520) (lf 1269899) (lf 1269899)) (node (lf 532541) (lf 7896017206044386557996) (lf 532541) (lf 532541)) (node (lf 193520556818520) (lf 8707601867903835865096) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 79791760605869319544422404) (lf 702645109250031640) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 7895990173451506008088) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023044231) (lf 8265060178308352278580) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 130851414065166) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794823) (lf 783720904101576748) (lf 43432789794823) (lf 43432789794823)) (node (lf 385065) (lf 6715425576528734748700) (lf 385065) (lf 385065)) (node (lf 14832738445) (lf 10403037198) (lf 14832738445) (lf 14832738445)) (node (lf 16577781943) (lf 127555697705016) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650327059) (lf 7084234350616960499728) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505339063) (lf 7379562407478526738462) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 891813891691561016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3359007) (lf 1153040263003439142) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 8265105194513416765456) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 918828887218683948) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 8560172030501967134728) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 107212853018652) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 7896071238244798824472) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 900825483825446976) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 118757188632596) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 107214061289518) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 7896071240443822080028) (lf 3691421747) (lf 3691421747)) (node (lf 15101141137) (lf 747682760227078164) (lf 15101141137) (lf 15101141137)) (node (lf 25502253116) (lf 16376184902) (lf 25502253116) (lf 25502253116))) (node (node (lf 100615985488019) (lf 8264843985735028801552) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 94563234840616) (lf 31339772813337) (lf 31339772813337)) (node (lf 729113) (lf 134153707413574) (lf 729113) (lf 729113)) (node (lf 3457325) (lf 1099008063799394360) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 6641539518842936737816) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 819750794927980590) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 1153051256106614792) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 963856087936163868) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 7379409283991684235292) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 698134917183275016) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307833233580) (lf 129752439291926) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12013723795) (lf 918839888039215168) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 900806791724859422) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257321074708) (lf 11141341222) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3293443) (lf 135255768875116) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 864770297587630096) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543129) (lf 963869282075574312) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 135256306049142) (lf 680011) (lf 680011)) (node (lf 3506497) (lf 8560262136579375169606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 107212047712272) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 1008889885857480728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 7305793435686459179020) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093893) (lf 963857187447791646) (lf 112710479093893) (lf 112710479093893)) (node (lf 96218744414351) (lf 6641602571436743295004) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 698139315498287116) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 118758262374436) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 1008918477656555596) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 7084333437505344225310) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 1044925283906158628) (lf 135804250415315) (lf 135804250415315)) (node (lf 3244301) (lf 8560181053094384680996) (lf 3244301) (lf 3244301))) (node (node (lf 119307280490633) (lf 6715398548333900709904) (lf 119307280490633) (lf 119307280490633)) (node (lf 11584834534455200006170) (lf 117653516173352) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123160135041180) (lf 90169080578056) (lf 123160135041180) (lf 123160135041180)) (node (lf 3375437) (lf 1153051261475323992) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 1279055281468424204) (lf 7379562399781945344016) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4094009373) (lf 7527091331768779194412) (lf 4094009373) (lf 4094009373)) (node (lf 15101321433) (lf 7969741112153366380552) (lf 15101321433) (lf 15101321433))) (node (node (lf 110510650499207) (lf 864774695835664408) (lf 110510650499207) (lf 110510650499207)) (node (lf 2751766537) (lf 7379508360984463310872) (lf 2751766537) (lf 2751766537)) (node (lf 8486466154191170060422) (lf 7379562420672666271798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 860261) (lf 6125057700878335901710) (lf 860261) (lf 860261))) (node (node (lf 87420906365067) (lf 900827139401121836) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362444841) (lf 810733700068573212) (lf 4362444841) (lf 4362444841)) (node (lf 8707854107422429315212) (lf 882790748645785614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986815033) (lf 17181376568) (lf 7986815033) (lf 7986815033))) (node (node (lf 47832447049751) (lf 8264825971336519286800) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 8265042151815214858270) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 972885282054144068) (lf 5973401673) (lf 5973401673)) (node (lf 3522847) (lf 1153049059096592422) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 999886538786652302) (lf 6420169582758764707864) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 1008900880974069804) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 7969885227341442498568) (lf 1925351) (lf 1925351))) (node (node (lf 80396297311661228071944203) (lf 810737553593761820) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15772016811) (lf 918817892102406168) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 7896125303430559924288) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 135249863294996) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973577) (lf 918841538447507508) (lf 1140973577) (lf 1140973577)) (node (lf 12282388627) (lf 8265042150715703230492) (lf 12282388627) (lf 12282388627)) (node (lf 15034056848) (lf 1044920335634071572) (lf 15034056848) (lf 15034056848)) (node (lf 17248936127) (lf 129756868477016) (lf 17248936127) (lf 17248936127))) (node (node (lf 118208171532423) (lf 6641539514444890226704) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 819750793317302312) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509769) (lf 1071975468972752984) (lf 123709622509769) (lf 123709622509769)) (node (lf 3506485) (lf 8560181070686570725444) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499013) (lf 7526983234382605828120) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 7527136368864564609070) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 101164465455116) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 89620801191966) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 8264852999531353325596) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 738675560167014408) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 17181098006) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 963875879145463872) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1008893184392364062) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 14496784472) (lf 65426915254343) (lf 65426915254343)) (node (lf 3514795) (lf 17181818990) (lf 3514795) (lf 3514795))) (node (node (lf 31337759285257) (lf 963849490866176016) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 918834384642424872) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 78074452492296) (lf 1810635) (lf 1810635)) (node (lf 3195205) (lf 9076770970644182138950) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 864780748316999696) (lf 11208417415) (lf 11208417415)) (node (lf 819750800901554310) (lf 7084324427007554584600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907571875973) (lf 819754093462863924) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 8707908114877520871436) (lf 7449927719) (lf 7449927719))) (node (node (lf 7526974222789667537028) (lf 95668450738216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 855780147877691534) (lf 7527046286976412385308) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1495237412451287052) (lf 747682759690207244) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1108019665060905138) (lf 17181212708) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99516339626117) (lf 117653516173379) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 8264925058224903012382) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 1107975678689460260) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 1153040262869221412) (lf 3244303) (lf 3244303))) (node (node (lf 972861642219094152) (lf 783705505234534416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548443) (lf 6715398563727063498796) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 108860778528776) (lf 6510338079) (lf 6510338079)) (node (lf 3490125) (lf 1153051262549065832) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 990878240020267148) (lf 8265006115321614434320) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 17248821469) (lf 1153012773199069192) (lf 17248821469) (lf 17248821469))) (node (node (lf 110511187370117) (lf 83568118751256) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 8264952076524132401176) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 8265006136212335362102) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 7969876223440722624526) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938927759) (lf 107213927071788) (lf 96217938927759) (lf 96217938927759)) (node (lf 532525) (lf 7379517370382741323804) (lf 532525) (lf 532525)) (node (lf 12322920488879339946054) (lf 1062934733740933134) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 206716105719864) (lf 129755526299716) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 100615582834835) (lf 6420169578360718196752) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 963857187447881758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 134153573195844) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309861) (lf 8560172056890246201400) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 7379400274593406222360) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7379508373079091216430) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 8560262102494514708488) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 864776894858919964) (lf 11476787339) (lf 11476787339)) (node (lf 3020251173) (lf 1008889885857792024) (lf 3020251173) (lf 3020251173)) (node (lf 13490512009) (lf 8265105220901695832128) (lf 13490512009) (lf 13490512009)) (node (lf 893029) (lf 1098997066267033620) (lf 893029) (lf 893029))) (node (node (lf 9731956873) (lf 963869282075697204) (lf 9731956873) (lf 9731956873)) (node (lf 31339638464533) (lf 963856087936253980) (lf 31339638464533) (lf 31339638464533)) (node (lf 712787) (lf 738675561106538518) (lf 712787) (lf 712787)) (node (lf 140753998954686) (lf 17181638744) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 7895918115861830975622) (lf 7526983229984559317008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542185) (lf 95662746484776) (lf 35737953542185) (lf 35737953542185)) (node (lf 123159866687688) (lf 1071984265065775208) (lf 123159866687688) (lf 123159866687688)) (node (lf 3506487) (lf 8707836088069808390212) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682631049378) (lf 774702701744554008) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 7527172397661583638574) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 878297595452440606) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877763674252) (lf 819740897712603164) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302231115) (lf 891797947497889800) (lf 5302231115) (lf 5302231115)) (node (lf 131407344877742) (lf 7969822184643240591382) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 109964249645128) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 7084324430306089467934) (lf 134702859460757) (lf 134702859460757)) (node (lf 52232641372183) (lf 1999003) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 6789149506826970382372) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028832560988180) (lf 6715389541134645952528) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864792845495992472) (lf 918839882200645672) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 7969633025762309292040) (lf 1826971) (lf 1826971)) (node (lf 3162439) (lf 1099005865715630150) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 79170072240144) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 7895981166252251250712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 864790089736650804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 81373390077966) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980976582788) (lf 105564055535656) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071961176664227982) (lf 6641611578635998052380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906480331) (lf 1044920335097200652) (lf 15906480331) (lf 15906480331)) (node (lf 134706416615604) (lf 129753513033766) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810731505810817156) (lf 1008923970718318659) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93694038668630720082395158) (lf 810734799580200990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 972868789379727398) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408153) (lf 1153049058962374692) (lf 3408153) (lf 3408153))) (node (node (lf 972878684850651272) (lf 7084360451406527102992) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 783720898397323308) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 130851011411976) (lf 15101321431) (lf 15101321431)) (node (lf 3457359) (lf 140753864851564) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p36082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119c332848084470824111516b817203da8b4c20f041203da8b3c0b9024d45961a58178a2c7092c1588024a293016c8a4437586ea09ba8b0c43908a5457e00b86489fe319f4243c461090d3ec67d8871b1fe1457623080670911456e1988404a2b307ac0df515787ee100c16c5155809a05ea8a9c2490d1619228a8c7a10eb9453e345806d04f54536046879b8f3621443af514b8e6a179a8a4c461090e451e04687df8fbe213c3ae5145802a006c0935143855e0bda8a0c54d227f2164403c849100d133e23384cf008611fa89ec6490de2179a89dc60b0e8d44e626686a0a26f19fc351513590c21f0a42ac5f50c191d4642a8751104e1842899c40d089944c642c88478e421d4e3a98846908b21543a88845225f1a6c392512d8e4a2114895c75110aa1c9a239c45f08e544a642787dea24f449c77e82811de1449e14c828d1dd5449611f8252a24701ac0525121930a0f3c4e7511f932a26340cb89828e531054394511d8cfe1a8288dcd631aae1c546ac51198ede1e7288bc6df222b0abc2025113867e193c01b8254a22305240bd40ff8c1211243a040fb81f6002c07f502d888240b2887c6050e221cfa886c20508660624116510b840a10d4088822ea2131064883c6c70e594416416882f0f9d440e1058238a1ff180487f51018b4a183287fc74521fb10f43a050fb8bf608140c5822b08bb159c0c1d0910f2505f60be800d0305116e12380410cce0d6413140ad88ba0fc422d40ab815a002405550f980d602aa3a6c04d08f51d2e003874d0e9543de35984eaa1eb02f428080f8a1e716042f3449980f212623c0c8490f01126623485850d1a1262878c4470e8543be32d8478a1db197435250eb8c9e094a874c24921d1432623490c8a1d30e4413e50e784921a1413d50e58cb21a8a871c33908094386198839ea1bf01340bf50dd8292070a86dc467048e013c01250d9855e0b6286bcd210bcd4356334804f08f91f6e41187daa1a721443cd50d18dd61c4a867c3ab14c5433625e90cb8d064302864c5790976125a863c14b08094316025836102fd031610780c4a1870304093449388d2124a860c469092942fe34490bd8d220be2859c469216542ee37786fe8eb31e5c3098759106142ae2fb85fd186d1e3e855878ea1731d543ca50b7a136214a85ac27f0d161a3c3a150b38d221252858c68f04f942be124827ea15b05240de500d8bd640323fdc7fb2157218441250a9855e0bf2853c14f080942962348498a147425430950a188d21a4424c508d8412423284fc2490d2209fa84ec42108b11dbe420876ea1170824845509b90c21fea84cc6eb0df11ee63ac87b88faf21443eb50978d2209f2406c86110191ffe3c288268eab1d543ff5095a032209a849c80d10c2214a40ac82f102942463a98810a11f205441787bea11b17b4845c421044542263ed88230f3d421e20f8214a01f17b480750858416083c0934a2186522882841c4150e55420635686cea0ff1ed44248858a0fb3d043718f42a0f70abc17c50798d021a82355cf0f1e6a1c647a346a98d5218b435550779e263cec38d8f44a0eb0b64202824f065a0d0a839d00b10b941c606386bb042920ee3aa883aa0df105c824506da032417a834c41f08a5417e209872aa0770f64809501f81de088a3bfc24b049a101210ac2af05bd04b6096852d0a52188430c85e90e8a407c3bf82152076417c834906b86522832834c3cd081a40e2833c1f7069607f2832c069014e002c093506380e2049a3adc75b0f760e0281cc42b2071418681a844ca0bf0ca4296852913a141763e6878590ae1e1281dc2152076269a82dc42305b14166091823aa09f054411c47b390ae1eca3abc46b08da179a10ac77f142e32bc3ab8214a05716643c5c53f0aa11d5e080810520362e3a10acc97209e2e3c815820b0472403c59482030836414c3ad880d0e5621743ab878b042a06140b08aa9034e32c438385990bf2415e29f8566a0ab03c412b82e0a0a7106c828c8530e55413e10285fd086608bc3c7875b10a60c8460f900f1652413620d872aa08f0d2481f477f8efe285c821c32717b940ae1908c1e8eff1dfc8159037208e41141e18329140140ae6ab840f2056410a825c329132140ae38c871b1ac635648158d5ea0931b0c39649a78652269a823c40f20854116198903ea0870ca44de9041885e40e62268a23a06a1caa3bfc20b047240b40c281b920760ca44d38991144640e420783cf0b463c341c4903f1402057c39581df10aa215c3bf503f855e108c202503d8406085281dd00f206d40e618f89e2a06f0c7c19489e2a06b40643e65033879e0f0c54b5031884a05cc110502f8446087c212817ea0530cbc1c0501fa03e40a41948c54a05b082c0d28238a0571c3c8125029862a407a813c67f204b196435050238cca11fa810c7990f43213c3d0501f942e288618989f2825b14b4294812d144211242238737137a04ac4f98111203d04b6194812ca03f1b64747412d8e8a11242238737195e2e3c62a81050db23a3c095c12b002604b23e8c7590fa140760a48024a037082c11d501990ae215280bc7cb202b21843c75013883a114a808c42305b5403e10480f3201b109c111500b8eae1e2a804c5f50c25401e31f8637041608e40d381a50e2508861048220a00b080c2068214a00708142fb842f0459) (ReplayFast.packedGroup 6 0x40ba41ec675235d20ce12490b4905f119c919482d80aa4842411c0592365208603391d6903f11848d0481d80ce47e240dc14b22c9206611f90ea84530814114422f840a08ba40bc5ed203d095611f8254842f080c10b42138406084a118c205046108b6102822c84570814115426b848209aa244c461091109b6120826c8fa7111482c41478fa6051a3e0c7d30f811e5e3e987968f1b1f4c3c64779905e1de23fbc82f10591f2641787f68ecf1f243b3474f90461d3a3f2c8230fc91dc64118770816f20f405b47f5907a1fd23f6c83d0fd91fae42487ea8f6b21243da476990ae1da23a4c8570e911fc642b87f08f5b21843d647bb90c21eea3b6c8510ed9001e42780068c5720cc31545d1904217423e3c81b0ba11f1640e85d08f5b205c2e84779903e17423b4c8190ba10fbe3e383ee8e931f141f742ad8f5a0ab20a3c779028d02de3b480b6800f1d24003474f8e9e001a2edc65f0bb548e631f86cea46f1a2424851fd80c247f28c8c1f3232146ee03391ba8ddf1294377436d88d20db28bdc24722f5453e124914e84a7194c1294ff180ce3fc287bc46b21ed442e2fe910aa2270a74889474d88ce1d3291ac43920d143be23390eea1d301dc87450c980f24322806c2092019055610681548577092c15d427b849209ea13cc24904f113ae23584ea843b082410e421f8412087a112c20904490996123826484c7091c131425f848e097a130c24704c109de124827688f7119c23d448188ce120224bc469092d0cee126833a8a8f11b42a3425d848e097211bc20b046d08f6105823c846b082c11a447d88ce11f223cc46708f142c603b90b0a40f1a3490351b980ee46e2887c443221d427e03d909ea1ab119c86a52338a1611f2918c3ff07f60e7a917c0250c7609ea916c19d004943e608b802485c7079c87c42dd85ba0fd4171522b80de48a634490c0874b130c23485770749144e3308512a08b10fc8225227867a05fa3d5c7c90f5548961c38404902317444088566a447002c09450b184920e6c858522184920e4c34782788dab17b436a427d849209f28c6c68d2319201642b8804a427118490950a180f6428290fc14d0bcd487632f86cc84df090413751af848247f417691aea4371a1c8e552198266023290bc65f2131425e1249096a42b00ac0ec808ea427156424451a38482468a408c8111092206a84bc391212d484633991b2a41f01d4852427d8d1e09f2906c6ad0d99480e0f69202a3ab454404445838b064752260c0790981482e03a9166a4131a0c350520788d201e42c28496892b11a403784948ee7213c3b95205803604ba0f7c1ef240700fc05444cd8cb6133241ac49b0d511f0e34286a08efb21843e183ee8ec71df441a8762a273196c89c52018c6e1a8a8d9c241051646ca8e7c681239d47fe26c86a8a3fb19d428e8486a3f718fc36f51f986e646ea8fbc03f014947d62348683098a12528f9c249212d47c60f180a8a3df196489b447f88ce11fa8f6c48723d704543bb87e2a3d31a8c8f3c62f0dbd47961ff82f6a39f473c38951e38d0243928f0c3f505ed462634284d123111dee427877a8a27119c024851286970d541a5840486eb09041ba51df86b605f28ccc145033513063418469098246628eec63b0c7a00928edc389080947661728128a3af11841be91a1237615d62ba87e48a27145423e45038a26140c2f351d58afa179a8e9c57b038546b630287408ddf016c8d643998dde10121cbc397073210128e8c657239112de34184b72311473e31886a2a39b006c07e467b8cae1a8a1bac67b06e9024e35686d08123111c202400181220004049427d872609f28e5c6ad0dbd43760f290dc899b119c26651c98d021a8a2c7c58f0d99471e32b91bca38b1e143c851c3843206028e0c2410cf60df413744cd809a13328dfc659237b1a1435151bb848219f413751b98d0a43a28dbc24904f946d622486090e7d1336266847ea3670b9c13651b185ca04ba8d7c7e50aea09b28d6c4610cf2155c24451ab889246a63049102a34f1f5c3f051a58e261a1c87f457590461ea22b8c5750ae2179a8d1c2e904d9176e367858f8c7e1be22c6c58d0bb6163a859c07b2165408e2339022a32b0df48ca51a18cf21584244476590461d921d2c68d00de125a1d1c3a307f20e928cfc03d027645c2889c23f222546561209194a33b10f481d519b84820b9c136811310831e943bbc8410eed46662bc8496a32f003400481bca32b19cc031826e892311a42485193906a1df28c8c4d901550db603a849486d30db41f98368a12f01ec84b518f834e181c2c5518d8aee12428c5c4c92313196c3505187881e1064603518588861cfa0e2c1c51d56076478641c583ae077475741c1838a00540e05183a3064614778829b1e1d461614f82a71dd9460e6fd8df3053a37ba8c0c247008e09721d6c3c5075a0efc550517f87a20f3454a4701829205e237ec7010c621bf236ac01b01ba40ba369c6d50c5e1b4a8bec4d50c451ebe41e87aea2f719a4132438f817203d211dc3f707e2180c11d438b871e0e2c2025179887e0e728bbc149037d45d63f888570ff90b2e330908084a708fc01982cb04a545ce0a4817ea2e302e407c513587de44d4429504f8416413c2f3427f84921a3c13f516f887242a2853c41f087a116211cd0a704711ef642487bca2db)) (q (ReplayFast.packedGroup 6 0xf6422b53e780e609da9dcd3b910b14f960d683a0a7c7180431153e182e608729efc43920754f760a686f18de2151a9edc39100ee42b29ecd13120994f5e36b90fea79f031c9e753d580ee09da9e9c66304bd4f4683f83428427441c8398212a79f055c10e53cd865e0ec41a153cb8b4e18329e4c0e921194f1e2d78720a78b055c2a853c38b4e15429e0c4df09f14efe2cc8720a77b14fc2cc8566a77718043a153b9900e15428bcc27122f14ede360872ca4f310dc93c53b58fee212a9d9c1f9007a4ec603580a6a75f109c073821d02d605c404a916327094eae07193aaa75b0abc22382fca757035c01253a986620d9a9d3c7550a49202e330847e8ef31de442e47b98f72202a9d2c75f01154e8e390933d0e554e8636084df0e5a4e7e3e484f4a73b137c27a539b8d361c8a9cbc5eb272d4e6636084f4a72f4034110804501b605ac012539583e2188a9c9c32f26fb10549be47bd886617ec0cb870704620e043de8792a7231a2c13c538f8bd608829c6c07305f94e1e2139386a71709c408e82f6a7131e3440553878bd64cc29c2c0e7043a0b7c16c817126fd4e0e16f938185b24dfe3318262a6fb0d143da88590e554dee20f934ea6f3039c10e53778bfe16e4311537589be149238fc69b0e3d4dce0398024a6e31fdc306536f86b61bf29b6c07921594dae301902ca68f11149a353698b3a18529b3c68d09214d9620f9354a6c710540b387b7868a1edc3da900b10b2084c39780c70d760b7a9b0c1671d894d7e0af903ca6bb4064841535b86d64d661ff82daa6af0fec16d5355887a1d1422c51fba34a1a1c8fd5353887a115a9a8c8070a994d3e21c8458a69b10e417e534b8bd649129a4c16704254d1e08f9058a68b1d149a1c43d21394d0608f82fca67f1a1413c533d8ea621623c4c7f50f114cee34684948f931f2442e533990b24cde3a98724a66b13ac2f3533390b61fd427c533181ce088a997c2d9265b0acc366532b8cbe1bec31f86cca65310dc809c3d320254c9e025825ca64b197412f53238bd6422a990c5eb04454c7e03c8492a63b0164252867d011e1f7c244531b8caa0cfa4c4c993131204444c144e38cba0fbe020826086f70a5419f437980aa04dc04442c383ae00e43cd8000857f01140c082090436179a05bc23f08c21d7c3ae90d30f4244a489291bb090e122416182bf06f60de40c983ef0e96138c05b501d80e2407298cc67d04d94c5e19f81392299052e0a5833aa62b01cc93d520580e248140e35313805a04e48a692e8a62304e4000530f8c021cfa986c07524514c2e33f90eca6130164120802f0e96138c983c525260b1d543e2521380e6484a981c045238606043bf90eaa6031d743d0882ca5ff18e48fd52fd808e098297dc669009e098296cc66925b14b2e02592caa44f195491352f98c0e406a97bc00904c5470e02291c2a5eb19a40279290a5e7188429b52f184f641148db52ef901e158a976c04908f512d625a847ea5d718840a18536a5d3193c19f52e78cd2013c24052e5886e40ea971c0bd21ed4b8635a82baa5bf00bc04752dd829a151a90cc02900aa486296dc04b06c24a8a96cc04f08fd15ce2b9856d0bcd4b5e259882ea5ab193496752d38cb6132441752d1809a408a417c049105d4b3e239853f259b13e43fa87c4a34719dc8d152cb8cba4b261ab8262a58f19dc41152c58caa11ca95ac68325694b0e32e86a2a583139435c52bf86620e8295ec67704d94aee046915104d94ae626986a6a56f134c35452b5897a0db2959c4bd0d494ac6348827aa55b015495652af8cba46f2956d1fd0fbe022a955c0070ed71dac068512383d2448a954c041014d4a9e034813b0172476219fc033058a449201cc039067e0952952c06306e609ba951c66704c54a862e9858aa53f18b4130529d8846085294dc1a102a94a6614682e717754a5e03581e701514a5632e8260a52701ac0515291a36e09ec131904504c14a3e3348262a51b010c26580a6a517010412e528980da028a8fac06f23e94a1e1d483a306e62f62942c06901454a0e0b984250bda0882913c03b244e0952940c673052609b293fc0590526485293ec747089e1d0a927c7a123b246ec00d924ea3b319f403387a123b209b293dc2f50d1642ba87cc14921f245da909c2f510a101960329212a4f30f5c229527789da1b3293ac43708a949ce3088769104d47ae03091fd05d647aa938c33106c549be347827aa4db0adc324526b8c6e1b32934c6b524cf02ec15d526588761162931c67f2395498632b9136a4bf1a6c4d84a6b8d3629aa92ec4430809496e3c29004a4b30fd411152578712070a92ac6892149494e22492518c12406a927c36f038549360c68488a49729a45f3818b169d4926173826ca48f010c32d847c90830b9c4205245884208828d0c3732341490e1998154a48301b4053523f940a0f0c50d485790ae3dac1468f5ea47b17b410f523ba34e1222919c609046d48463018236a3f301bc24951d789ce03128d9cd6b0bcd1d3e3a787a8a35f017c173867304d946867f8919b8aea46ea3d5c0610cfa0b9c3d58ff0a2cb198423e50eb81aa009285ad01920dd4166301901aa05f1d14056501f8bd6109411148618bd6087a420c115108209b23d5c7e70f5609b242bc2a305123d8a428c68b04f5125e3488496909f017c8cd48498412) (q (ReplayFast.packedGroup 6 0x83c38d87151a52436c69292171a0a364c6ba93130dca016402a8dc91b0e348c1c9927a9a4b0a946838d7726261b9402c80551b963624a1b8d249a53367c90b8da099d7001438a8d2919d2485c6754d29800a1c6c6e88d28a3bf477c34586871b11477e6e5868f1b09374638a86e50ebe1f5c3268dd09a4f349c3988d249a97016c2444d29854a00bc2a58d511a9604e4988808d039234a402c82091b0e477c6974d299a52352e1048cef1a0a0d6c0be81c903ca023c02b8cf09a5308241058139262202340e481d300b634a49ed817d06b6352a694cd33212e34a26e8c02f08e613b46e7d4531b92373c3988dd0a8a7197c90b920d1b9551463569152a89f119c23484daa8970834104817aa89318dc368543b841a082c2bc81bea573100c1fb85db0dfa477612b82d8a3331984263847d8a1211f2813c28f03ba023a69ac20d041e477248cc65725711e763ce8252800b00146ad4911897648a2002c91107ee100c16f85e50bb224640029199204e5124021803f0a2e34d404e944b09ae50eaa25c2c909e62794a2881351b52342a69ac03f23320b24a2784f328a234d4a2592291a6551462a58d56a89f010c37386a91b315136058813501a1512e2f285d908de127428b8c28a893001466a54478c421162813c3f708060b7c4888919000a33548cc80431aa617642f280430a2e00fc16484f3204e13cc2ec85e50a2e13549148c291a66127c95b8d36a04f13549148c29204e50f66aa849f1ab1409e020803f204e082457b83f708020dac0b38c0aa333333c3738cff1a0a19fc26b9024800b0014679513980b6083c105812f05ea33dc145867d123900160028dc78dce35623cec79f0eca4c42002cdc7052e194c19f879f0eca24644888027041e082c8668005262e486402d80591a3246646be4005800a19fc24d8daf094212943ce918b1b2d1e762ec867f0bca44e428b8da30c4214c2002c2970ca60cfc3ce876f02720b24013943d01a2001498b849b204d50f6013943d099213b487754418cfe462aa1ec4f30cb2194c33f86a1052e126c25e931700b63652a1bc20f0416466617a812e9b8f246433f92c323de35d26dec4010bc609f4a1986f68f63434c3d84d838722465a6b8c5f728153406a21814299cb015c0e5919892331b8c6ae491187ee100c16f8d1f12220fdc20182df041a0ff41078dbd286e24646c182fd05f209240128ce51a021b8c6814d0189e6511a672d437041222cc6808d71019621c409f943d052e33926c1d437041a083c48794411b8e0ba46c1922f849248baa20c90f041e082c097820d041e5114124802508ce5102a23c4670dc63672a1bd447286e34026dec91107ee100c16f85e5041a0ff42ec820f0a2e119c012824905f2510ca22890f288e36f46805447858a0b246b85445a88a0bac1738d84a88b17942ef85d90bc6344c17490d6a887083c105812e9b7b33dc6768cf505ce0b1c4874d1f841a083ca2249119a3e0fdc20182df041a083c48882c70592511467a491d841e082c097908505ca04c495d49119a3e0fdc20182df1222179410685d9041e36f428b891d288636a466b944584c2091c3198024a8870fdc20182df287150fe217844c9233083410789191236009248ec403041a0ff4107820b05ee243ca208025123a2364a1f8918a883082c48f891b11ba50fe0888d1709e633b2a1cc20d041e23cc47a80249b7b0fdc20182df12220834107846721b600946de88f32362134466bccd705020a5c66c4cd79ace0a2c66b51b1a3620a641468d66a36335bc1408d809b7b0fdc20182df041e08342338025122246c46de863d0c6a0a6414086a51b0146c6107820d21b635326dec20f041a119c47980249b5304fc8424d1f87ee100c16f8911041a083c6808d831a3e00941238d71058a366e14088f29a3f0fdc20182df1222360c680820f0416119c2348d9b1b5200d433e80671b7a35c416286550502449468f87989b7b18cc1304d1f8f42492413691b11a3d2446106820f0492009431989111a0236f41308d709b7b18cc34582c5287236f4a1e82970d4a135c672543d858a23d2a1cc29911e924462ec85e508ce145ca1c82c7123650f44888633226d50f6319846709e61b9c89b8d98a87318cc23394390592246c27982611ad150ee3738d98a873098467a49118dce33fa487c20d041e24444878024a86f0b1c67a5435831608aa97ac69100f64bd2a19c35904bd50c60678216a85f1acc2f3542d8496092417b41b7836206dc012542b8b8e1632132c36104c91c163828720a853110430381b92205509e22081a50469509630381a7046d508e29094218eaa204aa0fc607034e440aa0ec441036a08d2a0dd40728331ffc30854178bea501ca0ac7ff0c25504e082940aa8231e3c30a540f81de0892a06c5e10bba162aa05c22f28131e3c3085407882e032410b472f8e5e44fc999540587a244ba999c53f0b361542883d333220d41fe83f8346a80701d42c842658cce099217fc6050e7d0bee17f83fb05f54f8621293e0a80314fc3d653ff86362f723bcc7790e594f9638893e498e70f0c1db8c72a46348c417c53fd835607f29fdc4470e814fe699e93bea7ef406482653f58bd640c29f9c0e9043d4fc61928baaa7df10f43a293e8a7db1a3c13c53eb865a10129cac5eb0842088421e87450c024e5422b53e9883a) (ReplayFast.packedGroup 6 0x24166ca8d990946365a481cd911b4d11f63308043099611f2480cd671a0220d420183f71202091c12482d9236223cc66d8903058a36a41248cf707fa50b467682e711ed240e10488ad0c7a091c67a80cf0192241c436852b218224244814901920a0fdc20188351202010416c803f1ace34046e48cf31aa634ac162854b1aae13545d5943d24524ae26e4c0411a99241641a89010082359c14c8d4c9203359c41a820d041e009448082a305320a346e480a30c6624126e4cd67041e08340128901054618cc41a800508060fdc6e88dc905b2354422d8d5e9ba30a3414c82a3120a02a2484c49f1ad5241669a8d4d1a9e354413183d5236d240631984691a0200144848263120221bc6e88905216b50f46a94dd18c8218cc29586cc920320d41fe813101460ca44804909841222bc2348d6708060fdc16c943919b6338424f8905121233ca6e4c6410c6614ac3684909819e0324484852b10dd364624e8db49acf3564680c83519d3135c3544ce7a11211ca671c6e51a05336e66d8cf88e5f058c3974ce18bca177c2ec85e319f60b148d94cdf9ace0b9c6884cdd9336274c06789c699a3100c1fe8cd099b70b146b44901a0762402669c08d22a2468a4f9c05923aa468a48ec143139120d648e88351ab121061508d90906b001420183f70cae210416c88350d46083c10690db1a6a012c95b8cd319ba152c670483599c60ff42ef8835125f1a043a14835906a27cc6e4840319c60ff417e820f041a0fdc42082d921b6333c12380050cae0824959827b288a24bc012825700963364145805915b62ed4046875d02ce1e8469c92c71a15336667b8d851afa35dc689492fa88a23e4497828b1b0a35f428e8d1299a30be4a214ccf805200bc67c49f3800a195c671820f08060ff4105812f237a0be2420c8411ba2338c002884119a2336c32b840307fa27cc3e182f893e7338c0028ccf1082334466d865719b23404a218cdf13e648241fb83fd228e511c29c4cd9a886050c66c4cdb8a5214ac8ac8cda99b33364189830913c1336e6e4840307fa0bf466d8cdfa1ce511266dc20913f6276c4cf89f7201242d44134cd993b60c7c4f84cd1800a195c90086d0999f195c28486d10c6e462a420cce319ce333c002865708060ff467491eb19b20be433b944319a202c409a805f19be21041448cd72866336a66fc51d219a337a8f5cce3000a195c36986cf0c6e100c1fe91eaa233446406851eba3d60bf413d51eb8d4a4566295908499c700149308ce2a28f451c25284a11b2d451e6ca84ab1b4942f6016802919e9347e32b911c99c7001485e82cb123a33fc6718d990052347c6de8d6f263619543cf8765228e4c5c90c80591a3a50dc6c05147893612849148da69b7b1ab433186ce84cb012c1324d1f8d5a0a2c14b82a11b0235bc6c882490d16198c68f8dbd0022192285ec91d217a3562377c05b228e1bba89cc7311b8942f633f800507ee100c16c86630d45364e24d8d93094244746d34d93893644746cc491d800a100c10683f7041e24746c98dcd21b60b641654dcd893648a46e684af095a129c8ac4dcd99be127c66e4d93923a126c0028d93095a1b946ce8dcb8cc24ba26d9c6e51b3933ae20183fd041e082c09790bd06d92476106820f19d6335415291eb21b644e40148139123a372c694867100b64524046875f0eba1f5c8948d4b1b664c1c37281431b3a193423984ed25e63732983c5f9040204043728d9d0c9a11cc975c53f09e24c1a95cc6e51ab9372e48e8cd519d60a946d9840307fa083c10584bb1b96430434882f9025e050a6d9c6e51b6d363602a80571a3643246864d298dca36aa48ecceb041e08348f590db1b1a456466a9139027200a40028663054a34a44888db30cda1a2c6be8059123a02349808d189b67193435680290dbe36cc3af87d724ee11ca6d9c0292432023468c805905ea35f2694c00519d647ac6c68db3041e083486d86931b4a34a49144db38d5a198c12385df07fa36cc6d284690d12192485287090e7d36ce4888db2a2b3365c4888d949b1b335467591eb227204e4014820f041a436c152867100b602343ae91291a96155495c8d97041a082c6d187311b421c5c40f8d8d22b2350a95cccd519d647ac89c8139054a00a4338914900b602343ae91291a9617e43af87d70c9a11cc29f84ed09e24ae46ab92eb1ac94ae636b820102024c1a89cc20f041a436c15280050d7633f467c802f0dca340c48892b9227233ec338805b228e352a89cc02f12224ae489c8cfaa3d733541528ceb000a1aec20183f705b21b948f58cfd19ea340c016891119f619c402d92b9011a1d748948d4b227247b61658cf8a273016c33882a50402452404685f90ebe44e43eb8ced0a324b528f5c6e519aa0a9467591eb23da016c9898d4ca3d747ac4888d5ca3d747ac6b65311898e4ba62848478a57304c48428dc8a4f750ec6a151ed854a17942ef85d90bc646cc98986e500b201546d58d7d242634628f5c2a526261b9402c80551b6e35fca1b8d1a9ba304e46794dcba10a12ec4e88dc9826e04e46764d938dca339a6bbc0b1026a14748f54d7580c247b2692c29925d133ae0028403041a0fdc1078ceb1a4a337433090db05b21b948408ce69a53001433182470d5a083420085e3041e513c26d80250d12192439892b90ded34961528005041a)))) (q (q (ReplayFast.packedGroup 6 0x44c03980650eea022c002811300e601946ad8115047e0d640c9802919c5064e0028053106a022c046875d0f424a04174800500a6022c3398835011a1d743d0826f22521d7c0398071020200246ad82011b5635244808461229212242fc855d032646649848d9c86b30014029883519fe36046df802919a508fe0028009047d019608a80050012356c032823f99b624741ba8da680cb044c6ad86ad000a01c4039811500a620d4045835900ca33ec6be8d45005202343ae87a12502465417292b91b6101960458835000a014c08a811300e601c46ad86ad06b20024032823f0e623422032c6710202022c014808d22921d7c3ae87a1225234f433884890bf211846ad86ad0dae022c100881f00ca1574243928123760b940c992b91b764c248cc8da0890f36243988d8a86b3369c67f8d811a8e00a433e8821011a370c3ae9201257108fe67f8cf119ee341c253882082270454089823f1b4e34640458cfb1ab60dd490c875f0eda00a40588663000a002441a83591a510dd624d84ad04fa365211fcd5b0226198c08a800500a6002441a808b047e129c338837500ee121c014808d22921d7c3ae87d70eda44a43b086ef0dca3482377c0771a1a1b5c3774761800a01dc6ad8663001220d4058851d0dde35241acc6ad04c20af41ac46ef8ce2014c6ad8663103e019437787611b6e365c3f1c6ad0a121b323b0c0091ab646646ce8da10e62368a377c64d08e613b46e78d5a890f19c4253808b1ab608046768cf10ec21d7c3ae87d72252121c24480650a32146c67e9199199e4b5467c43758ce2129c00280530012022c6ad840307fa0bdc1ba8ccf005233b467b882d107a1ea468187e50d5a466424492b919fa155c683437580fe001403e8671094e014c41a808b0bca177c2ec85e3041602343ae87a1225212242aa87e31a26468c8dd90d706de0704693808d0eba1e8437783751a3607ac68a47e3894e00140298835011602343ae91290f421d7c3eb83fd08060bdc00491fd0116129c6ad91af19b21ab436f91df0dde35fc8cc86cd1af613b43b9c64d08e508fe0028053001220d40458d5b19fe3474014891d011a1d743d0823f1a8e01dc6c086258cfa208a11fcd5b1a3a33fc0028009123a35dc6df883500a6022c014808d0eba44a440f91391b85044e08a800500a620d40458d5b08060ff41059157217a336c046875f0eba434c8948ce108c21f8c17282f704e20bf403b81131ade33fc68e8d47047e4c5c16280b10e9618945a281910911044e2308835000a014c04590bd011a1d743b9912922ae19c42448cf31a2233d469f80b1022606440cb88fd000d33ce41a800500a6193c04586711ab608049898ced241247b2670cda719c220646b54cdba2ae0014004891d1b4e12b46ca82cb1a51247625384a5094236d48cc8d98921334448fe8d72908314748a447e380fe20d4045891d22ae20d403f81430612271a3bbc4b310151dd66c086e51b091d8690c8cf2822b00141fe8075080601ec17b883500fe022c08a9445123918a6851872c84fb142486a411587fa001403a840300f60bdc4838d5a8117356c48493db19b6045469a800500f624249ed81150cc634d4002800904c20af4420826306ae336c039807700a620d420185df07fa178c1528da71a6e33fc6a38d1d0056072c314808b04fa0bf46df85911b860bac96346298162369c331851d1b7e1ab436684ed0a1203446c9876d27490d6693b80d0822b0a9414b8d6e81171ab448484010bc6336c345884121d20a9414b8da71a3a351c6b7846100b604dc3318d35000a33fc00c8009005202c48a9826304c20d5c1ac82bd1a6e1bdc0e5814524420b9408a87750eee1db43a587e30ec2513431491b3011613b46cc849b21a9210615288409213474433d86850cfe195c6978cd5121218dc6d286a90bbe49f429486cc9b4b34bc66a867b0d0a3692484c28b121134d60238d3484fb100c1fe9221271a09f2a1dc4ed0da550e632b9261239347243a154338e220e9a9edcd2f19a94bce0d681f8a38f078c0514d358cc60b5c1304d2f9a6a34bc8e38d4e9a5f34bc1448d509a6b34bc6a882a31ab134be69781f325e634d413e91c722354c762889168a60f04ec0024d35a5e634bc67386a9013e34d433d52f39a5e02640368ce70cae498483c83fd0bbe1d0a697cd2f25d3002401e8004a58f158463552b98d0e1b7a958c4d10d5134be6978141000a025c03686a919cd34be23e80ab0146135426b806d289634bc1468d991a6e152c6da4d2f9afe35ec2a58d2ea4030b94900520980b600bc04691490ebe1d7428d85190fae44a49678d4aa4031e84136426b85160b9c0e8837306f2454413551eb93ba033c50151d588060fdc104820f01ee03ec02382daa367128424351b18282456601e80a6a29b0834107824900f60092873c655007645348924627850a02320c7c2410ee61e84136826b0226189c0c78006a1b716f42dc84909ba334d48604dc9801204ba480cdab1a9236144808db69b53106c3964da58516362a6c8d017089935e625684af1b2d359e03d92b09a570ff42ef87409a030a946ac4ce79ab20a346a74cdb85160a946c04909854235e2483c689239524060e98559263920d60028cf3026a04e4687806919a90016002883508fa2402482c03b0caa339c98d4903920a240c24f84a91b49) (q (ReplayFast.packedGroup 6 0x434c913449780d605240f181c286b3197c2c7419b8cc24c420adc00921810456038812e8003000466a815b022a01a498341159ab6066c1ac811500de11f41b04115a5d204521b0cd531aae12746aa435982b64ba40cd808b1ab6045420185df07fa178c105806f012e01b4035809505ee16245dd924b0985056e9748d5b02b6045608a800482b7056c974819b0116356c2ef85e300de01b404c806900d616241ac83fd08060bdc10589c9130a26c44eb818b0985056e045819b06c2001441a815b00de356c24b89d0898735041738d0c892f11f4481415b86c2022c6ad8d1f000a01a41fe806d08060bdca22815a86c34ba408a8d5a832719540c9419b83360d8403784c325d23742243c0eb0d990dd60c48d3c86c3000466a92e906ea0d8495b8d5b08060ff423e8115000a01b403482f7090e01a4687448780da42d494c8d4e86eb4adc6ac436189aa066a0c9c03b0325066e0008cd482b720d44e4411582824c72089c03b0caa4492000cd5b0226066c08a800106c2056c8a34361a56e00021acc131263a20d2161c0752109066e6ad80010cae066c34192b283373554089820d0412066c014802b058642f4677818106c23412161c19b005a353469a8d5a8337016c08980010116356c104820f03360b0c0ad8511263a04f407e8131057a0b5c046875d225224248738d1723fa3672161cd5b24c2000211fc01922bd066e6ad800124c2066c02d808b106a02343ae87a11ab6000432b82c3237a08fa161c05b106a02343ae91290f4200140398071058612241ac91a31a82134c2ac8d7e86b3001403980710906134c48042c38cea19f46c2419b9ab6000468f805b011620d4046875d0f42195c0cd87c3047f120c66c94452631066e02d8835011a1d743d0800500e635748d18d4e832711cc844912482b7132440541138002056c342811282b7064c08a8009000a356c00086570116056c0048005009235ec6be84a1004e361466886751a2604dc4204193822a002400280490002022c6ad826700b2064c8a3819b19a2511411f875d0f42468c136867d1b5508fe0048005008a009c046808f026e0d640ec8d1a83370024002865702b5064e6ad81930001056e356815a8327002400286570a22134c48c86370da2038c288853482b71b3407886ce822b000434181138cf6356a01cc65500710226044898b02c22682044c16702c62602032c6830cae4aca000c07f0116356c201820907fa0194000849b0a26356425384ad1af214446ca81130012009c02280471b9a34c46b48d9d19d60bf43278d1700aa04dc1758adb022a02244f9875f0eba35ec869877b0d22125c84f8255219215541b7815b0336350a08ac1c9039649ea089c4690116356c104820f229a4c7407e8d7b027a0af416b86731a2e35a4411802d20422062000cd5900ca356c0898001005e00b437781928003044c0328d5b000208fc1618115047e356c288846901164534a1b8049008e345c6b48055026e02343af90d306ea367a161c0650226000423482c3229a01246d942c380ca044c000823f0116356c3778d7b0586016468b8137090e0232377c66125ad121ea228486847f356c288808b0012014c03d807522d204c43bb808d1af64c0468b4001822601940458d5b080608241fe820f000208fc004805300ea0bdc2888907263a03f409882bd05ae02348738cdf090d08fe000811300ca356c11f811588060ff4483811505ed08fe000806501160b0ca22823f00aa121c2f2c1370119121e3ae87a125021dd2000c11300ca0004243807b026e08fa243c469229a011403d943706b2244409b854b1a350d6609b8d0a800301940898469229a011c022807b0116356c0008d2d0dca144469c94371a16015487382bd0da50006045811308d24534032804700f6356c000875f21a614442a583590116356c4888d6d1b720dd640c865f057a024a1acc07b08060ff416182fd1acd0b0e080823e80031a4403d808d000201540ec8d8d286e08fe37285e50bbe17642f1811521ad08060b18254832734d46b4411380ca356c0898193004e00bc01682010a2a354a100c209041e03f416b8d690cc212020c9cd5b0402064c098931c832708046ad823f0a22022c02d808d0ebe434c3eb8d5b0d5a031c104820f01fa0af416b8819032635a433086cc847f022c6ad8209041e144498e813d01fa346415e82d700aa35ac046879b103108066ad86ad047e1444100423f808e0114004808b057a038c11f90d31032353211fc23f041a082c3af87e1011a023c09b81c91aaa19c42448555210a06fc68581cb1a1908fe107820b00b6016402a8d7d1a320bd40924201808e011402480c70116082410580fb026208043af808d0002016c02c8057039236546998d6b1afa351432682c31b06363a100cd5b04021b4432f8d9e84031f5c6ad81931b5e197c36841938116080402d8671011a45243ae9129047e1222089c065022604c46ad85e50bbe17642f181370dca435c98e80092109044e03281931a52031c0458d5b04020824107805b0ce24524046875f0eba1f5c869912909121b941ac823f1b3a044c28a8819057a03f211fc5f90c9a08fc23943598bf2031c1008049008e36746b9864d258a08fe26f92ce8327356c013802f005a1b94089c209041e36740898d72822b04f484241138a2a0b5c07e4065800a) (ReplayFast.packedGroup 6 0xeec1e88aa684eb09d42238d6ea10b106c3bb4e13854a0a2c7c24d6f865209d421e8d6e9b5714fc22e427584ea353a6a4ce4d0532384a13ad3b126b20abc13a92991a0304c429b4275a10a4ec46d59359084604c4680868b04ea45bc8b382150d763522680d359210a04c49d883d31b560abc8db8d9d003201b49f291cd226e370c6808cd4a10b4d646d5820b055e494482292f11b1e01dc9194daba7620f4c9d29359055e0bdc83d842302621b6c36e90850032503c6d58259224e19ec16d4daba0f644dc6738daaa81f04c48e69407a01e14da9f2c0090026108c12c82db05b21b2c07b51cd96ae2f6c5758bf10866106c6a291cd0f2142161578423024e42148b3801f05b209646e153db9c3e0a3472653a5a7624d6415782f70242048c105907b084649448c6903f0efe35041a4867b224e24349d2937300494ec691a9358a75f0cc41ce53a5855e108c4868aeb1b8636bc6be4d6980d635a28e8c41b23a14e8e2d18724a6b30c549ac53978c124e36881807120354dce211817701da08729afc0a3266200fc10e5359864e2f0a998c03d01454c7603581bca39344dc8e4531987fe0b6298bc03d014949ee93d8e1ea627195c32c8d12a6231aa47455293a32e4a4a984c5470bcd4c1e983829b051e3baa983cdf1050637ba980d30105220a3c6fd53019dfa0a9c6f852c19e6e3ce43708f34a3bf09a49604d7d883608446be907323bd4ba61a78404a5af01ac0e152d5807a0b6240fc259103d1cf69c893ed0e794b3e00681c2a58f0bf417b868b258b01b48db52c187763be2959c01301ed09fe036827e9b87111c6e1529988463694079835705b14a06222903ea4ff03b416c50578b36415a84fd3ed213e09dc03b858ca4f7384c1438e4ca4ef10ac1da844ca4db1d1c78b52578e221d0a878c6dd21e1370e36e86db1b55208e34c87248d1f110c1ea8331034a208c1d0868f1b85494622386dd05f2492e3478d3c8603111c30487570c9236dc36e8300906711243048832a4931b5c3818d3ca48f17542c4522780d201c40fb521983d6440a904c42f1a894806859858ca3fb06ac246858ca3db17542f08516a3cf09346d851dfa76e2fb28e8c72d20e633ca8e6d0190f0a33cc39680c70d764a728e1c2b3080946ce0d1922ca36301a40534da581e636928d7c449020249428ccc1ff276207e28cac435045d46361068333207d461620d914d207936de0918db6a2f71d1c8da51698b5e4e8a697d1090f9234ba8afc177281d455e1278362a2a7040c21a8d269b87208c0d28dc304f54536839904ca28f406c05c8d78a27301dc13d50d78c1240b285ec5ef0bcd422680d80bf1af1411e37c8366a04f05bc0bb80249f6317f48864fa7879e0edc5534f57879a0edc5ed4d91885e0f3c6c888409ba30f341e78a6e9a5f1b1c6974dcf8d5a0b6a6e6c4e71af1370e0399232906720cc03992509b7f18b48f34dbb880a0acc36f4d9987fe0fd42018d989b732b040cb8a5c9b6f04840124cab82da00925c6d103209e070a492caa71956062c5c646f7866a1bda490c921124a19226dac6c3186536ce7ab86e11e9136c619980249b5f1b2c12c82da9b57108c81f877f066a19226d3d0730e5936962f682248e171c3c3854da38bda109440b82210fa61b546d0c16f0049367e191831d1765367617c8d8f05f936663bf926d0809365e217842b1719365618e8c029b2740643e14d8f80e646da6c6c223044201148b84d8b803e04a26c4c40506920b626c2c3350809360e318862d0e25344e689836a9b032f0c5f8910b16ad35fe202877f056619226a0c4231a8135f65f6877715d535ee6c8910c9af3440c80d8071025135de02484809ae7006c0e14d6f862a31726b6d2b9236935ae28885369ad301a49194d4f8652353a6aec6c11ea1353e1938be49a9b01b413b4d49855e108c000904705b1351e05f82ba9a8b04142fe822e9a87095c16e4d4185b634fe1a484049a7b182422487429a73108c2f680f3044a34de1ab82dc9a671b74324470b8e161922698c3cd17a134be06693c09a5b0acc9604d298fa21132693c5fb045d34860c482289a3f11042024d1d832e346e2fd822c9a330abc8084d17a0de41cca034d158d863d42689c3ff05c134460b984250449343621282209a170a5c98b4d0992124eba1c2c49f070909ae02c826a9a0f17d4a094d0580b2409a681c29926251b5600586d4907b17cc41e4cff88864f92397c4150e5d33f62fd943499f7104c9af4cf9895e49fa67bc14f24ad081e02f9248828f081c0a342ad84860ab267ac417286133ce20d82168b1f01bc2c74cf180764b12677c067263133b62139330896b013425a4ceb851a46ba671c4692319338621d905899bf3ec438b87151f4d205e10488168fa7082c3e94cdb89a2491a66cc04f22f5334e21d941e99a3104c2d986110ffe4d7a667d0d50a260b624f9c161123b106c81e49198c024612488c427272d242607393e09207082482249018e8e03fa47ec5f30c21117622e822c908317ec0c5822c907b165482b482d89be1742411c1a508820e72410c2f905fa02e49b9481f88464d641b247c3881e1caa3bdc5ed04451dde06582168eeb197ca284385805e19c42d7808f0eba44a42cc8d4a87070e141f683828ec317e429f94230ac91bbe0228219239a470a33ac0592501163e25f91b08987))) (q (ReplayFast.packedGroup 6 0x55261ff83f506d5551e31c8546aa5b069c2dd8588a75f01c403993aeaa2f0c745a24319aa2e0c62a91c425041236c63bf8db10809545617582e71e010c6618c95152a5a2ea218ccbf917720c644f85517aa46545aaa2c6390c5a1be2aa1d5452a860c441918b46aa8b26d44dd830b1361550e5b7830d16991dee074877a86072d345b7830316bd55063e1840f20c154fea9f8b59062226caa9fc305063a26d2a9ec5f7085e54ee309878f045d54e65a68b5f063226eaa9bc28d19dd54d621282090c7e351c6c25533886a35c2a98cb4d07762e12a97c3b716b954b61818307139d54aea958b47060a2d12a95c30b062e2d62a05c5f7085e502aa94cecb1bf2072c757552787960ed44e6544786ce1bac823d447208d54963fb8614aa2f545c4ed83171391548e18e831106462e8aa90c5b30e45547e1db898caa3b0ef4505551b88322fe26b9c0131ae5441e3638419220d546620c8ba8aa2f0c1418589c6aa2b0c3418189e0aa2700540048180aa2317ec0cb8230aa1f0b7c025937eaa1b0f5c05654f388361e1480c8cf30e5a031ca79549ba93641ba1c0cd4f087a42741c0550ba3024c9c10e4db9880a0e1c17b49259b72249283ac6dd0e2533e633a915119f11e6e047879b224908fe83a823f0c9151ee03881be824b0494a1b4db9a8f636e2a84c0ed02e20872a2cc00b28b1541e0f39102aa0b002c0048126aa07526496b55018082028a092c01b002a049289ec757227908fe11f801f024953fe30293faa9fb1bcc19d4381864e0e029a4c413269153ee101820515ad53d62f6817129e936962138da486ff06241bf54f98d523d22a7bce5723023bb2a7ac0ef043d537e207872c868b058c1a254dd8dfa3d6a6e6c5dd1b99536e2109264a9a303b411254afa0324eda6dac6c11b690e061c08d4ea8ff104ca6853bf85b21ab433186cca45b093c1a15075803a005c0924d7d8e0e4efa3dbc01b002a04a21c0d47f0702107c3db8aeb16ae52bc575827517a210f4a6f47b7a8fe0e04157843d083e09d410586090efe2bac5e8890d0f6e2f6c1d88d7d20ea48d43e9910301e2037c91683e08f6f09d45e88aeb087a51fc20f8381055e082c202832d0c1240b4a6d8a6f0752057c3db4d818f924f021c0c3811b022baa1c0cbc329ba2f6c218827517a22f6c197860915d610f488181850762417c9be885302be1eec537838119a61c1c5f954dd8c122bac13a8bd1205a537283ac41520ea0b7c3da86bb10b21ca2a79c6bb05b9529e20d94a6a9e341c43e654ef8dea151419d54d3a9de534c64154ef87860ec464f54ed865e0d0aa75c01b001a03daa74c01b01ed539e0b1937ca9cb10549db54e3a95a41cc84154e18782417467d54dfa9b60f5ca6ed4b714dd536e834947ea9b30cdc1d047b788261eda3a7c4610e9d535e0828cfca4af110c92b54d58db21492a69c3b718f14f9622093e4a8e30ffca38474f80ce1d3c677437f88661eec80a837f0452099c08082f6a8a7514c3c354d1a0da1f34a67c3c308994b8617992e0908f21641e48846a99b01141c754cb81fe46d480392b8a9930bdc133837ea98f1d6c429547fa8fe2eca6c0c27517a2417c42990151b01531633194bca98709c417b54c1855e085416d8047808e52fe32e8262a97b010413154bb8cb21a8c31c86faa973197416e54b7a936417aa5ac771055952ce0b38344a9631a146c754af97b641c43c8946517e152b62098167207952ae0b3937ca95310ac226507188361e1480c907082f300fc0bc54a7a10a41cc9db4d1d88663472838ccf320e21cb2a52d3ed27221d0aa51c19d06755286027928ea93f0aa43be549d88721152a4dc85d201633eaa4cc00d002a028a951c2df05b6011c95152f1a5e23c3aa4bc047008a0d8aa4ac66109b534ce36d8d32a59f522c96780f8a9271c1c9de5491801205eaa47c36700960d92a46c2fd05f201cc8b3548b8026002407c5489888a116297ec42525f95206a39804106c54bf60b992fd27c1518634d94810e5509d613a9460a90f196437c86390d4552163698f50a9070a4470f54818b5e4ce2a3fcd1715d551f628886d2a8f706340c48ba0909b18fc31b87128f831f04426547986322f92a38c73128e151de125824905f151d63028742a8e70d8ca238260a8e30bc41cf546f8cae1a8ca36c6370d9d51ae0da81af004951a6a2f946780ee0bdaa32c4331a89518e022804706d1518619383211765517e17e82f70d1646daa2ecdfb1be20a1c6f7545b8892451aa2cc0090251515e3048d78a5c302fc970515f8bda10948af54558a8a179aa29c78103bd368621282090bda4a0c40b86d51b4234324b7c96f12e60092a25c2090eae17b44b952fda88e4bf41b1544786c6199c1b34d1f8662347a6d5c5fb0b3636aaa22c4190e55510e2d68471287b15342e784f4a86f01c40de54358bf2426c40685250b9e159aa18d0352099154e0b085af0aa5508e21d901aa82705848c2540f87a207829f2c607037208f270ac7070a7e16640cb85669c0f10ec81d429d9c2a381c14e8e189c274c047098df2a76318243ab492f8cfe24ba82ed05d08991176383853f0bf61172959d331007a4aca7d3cfa7154e2f929d2c40d26b3058481e52f1850e3be294cc06900da0bda8bcc1a922f137466e88be507a22ac293fc16126654736211825724fd35be21d8456954f) (q (ReplayFast.packedGroup 6 0x357a1b0c46908ce0d82473c46908ce239c4908361928a257c1b04945928a4896235846d0c323d0e30f85e6928b48942348f33093a257c79f492191ce11a423395c512423c6478e84a3128a3ef430a49459242119c2348f1911ce571478e84a31e36129c6fa849b00320044054846703e63c24151890c92432484063914d19e5248647395c9093a24849fb88270c2a56e2490c8e72b8a572424f8e5d0c8218cc49082bd05921b3c7a0492191ce572424f95c5094237ec09f8e8b093a190431d86330c8a4fdc41388390c2a24844be851d1e861ba436f86bb253a538c4a255cb80320044ace55c98c66191437c84691e5d571e0b08eaeab8b126c31d86330d4156c61e1943ea0e741cc48e5133a26633d23a4c243048a1d22ac1c4352b0554b69cf8da8a74320ec37448e7914254b4a7195b12742239c20d82110406190431980230032004400f852b12de17bc4be86cd09be4edc360885310ba356c8058757123a17c4ae1c5490f5954b64af86450c661be49d095ad1e7522864738fbd0c2a184c2f885f70be617d4234846d11da25e42d9952d11414e8691293a12b833ef4adfc5a70c2956f62d385f52ae9489691284670c32187c6a98756a743239c9d095b8ab77055c48e55b9a9c656c29d0c97d0836008c00c8011003e14ac9d0896eab6f106c9db55b5883a1162ad8c88b04ea2512ad1c63b0c661a8a839d0731b51239e47386330c8a119c826885d2016247437c95a31e7556be0ab918491cf164c47349678c021d5a4afc6211aca56c2473d5af12be239c10595b112cd257e2fe895e92cf259cad9c5f512bd56bead795b12aea259aad8c6170c361d5aad7d57512ce18846b255ad8a964612912c4671e4d1e6e329879a871b0e3491246b18d5a1ac417e54498c5a5122ad5cadd02c2298a901c06d240549363d09129249a09baad4ceef052e37e2ad3cdf9026e3a22764c0432045155e2ab8ec90ab63cc22abc5590aae3b52ad2ceb52b47152c79155a18d361a645f4559f904e4022096c12d0c45418620d90611b5156760f980a8a38f01ac8e352bb851604e402c92ba892f0dbc2aa8496a593016c01581d7011d242e02592c8910f242c19388868e9f09043a7519ba3363d9296fc4ad25bd566e2bc931eab334b6429492e6a04319f414082072042044aacbc2c72249565600984ea9cd30b1c73452a980da4aa2ac9c61b0ae556460bd93e90301563e3608628ab1b108410e558b869e052aac4c66305aa4202ac3d45d053e0a4c775558582c2514c9ac5583820654eaac0c4190d8618a2a9dc5f72a7555fe2fb8628aafb107c838557b876e52a2a26c161123a1ffc9b451f18c0610ec881479b858e0a5c3cd4dbb884640fc6dd515d80d600fc8f843fd88020ff41ce47a5840e51343b787a4a2b301a40524627805a189a7c3c059051602327b2c67d22b9386e7768ef9050a37ca14dce5122b10a0e14d8e0f1c4e0a0c70d429b9f0e0a6c1478f649f0f3db41428f86a9230054a4855798b661852abbc18908663daaabacfbd0c19471648e91c5045955ce89887c289df169c29f85f327962094413880520321534395872707d613bc3d65571888a18249299103033a36da425c44d220a185240ac815109555be3418490a99f1b9439153b98812533a97bd3b9210509e613c82770c5a4bda70ac5fb1c290e1602d83848dab082436a551188665442ab6c41f24c951de20180010d760fdc16f40b780ce02da927c071249d2086a3b8820831f01740c74779881e1de29c2c42727094a1e0c29286a1f301c487c5415881a505240fc659103d5556009800901f9505682e82168ec705b43b15195820654ca899d073221142c621788409f4b10bc8994f9fa21227827b8d5551369394e08191949ca3004c00480f49c7f3dc43094e238bee50526efc8270c25374e6e98dd7027239426eacdd51bbe04e47294d778a2a35da35cd0b10b0d0ae615c86b89c43388424f8e229c6f3e7c2508fa49a27344c23d4e2d9f6a38b471b8e3e9bab04d409b8dd4aad7006c00680f8aa73091ca9c5569883a4582ab3c0bf0809347e1058d1eaaa7409c1104fbda7ee209a7dacfb51f7a12847e7553984960b6a71bc49f1c6d3ed625384ad1f69545ea9c95170646554aa8bd51713614a6e35d80008ec7151494d41998ec60662ab2c5b116090d9632c865d06c9558e32d847eaac316a42ca8aae9a27013c689433386660cd4984555f881e50faaaec1851ed5556e0658ac4aab317dc3ac822a96cf2d9c3638b9a81cb039401255578662110c1ce529b86664a6aa04c5f7281208aaaaac9ef1a3a27e2aa9c9b3062e54e2903cd3d0892481c8814d7f884635faa8cd5190e5532ae0228caaaaa3110c3a1535b88464d6aaa7c66108f135de3308d76aa9b0fe41f8836aaa6300fc1b5552baa620f341db8b4a860754ac181525d8bee428a6e9c137026a374a7c5c0050bcd3e1603792a89ee31e3c1164f6b8bee50241164f63819a03245684f61808246c269fc3531a7d3d7e198925c9c2f360c84c4e0983ee0d5c0fe429d94ca0edc53342919c2e0a447048287053e0a72148ce17054e0a4414e4e099c120a4c7af4e179c2e3d84141829b05393d867c282851c49385e7b58f63051e3832705cf711c160a1c14f8e169c17382c1498f609ee33dc471f82851f15552e2bd91029a27108c024804d1a25) (ReplayFast.packedGroup 6 0x25e63a894448d3b18cc31d86a50c821b3c0698dc7279222bc34e907c8fff253435f85f50be61ffc66989789b8f253429849678b6618424afc42124f1253606990fe928b574436648df928a21cc08288de928b0444083886a924314fc0b192f6918b0a5c14082991c31230621d820b0c66004415782db1a82098a452c3d72469228620e92748eaf3dfc1468f688dff576c67d446b9c6a230471e4193858e064a234c11f1241034e06984678c66191437c8f5a81a71bfc235846901a61cd4233861d0e8d119e3ab8d5b1236082423388a511411bfe23486fe914322844a648c1893e3932450c31f122d1bfe32086330d9d11ae23486ff0c66191437c86410d9e3d3436188e71165119e008846b08ce007c28b852b01e91bfe4b382090c8218ec36f88a12bf61d5c29884210dfe4d3a450c735268511a623489670c8218ec36f8447114233b4a0348a1884e082432086330bda14dc36688a088d3190431d894508d21b7c223895f0a56371c46048a1855e18ec319801900222282460c6410c661b3446288c1064a22ba462c2af0c7618cc00c8011083e228616f82db027a4a4417b446992be1afc31d86330d42034c23486bf0e8e5714450446988d2119c20f843d08a6228434c8f1d1e56572caf548a191422312457c8e7115d371e00c800501d6034c29884d312c7371c000495f92be034a4a2c8e710ce0c9c45748a58c7618cc23484670d4242d2443c4170592085a236c42108a5034e35380d308da221cafd95d8910f0d8435f86a70c0a1cd44b1859d1e7d11b6af380d30a5611b426b83610d7e167445289450c0a221a4a2c52b2bf625143ab48a59aca1cc488d446d81a6135c6ab8f350dce3cdc79f850d0e6a1d5a069c46d1aae0d842988f3f0e6a034c3ab446d86c218ec29886332bc60d8429b86bf08d2008c00c846d2c1e04fc45292530c0a161c2c487110379583e29b960d814214c2b05c11f24a5582620793b6a02f42c480b943e9123239c4485607ab0222caae2c4672b8a3c9ab02c76f221622d647388b4ac0750d4412860cac03031c9e047fb8ff61832882d105089957be81695eea763082c9d848ab91ce22aaaffc60d2bfb4d7441348c191ce23023ffc5f50bee23b2307c60f0ffe33eaafdc2090bda1d5a71bc4430c12440c8da8395015938963c795789c4310f420248a58b661674452495ba95a4e242a849379c4238dc712490d8786103c841937d10be0fb469448d58046004421380e7111705fc10e46bf91ce23543208633111624349e486cd126e18cc32286be921b24344ad55f988961d1a486c325121957de2f680e9044957d6223907aa4eb0f4c93a55f3a6721f0aaf0c41d2bc157c636f8d3ca3a7008c00c839523a557be31d86450e2657b6224941ea7e717b49f94e219c42129c2568f9cabd712846fd55e99ece0a2c708488b91160c9c48655e78c7618ccaf1c46908ce578aaf2c0a103fd578e35184daa95f52bc41355e186620f4c1b355df881e49daaeec33107a610dc1ce55c588d23cccae2849f1e91576e3ff861491a32244468818b1155576647388c4abaf38141428f06a60f4dd484d87829c374c1c70d55d58bbe188aae9c12722dd564621e959092cf08244b355d1a01e1b3aae7c74527c5246e36086c31235573619794aaab93155c76555978bfe1622a25c41d26a94be636682dca47710ec97c46d18a221b42195c2c506564c6a8a1c43922851a9e353944b094648ec23395c51e39512e91d846908ce3c6291dc6a7093a12a423495c51e553ede2f586229f6b194cacb4e3f858e044a71cc2f50251357e222941e8f63174c110432b8f620caa353c4691e52126c31d86330d4e119c79a849f1e3525f61628e7492e73ed425284af09563eda4b7c6050bcd25ae24e84a31c5d24de3608972919312a471c489b9e363ca42508df88fb317dc2198e3e8edf239c46646ff81a60d843a3843d0c8a18cc37c83610c821bfc2aa85c10ede17b4366836100460064008801f1e9a1b044b79369104e4064841903b126d1dbe32286330df2239c31d86a3115e1a6c7a246ff8c8a18cc37c836108d2119c37f85ef09da1dba37fc6410c6611a423385ed0d9a1bfc3b7cf231e5e126c26a84d31c023d14017805b0ce248ec3b946ff8d823d32069c8c90bda0d8429b86410c6623242f686cd06c2034c4be896b0d82169c79b40d38c8218cc46485ed0d9a0d8406984d701421bfc80488272032357c39386c10b52226a37fc5d30c661914233944b121a1b0478f8f371e82152c1518f4d1d663c441ad86fe81a717b42e9849b06c218cc32280d328961b0435fc6f91e99034e2fa90092b02209c80c80d31bf257346fe40d38bea560409888e708ce572478d8f37005e1afc360847312361f64073876f01a6396aae4d009104e40642fa95812b925736360891b084e039c84185a9043a24dc0b9889a91930d8447388d5128a14ac46488cd0d82572680495b9a256209a4a2c94511ce0d8446a88670a6e143c2d392259cb604e46fc494591ce0d8446a84d7128a235429b850d0b4e357e79b86e71e69251632086330a56050436688c9119a22bc2fa95812b1e0c3c4598407042a22d2490c44520350d864a2836111ce24844b388c4928b239c4908529128a259c4644945924214a432086330d9a1b044a249678bd6259a4a2d2251ea1248631986450df2))))) (q (q (q (ReplayFast.packedGroup 6 0x58a6a5688bcac4f137c966413382663812b12c1d51bf13bce16482c51de5588e38193bc873b0fc41ce42fd887e0abc17e8209084e101419b83390ede036c0768024ac4336dc929561f9f5e1c647f6561d8d861b044f2561b8b4e55d28e9c2fd23a60bdab0cd57d104d585e8f9891aac2b09d45124e2b92d638aab09c85711e55846009800901ed514ea29891ca053065c1d88707086640a222ec59908b9579e00980092bcd0d9e19883d506cd583e78a8f0d0e2a3c3ab03c44520b14c1e9838776ac0b121429355fb8316167c7b555ef888a047c11a55eb888a568aaf3c6032366046c11b55e38b3e1842aecc34b07c1575e08b8010aba310842f593212ba20882ae9c70d0e12192296bd2d7001a448aae8d1f1289e33823b7c2af0edd572e15790a90edf0bdc10a876f05b157162d783cf2b0956ce3008745087a1cfa3e9c6030fa556ae80a9002a9c31024a7055a38c0641640089102aae313547025553879e103c80b5523881a0f3c82ed05d26b14f8e2f593e292b7059c4ad4dab831636aaa61c2d105aa1012a4bc67d1a961f7c7c35475813e0264012546b8516468a71cc0731c71514616480d0a89f02e40228010a84f406c9d8c3f10445080601b90d30401179602a85e4a75f01d4249437999d645441bc53ab8d5a1a243245343aa760f9c314504f8892413a9a0c40f0e564c5e81a95de81cb067c0d480e4a60704f48b852f19ebe1c4a8a5c6af017a13aa80ec4ff22950046008901ca51f0044ab852758022554a6bfc0111afd479e00891e69b6300446d8525b8022548a655c0111955409e0089026a45f0044a3551b3802246ca699c0111a6536860088da09b4700446d14db7802236da6e1c0111b8536660088d988e1700443854821802220828e9c01128a11dd600887749223004448841b7802206da8d8c0112605458e00893aa9a13004468450f9802243e288dc01122c519260088648804b00440124d8ba18218dc275419980ae072c0a281991b1543ae09f91b0a16b42d46fb849d1be942d625584a51e31389e29f92f69c33010c23d4e0fa4de0e8413b4d8b805a015c04744c38292078c01f84c29aeb214c3944d378d861b04605494d807e45ca48fc6852589189e02c862691db0ba401492ba91cf050498b48df978a0edc5e348d5829a413c468c3f1044122e62068e23042d22d61e09016915f004421f82af066241148c6820f28ee525c01293af298522ae21e94748427106c067821291230ffc1fa83629103013c97d929d251d039600880d901c921ce00880e121d521be7638df303963aaa435c86b14ce0f0c531486b87920f3c5e347f382c656aa35fd5610d7d1dbe008866328a1000e6ba800322911afe65f859b15611a9e3538dfb05163bf2353c2a5051a37c22b0c5611e5119063e8863b881a55ea319c11f284d119e40387f2872f209c30a4361a4b6209a11fc40907821132069c4452681028e30384688047180439d401186c200443a38466803f110c3a04019854a3d22008c01f087a028c00c86410c7618cc008802320761a8c1319127115e039c9e492f8803f10f44a686bf003e034c2fb823f1155034e21e801f047e034c455423f81460064320863301ce4f2423688d52b1a1b3469b40d3929a1afc3098825202a10f400f80d3112216ccabb8397020208fc30287430e22239c45c43978146034c8b79604847f556447388d0803f10ec0518019083e114c4a686bf01a6582c69e860910de440c8e9823f0032190431993c90d9a007a11fc0d30ede22d444886d90b663ce200fc43b0146006420f84530c66039cac6890b05b9006611f801908761904319801f0d9a0e5c35385d31af11a9e9d88018872f028c20f8396847f08fc051900f0d4d006611f80a3129a1afc0698019003e21ac440812722de21cc46f88c1886a54ea1cbc8c1246908fe11f80a3129a501a11fc23f24a6034c11f820b1a7a0e5c00c8d8a872f028c20f80d30c760064157891b072e46da11fc0a301a6006400f95d3129a08fc35f88b5112222ac3b785b3086a341a34ec4370d391bfe1e990e08c8b16cc37f423f847e008e05180d30c76008c21c82af114a3672011c0230032004400f922e847f21bc06980a3123622d406980a31236190431d86330c8a08fc47680d3123e3a3a476c8df020623b248fc6d90edd246e21c907a85db3c147aa82ed1d25233607382d88fb306243ec48b3a88a21743fb95788147239c05188b3129a1afc46688dd8bea5602438c41726b11a761e992be8147028c9e4891b0c66191437c86410d9e3d32051c69d129a034c438843b08da4ec43048d3d0bda440c29d91d3014521c64a686bf2b7e209441390152032383c43888dd0e560f9c6a2891e9c1f253435f8dc7ab7e245e4139019288923e620c86c32afd0a5614a8f6d0542383a14ac295052e389a051c63b0c66006400880a32bc523d693d8285053e3e5a433d5d71ded215e42b829525e11a764a686bf087a21bc47a842108a61a7443788670c76034c00c801f07ae46dc09382fa91eb22ac2fb88e72c0d21be0698d3d0c1257ba433c63b0c661a8c00882610d3a008c00c801f245e449c47a886f060e23e23ffd0830b3a1d42353c8e710cd1a7634e852b01421ffc48d894d0d7e568ca2785932b72183234ec94d0d7e1a7435389172b66560234ec94d0d7e164c34e89172b66) (ReplayFast.packedGroup 6 0x380c01984d700723c9423e92d31e9e0b74731891304a6278c3cc87a1062a09b201cc0b70986380c26b803309060a041bd803905c63c52261c0b70cfa019c01684c31cc6207c09c92bb0ca6189c1728f4f24c63d52261c02d016e0a049698f250caa130c3cc87d51f6a44946788f4f057a50ea261c67d00ce1e84136820705ca3a4c09e80b90256476403891aa816f019c7a3864f0abe130c701881f016d130e7a3855f0dca0a046b084c31a4a1e6437387a122523d3c6758ff11eca11f42fc8f2525d624122afcf470cfa0a0424d84a7093e380c79280330986010c0538d2500d21e6474987a1040d130e7a38e63016e126c24f8f2504df142c97640b79cc6193c33e8067050235841378e03005a125c3d086250cea3a4c172813d017204a40388ed5249a02dc0474497805a193c3ae8799011a0c84892426f850209bc3cc86e71e9e11f47928113057a176c7ac426f8f424a9c6758e92806719f41408141027e398c74982c50066081c3d290210f4613b479290d319b620647a3403984de3adc01c854b0f323cf48948f650aaa07a42e1426f8cfa019c26187a30fc209bc24b8f6486f73cc4140837b23223cf42aec58d0aae2f9a1bdced50caa0a046b08f15103a46841b987a323361f5c869855d0abe33c471f837b2c4d189e313893da2a224f2820c71b1e2940d605e850121ed3e6e89890829f3308dc11a85d327613e0e006800903853bce31084d30b893a9e106916328ed3666b058d989b7317d42f98bee9b3310fca1682af05ee09c417e8d991de636e456194e3169136e621f942d055e0bdc1388db91d4e51dc202841f080e42a46cc8d9b179a3e0c3a38bd1221e361c5e74f838bfa10bc7c18853202a08b40c283a10e6253727c1d3b70a5a2f2a779c43f285a0abc17b82711b723a9ca3b8405083e0bf46cc8bc729c62b82753c43f285a0abc17b82711b72458c1068405083e101c07180d701d6031c17e8d991d4e3bcc91792329de72b0c7478b509d4f3a9c3608bcb29c62b92753cea723a22b9456e93b710be1f44ad84ea797be2b84747c6c123a13a065a88b530d8236043964db9887e0fcc19b833922c6572a6d1d0e32b95366621188ae9a5b10343e587cd202a1e1480181cf2079344e22194709a1724249c24b8d8c12413a22ec43308b922d620488b492d7059c815494f84164a024a0c4a512d524f602c946a926700fc8e34931883e527237fc4370dfd24ae1fd8d988a0b14148a549298d9234b248ac4bf245502de14080b68603082c18048fba71a2e3247bc43f1b7123ce9418da2917b35cc967426784ce4a1a43bd54f1a251006212927486671004199441188224122436c41b2965207e0198d0a8c871824903463d8cae207a31ac6052ba61cfa243c747221d09368d495d724a5092e8828610801f23cc125800e81eb03d475382e71f31092e20f95390d760004125824d1c41003e007848706260c9447b4487801e24ac18788fe801f23cc1258247001e121c31e88cd117a21b435d863501d60b646d4842310ba24cc80596288c6b21b432186350d9921b6123824b119a22f416e9011018e03ac679878d10be253a31ec877064e23fa243c63d11e5003e4798247049621b446684870846003a436c325065221b2466c427119923ce00b8915064a23ca470c1971dad121e32186350496091c16c84872a7122b601991192249224ea8a8e8f05d23a02323c28105323e5a31ec43921690d8e30087408493151c99a402183ce07cc2c5400f801e22b4206802112821f0c42e885f0fee1f449b493cb2af624f42fb893104922382010d4e31159003e1b188ad0c7a0d8c4568635001e0084323824d048e05ec37c836b08460c7ca09889290eb1d4c38f4363915a0d8c43a954091af12147e74875885e21d419288d690eb10b4215936b24a624a408f832910e90d8e1d483cd07860c7c47988fb08460d8a31ec63d230917662ec95d49d3b14fc4ad4363849a091cad783629cab180c8814e538b3255ca456c3251159366e20783c32081361e3e18d23a12a4da266bcef31cbe244e16482c71ca9243e81a83ed29cd236619794e6916f17dc88648958b461c1c390445d832e1172446c40d20b909262208249049a06e4a1948578bee259a37dc5af2b0918f645b888c85830b043be43758832563a175c5f71ca503d617582e91d39005e21e8016803b258c202401781ea18f412580170042093400e83d9265210744498913080a082c46c81bd06e9007631e88570c6a0924007824b002e191c1268895080a001400e86fb02760bdc4878d8705ce348a44ac4510c6a092432382470df63e6c6cd8f828c7b18f431a80f50d460924123961281eb1b0c07a485781ea215c44a841d0c6a092432382470df61dfc47982c71f05225622c885781ea092c1268857080a091c1248cd71129215e2288895048e092442b863d0c6a1a8a44ac6c311e51dfe44a95e881eb000407a877e9cd73db41628e6a81eb03d4367c63d0c6a092412386a3224d03d64798421083a101c45688fb01ea1e3442f872881eb190c31a8247042e1b3c779401d801e005c00e820901ea001285ac24b049a107ca9c929b08093bf62d495c6912b0a5c1408e1c911b22540b3888c913742d444d494f926653944a74ef1ab0e517477e82851de140d68419035047d22de0b08163116d58ae10285fd2c4d)) (q (ReplayFast.packedGroup 6 0xdc7a38d6300c2000c0168ef50dca3d5401c848309b61b9c7a78f5d1eb2562431086630e6e36f43a394c308a60d3485d4061807200dc7a380611e0a00b477a84d5031d018601b8f471ac61b943738f551e9e3d743568f590cbe1dd4376805b8d9a143480e4059806e1a6c7a340398072380c02c80371e8e000c792802f0fae1dcc2768f5906b2066a02cc7e10ebe000c79280391c0600bc01b8f47054a1b942f28f551d264c34798838500b619c479e848925be15540e485c50c423d7201cc0371e8e00e478280671e6219c402c80930fc21b947aa92131eba3a4c3108061091215542df409380063c9402c80391e0a01b40f78eb7012600dc7a3864d21a63d640578f1503e6116c53482011de902be03680371e8e358c8898ef50082199c10340599e7a016404980371e8e019c2ae92972081024e01b8f4701260a6477a409380723c1403680371e8e000c02082a302263c5479e845b2406569202cc0031e4a00fc02c406784a600e601b8f47051a00b477a80031e4a00dc7a38d61011e3d3c33180391e621b947aa86ad01263a4c0338e6305ae1b42033cceb00ce19cc3d487e509121eac28c851b05ce00d405881350e9e213c2cc853f03222042049c02d1dea0104875408f806e09b2032c1e925ad00de01b8ce91c0500de0018f25006e12ac03240598a963ada01bc03723de3d6201bc0b71e0a0a2c7aa8065006e3c5405b8f0500b2024c77a92cb1d6e24f490a4037816e3c1402c80031e4a00bc14780931dea02bc01b87a90eca023c0e481d703a23adc76a8149218a3d62057c0931dea000c792849b09423cc434190ec806f02dc782828f00b2000c792802f006e1f543ee91290ece3414047808d1e7a07240e88131024a3b542608f311eca15549274037806e3cc40578ed500f24332057c0371e6202dc78280031e4a00bc95a826b1d2500de0498ef5016e3c14147805900063c940178d63103a33bc8dd8ed505ca0dbc05787e70ece341401b808f011a3cf475b81c90262012c0a4817f069e0d74086812581263bd405b8f05051e016413384d3261504360388233024902be05b8f05051e46ec1b8836f19de0b9440e8ed501263bd47b28ff10aaa02bc7a7926305da34f490240af8bf201640018f25005e09046b0865108e614fc26f80af0f8e1d7c8488d050acd02be26f85f91daa091c0018f2508be358429f87c72122159c2a58eb7028e012c3a580af021a004474941478a82051c41642679e0a3d5417692bc812702dc13b403789424b22001c0931c0600dc7a3800323123c12001c379000600dc7a384cd1e7a024c70184d122ba155c2c68ed5005a3bd49658f150512099a01bc093006e380a049c00301263d1c7ac84c925a1024e1bd8e63067e126c1bc8f3100b6340c049437b9aee066a1bcc4b3067f000c9688f5885c701ec9144277805a3c12129d0b31e09044e1518112846704a41199566831f3cf4820845b1eb1000e0c78f470006024e77a86e51eaa066c33487e2806712cc1b6400380063a4c0c7809304da3d3c701802d1e0a3d1c0198f31094e016c68186e51cc63d5405c813d1c7100ce0168f051e8e00cc34882f52395024e7a3803788fa066a001c2530006132c701400384a6126c0018ef5031e3d1c14c8eb7006e01542f28d0304ee1d7c7318f4f21a6198428a8819057a024c0194277831e09b63738f4684a7000c77a818f1e8e094c70180550dce3d3c2898e631a0609b437284a700123d549148f3084a7010c13682531cc509b614c864f026a02c416288ad0dce13b48b28f4e84a7144c0cd4003831e3d1c75b80030062398c69a819b8dce3d3a001c669009e063c7a38d630006380c0cd806d040f4a4434580328337000c7018669031e3d1c7828ceb0f461db4265847d21aa20bc7a784ed1cc604d40589450800719a4027818f1e8e3adc09b82a50336075c0e58f151daa000c7828ceb0f521d947c3849b08fd000e1c8909700ee09dc8db8f3105ca19b434584a7000614747aa419b854a358c1bc8f0503364bd4798419b8336126c09b86690dce4ab47a787e31ea9066e86a86e70a123d3a0c7c18f016e3c120c7c4c90cb600b477a827d1e9e44743718f548227567478a40b7a37e3d62032d2b71e7900ee48a80338dca3d52016c0331e6200b4701803980de24547aa90cd0dca3d1a016c0331e6200b40328f25016e3d1c341811309563cf486492b51daa3a4c01d81370072398a089c0b71e8e01947928655005a01640198f31103e398c01d92b51d2502de0328f2500663cc437380b70dca3d3c17289071ea9019602c80331e620a040328f470226468c6758f551d2612cc9864113805a1e8c3d090d3092e34947da849b1cc6144c7a74065806612dc798403b85ce00cc798828100763ed47a780b700ca3d1a05bc059050212b433a87a1092d019601980651e6100ee17380591ac61e643cf87a10eca468c13685e51eaa19b424d84ab1e7a40d424885732b26143c298403980760b9c140931b0162063c3cc4033816e00e40198e03094212947928f3d28823d54371819b1e9d00ce01c849b016e19f4033828104a63c9401d8655093a3cf401991911e2a081c3d190d3067e3ed40898e631e9e0af47ac851128924092103c26d040e4a941728e931daa01a4911912284a700e424d80b70086558a01cc0b70cfa019c140824f0986) (q (ReplayFast.packedGroup 6 0x1194230865311c646ac0c2854f100620342b287658bf22552376c5eb0cda055c0b18d0d1269194e27a866d0ca6255a2b1c46508c2118c2fc851f2842158a2edc46508c2176a27ac6ed09ea164c32d46ed89ea164c13b86ed1186199c40487ed0ec91bb69a2866d12aa19b437688e309ea46ac2bd862123691bb633684f50b2616e444b8277129617fc2fe846108c61d943f490152136443428f89470dae495a27ac6ed0cda09dc4a586990b5613d2376c7450bfe09dc22f8f270c46141c23c86651eb513d622f846109e919d623284610ce919b633685ab0dd9190e929930d0c851bb637685930cd91bb613b86ed12ba1804096c5e902591d9622f846109611d7e986858c8ebb1624346836c869f109c80680db044203b41a745db8bb64bba27acf1b1e6a12dc794446789ea119c2a646ed88be118c37644b18d3212c23a5c5eb084e403406d822101da1c2e224833e84ef14bc13b46ed881e1bb2363c5eb084e403427bc385044109de13b832909ed174617a83a689f70cc41ea8cfe89ef174443482770cda16bc2cc88652bda221213bc70b09f609dc29784f70cb616642d7888519a6219233ac5db101e159227dc2770ba214bc43444f78ba21c2c13b845f08c613dc43488a90bd64e1c84593c911b6031c47491090d8e216c3fa84fa89ef1c2c22f846505da13dc2a6880710b2511433a956d11611c2e13b852f10f119de402854e8cb7117c2329141209913de2cc85af119e334c44742778a52174422f846304ee13dc4b488eb0d820bb4a9688ca89ef43fc36b85290ba2118423184f711d20bb467088c70202080c29187fd0f0a176c2fc896d19a627cc44c44f788be118c32d80cb09ee1fd442d95b68cb743fc36b87450ba2196c45493e308be118426384bb1f75196e22f846108c6338408086c10a4645d427a42778c02117c230846312a2255447186c1089213d43f787f90fea426c3c6885b210a22fc2f5938d24a6040429186d9125a048484182771269174629785290cee196c385896910f617f4194895127c61742385c52f0cee196c22f84630e1617f443f86c109ea1fe43c690850da34f8c46546538bf6081423284630b361da43294691879e557a329c80f0ca519de34886d10bfa19dc39bc42f0e6d1b463a2875d040a119423185290a5e21ec368874a8ebb1d1429483290e971c2c4a84737879e550235cc6bb210d1a4635c85290a5e1a442fe889f12d221fc4aa9395294e232a348c20508ca118c385895112d24c14348470b840a117c23284630f5a1fbc9cc46b9881e117c23186b90bfa14a44b486eda76e1b049cf46d18d821de2367c7ad20a11ae6102846508c61eb442987c28d5b1c442c645d1840a119423185d10f8a1e343aa869112d221fc84288ca8d23118423193d70a3d19de3a289548ceb1d1445f46738d8254b2336c45f08ca19a68a087c28cab17ec32a466788be11942a6465b8b6e196c2fe85fb12ed196e2c982050cab117c232846326a21f1a329c46508c2062c2b24651883a456a327c2cf1a7d1936100823c8c9316cc556428f9f5a39341478f968c6b18d47e484a11fc118d625684a71f75189e1e1890e8c4b420c56445e58f1e4da22edc46308ca1da22d4c41b0c51157e2d4908325ee21742e487f712cd15761db83bd07622a522a0c40f2071146e16a9259018914560b582d48a27180c12991028a23082446a85e68a1b27cc2d495da89a3585464444cd856a0312261c04b297d1306213822289674e8442d4497892e058c0b38a3e892f2c4c0b08a96827704ec99844018cbe1abc099400f801e3a9a1ccc00f0c690936007824c870b003ca27437b801e579a1bcc00f28e9039600780e486e3003c9d54363801e574a1a7c00f2bd50cfe00795a285fb003c17e4301801e5882176c00f2ba10b5e00788ae85ab003c4394011801e0042168c00f251d09de007840084db003c89e426b801e32aa133c00f204d094e007922e848f003c8d94241801e34ca119c00f1b41081e00788f28403003c6db41ef801e1c2a0dbc00f0601066e00781b68323003c8b1418f801e24420a3c00f21f104ce0078648804b003c012406380c64702092c67711d9044e2e99102801f1b3c007410d8b6217d4aff40178e0e000a007c10d11fe005c15e800e821b0c7c00740b78d764742057c4250ef5024e34d8f911c8a0a147bc408f8fee4022030c8f524f63da41498f7e80b3108c7af4057888e0d8a01dce950266399201cd1f30d7100de12b91e6805b051402e8006800700dc7a380031e4a00b42568e03093e00ec798402f8f62440a016c02d1e0a00dc7a386e51eaa1a2c0478f4f0d5a00bc17a86de805f00dc7a380571e7a00e425d8f310ce23d74310808f00063c940308e03005e01646b08e930bca04dc3af875d22921f5c894851b0a321dcc6a584ed0a7e14dc9668067818e050a02bc0371e8e1b947aa802d1e0a018470180671e9e1c6c78a809300aa015c7498ed507224c52049c0371e8e3d6438d8f1500c2380c0018f250a963adc0498ef50cce242a049c02f0b5e1e6a033c0370006018401c859309b600b47828f251c0600bc02c8f470d5a241c17a8e930bca1d7c3eb87731eb213b490e402d80063c9401c80371e8e358c01686e51dea3d5412380671e6212ec79e854b1d6e3d6413286670dce3d3c7ae93ab05aa0b4439b839880cf) (ReplayFast.packedGroup 6 0x2c92438c5f7102217dcac08afb0c26209441390150f0a443467d8c1b2652303a434d083163120b643482ac903f0ab443485f7103e21c4439882d0c26403c4128c67202a563c886841518a24ca46224873ab060ab2438c5f72b06586c5854869864e2d52404c5f70c26209c80c8825202a560421083d310120abc47b8101045e21961f3872a905b17dcac195811801207eac18a8e903b389417548198b6635c2408d58114fd202660787edabfa215a3e2c5af267241323d0d34b264617ac104860121fe56cc81a8771a7ba179a3acc4452c0e440c0ce82008def17ac9908221008a144e220851301724162363d37327c202e412345cd8bfa1b64088910b21724dd2156c75913861e8450e86f7132a112436385cd0416103c3b889ad0f8a0ab44f447c58f421f123b8c7ed0ee11f9e0b185508f8f170479f47a18eb2270c3b882ed135a1d1487f87a113d21b0c3f391d08f431dc43a2875913860bb44d686c70be2107c3e347718d8e28bc2fa8a2a8d8f1d644e187a1145e1dc436389ac8fdb1d644e186c785da28748d592530d8e0c7c4f447718eb2270c105820308361fb450e831f13d2112437b8995055b0c4c4fc83cf296e281c822903f14260cb431d842b0f961f3483094150efa1e1436086bd01660ab448e8771006203423f6c75913861e8451786030fda107c3a287c7a6f61f1c4fc47ed8f4228bc4f486c323a21d1487f87e79ea236f41628ef68fbb0f3c12547a18f42182cac0940713d11ec6851872a8f4326b4ac089e91456402441385a90f0a1aec67980c713ae1e841928a1c8f43421c18789f88eeb402483688268eb31e843d88759145e1f743ba936514391f763ee8a1d064a275a3eec7b10e8a1f749bd89f88fbb26b43a287b1083e18043e347598eb226b43f387b08eb31ec415e88830fba28742178759200608bc515805d2012042c0a288268fbb1f744fc87b10fd3107c8388dde8fcf403c9e58a270fc7209c360912a8fc304240a2c785203205123eeca2b0faf10d43eac1112a751f1e21e873f13ae0b9422b92211e0e09a450983d707a62654a5b8a068f6327a43e287b113d21b0c3ea8a2f0bee1f1a3ead3230e8a51f47a847c7ab0227a23d8c9e90f621f1618f8a1c8f6326b44f487b129c6281a3d8c9ad20de217480587b1145e4fbc43889948f6341bc42e87f7201228aa0a2c2770836247410b93b7028a00c495547a18bfa28aa3bacd9b140e4fd439b89948ed34d743e646f78c1240b432d8a128d1b0edcaa0465b8ece0e5e6c987cc84ef09dc2d3839689331a3424c43978cb60e5a320c6411061154e388869c8933429424c807524651196217941488c7150c37b445f865e0ec4a554277872e09dc22f844908c625fca0f9413114d118e13b855312f5117e13b88f112f617f41cb846308ca080c3d6885304ee117c3e189588aa717e41cb846308ca080c3d6905288bf0e5c20d827708be1da445393592712154a3b4c397083609dc22f8465230a538c3958157128621641ec8275100e22242a685930b5657944b2439784ee1e843b489590f4209dc21e83970b5e229c3ba903b12851dd613b87a1072e16644bf85af114e57b4478820508ca118c3ba476984ee1e841cb859912fe16bc45395ed11e2081423284630ed21f0a3b6c43b0c0e1db491d47ab881255ea3d2c0dd01de0092126c44904991e862d383968ad317ccac040e9a7e603a42f694f502d615a21d5c3ab0a811e7e0b9876327c20b540d5809503ed1e6e8468385248911862139378872f0e5c230476d870a440a1cbc3970ed91e668418667aa4a21721cbc667100a0e5a3c7c70322f51dee8a3908c8eeb420c3b4c8530ed21eb23b6c2770cce201c42c94450e4e248c360900f12e11da62fe897a8ca715140d8816f2485118613b88d308c222a42fb865288c309dc4698615104a426c929810108c2232a3b3c40f2af5118623084630bea14823b2c6110ddb364c41341a9833e06a416a46d18cee3e622b4c22307e219dc11a9427034615a412346778236045c0124675888a080411a466d848e46aa32ac11b2839194e2328463040a49ca2edcd23210515a62ee851a8ac710ec08992448a9f055c9f944f584d20e0a13bc65309ea09dc2a78563119e19d42b445638bb6194c27a827721fe56cc36b87030ac619543368675a72a170a336c65321fe1b5c2ed95b30e06158c2a788ca8cab153c32a86d08bb7153c32a82770b2615a42cb93e3118515a62a7865509ea4f8c467454f89ea09dc2a789610b56153c2ed845f08ca19dc2b445db8ca613d40b0816711464fbc49f45698ad2153c27a865321fe1b5c3fe897708c2118c29185fd0202494c47745698a9e13d432990ff0dae080c232846108c61da43fe851f12ed153e2a785990bf6080c2ed86528a9f09dc2b488e50b32153a2b4c6530b2e19b42a7c65319c20404230846323e206143b0845f08ca56cc3818569101e20142a7816102ce227c9f7893a8cdb43fcad986d70e06158c47546558e8a194a2edd5b30e06176a329c66d0ca6225c13b84610caa080c10288bf11c64fd432186fd1b59195633684f512ae09dc4a585970caa238c8d581850eca19d232ac4f50cda255c13b894b0b2e1952329c66d09ea255c32988bf0406058422f82771296165c232854f1006118c3b287ac8ca71bb427a866d12ae09dc4a5859708be)))) (q (q (ReplayFast.packedGroup 6 0x37c012495d938227bc3088825104e20c480a90190fa2257460083b72abd27062fb85f5138130064f8910b14352fbe15982de81230abc0484b9f885e4ee25bac427110a446c0b8822493df284450589ef13720444a054abd8e8e3cfa549d51f131d28be1e7951c94571c2450e833b23860d8a513c5f526e9287631686310c5e0cec88b4a1380e242b2503c6b313d30304275497fa21e27a44b8c97f0abb15744b849f9a5721d024bfc55d12fd27a688783df1e2d275e80789ac938717dc5cc49ad8c1614da4cac60b090d25fe1e7897b87862a4a4bbd21312ad25c655083c918e125b61de8bd292d30cec31c91b692cb175495049618b8e3cfa4aec7c3137525664c9855f1409255e19883a682671b2c36481329297252c0124955a97e528426d42a7854e0a3a4a8d11b0189193686f803f09b518d6222864c8abf058c2af446b8c6a11aa4a5d11b23ad251e2eb80c4928742cc986907a927f036c2e5c1ab0b95221606d88848983109c2ea854509820884076817e927b0fec9c6911a9277181c222901b220606c410049358b7647f2496d39127da22aa491c6d70e0622aa489d439298113e62d384f88b97068401244f98d821c9c42c885b10ba201c3fa87f70c1a172c2e484f9279e4f0a488c3c70d364cda487c1a102d607e2482c5bb120921161e38844920f446c2024905804a0de49fe48ff85b20b7432b932c91eb036c06285d7098123661d788d891e70054004817e91e30904a4644ff89fe14da465c5a70b5e2b0245fc3ed29550cce1e783328f8f169c3e3488581da00923f3c5af0fcd202636c937485c30ab444282e126ca0ab4194880885c30ab41708885864e0c845d842e1855a2214a0388bf05c223cc47893df083e232a478d3df0872107c93c845304160abc30491ab24a21014a83819d21d20cec31886a311e21a9c838959f17dd23ce1568315064e2f02478cb3f10d223be84a9008805f06740b5802e917f0ab419488be85a3238c16848ed8c6248e2475c04303fd23a6b08916691cb4cac95148e3884e542246dd4f505a123563d2908c91a722c419d481f8bee207a467c6f10bcd232e4659071104e402430985f7173d232e56a925d10d1231eafe9008917f32fc29b88c7197e403c45f48c7984a56042fa8cba91871a6c1e38724854f0a9ca4148b99c3622e470948bfab822cba45cc65d239122c631c863f2be122be0b880ed2b190a4605582908f43070c45e814910c10d3e2f5834e84ef07bc8da402d84ee00b2003c277000d18ae13b862a85c30b843d04899885e10b45ba487f884e1bda3d0c1b7055a226455788b110fe1e8452288af1a2e29fa457d0ff0e8a56cc36e8529115d21fe44c8ab9055a1b0443f8a45019636a442d87f527822af2458c899055a0c54547489990fe2262457c439083e24c415788b107161aa445748b19b061c4c35086f3080a22be00086e71b8922b621c841f055e476c91a48a98bfa041498348a3886606240b091c490ff06dc3d0887e9113074c76b487f855a20261938be289cb4bb43a688608683188478d4207884a1bda0dbc1b7040e353c15641b7840e0ab40db888886672a741df8a6c836f06dc170c329055906de43f82071012082c65d85f51146111446e8c25084e0abc80488270f664064202832d036e320420a86292b1e1aec65b80f31b4a0b840ab8be3049e0d020dbc1b7196e1b0439341b7888a463415784270416361402c84050c1203cc6d285ed22be562c199820105c2139c27292330d9636c403b81b686830f141a048a3855a0c5462d487f840e0ab443f888986522aba43fc207055a20241058609089246ac9c6887f11120ca465d8d1720123094413878519f6320444bd18d208a070a444c329165d21fe10388091152225c45182ad10fe2224a0b8c00912f0ab468b8897184922a659783131615229e2fa8b3e9147494c8d584490c12082c1568d79017e35cc02c88a32012209c3c28cfb06223112451cc6b192210b4a704897a4a646ac2248609041635e465d80bf1ae64024413878519f601646404207855a081c442c32717e513de37e8f3a840f202410582ad110a182427b8897148a2af42d385f5279657fc4138a9d2032081c39386c11571225e44b889f8bea2af227bc8990842494c8d58537211a17b427b4899855a504c1938ae8912f345c309961914fd22164048885112e29149298609087646ac210820b1af2451c005801b017e35ccac68f5f02fd225e20d8abd111f17d43d848858c1210ec4428d790daa14da442c2ad2826221243fc2ad060e21fa444cd171869221618a8b0a91073614978487f986a21ee8048879904e1e144f9482d882a563a404c2ad101220b45608cbf174209d464a842f047e1f2c80a8d45199920b61568329105921ce1da8d7a905b0ab4404882d0bee2abc47c8c250c26209441390150f0a32ec0828d4526860f9c3608cb7201e4d6459748718bee1ec2416c3291729207e2fa8b9e902322e409a953c90130ab44048ac104ea325440884390792207ca5b841f055e2d0c1048405065a539a40fcc3906362fca408c2ad062a31ba404c2ad103e20b42fb8871102248d4807880915721b049a181051579202643882090fb220241938bd8902317dc4088871041217dc21c846d0fb256044048c1a90e317dc438841f0c26209c80c907121062c6452293290fb2) (q (ReplayFast.packedGroup 6 0x246d64dcf830a154a483d4fd120d343e0448d0382fa3ad266ad5ff134120d641a86de999f435466782da999b1b645134c95854a0a2c7cb4a2b854a0a5c7bf40f39b4a03cc64a494b8e7e28ac3a04943a2360b62494c65f06d523c62c0896e906b0acc6e742c38586206e85381688edf079c0f280510b950bfe95c82fe870f0abc398833b0672178c20242c382d20e1c16189ad0266334c157841f0ede246c039916712ba0d14455476f870e05a416189ad02660bd49ef8cd308720abc20f86050e6254146c980df0b960ce42f188bf07ae0e8a19cc5910b1616ec4a14133a28645bc21c841f02660f5c1388cff06720cdc681876e826710e48b791430d160abc40d81330a86517c8f981ab0f31206e8b7914327be10e4157841f210e0b6c07880df0b96517c8f98263002a1e642f18a1c8f331814398859085fb450c13882fc88eb00344b442c382d20e1c21c841f0c0a0b0c994891312c605a41c382c30c1626b430292570dba4ca421c841f246a244c807942906de0abc2aa809121c611d447b838d048204cc24d950512ba4a8c40d91672532123435395bf104e40647818a3323361fcc75642c3935a18140b4838708720abc20f92350f3223c410785e3041a20d4a4680f10e62009494c8cd5026e343c16180710b2123c620f8439246a1e6415789291a8234fc6c286cb11e20b62494c3e124691e66157820b127603c46c483e08e0b0bd41d1465988721cc43868d9c8aa3107c71444ff800220d435d91d488eb48d4157841f071622b447b838d28564c3448d438782d20e1c669812b19de16ec20f860b0c0a10f429b845308ea13fc25f8eb689ff169cad34475835606840f3894b01e2374a083c10716a50e1e0b4841f070e04ac3db94590416181c21d91471c5224f46c48452870f05a420f84ff086e114c994923b0c1614dc677860524ae1c4497f855108ea359c1c383910d16164478a86de88eb3c1423a81bb0e0a03c46e984d72a02449a2a8ce3f0f32388a27fc1692476182c29b900f19de107c302843d125a114c1f08ccd1e0a154432c892911560d8c3658259224e13fc16e850f01e230048f1817b26b5196639892ff08e915463028537201e4a4c6e986a71ad624bc35182590cb215449ad4ccd9c7e333430a8825202a0c547534f158bc6470a782c4d509a61a9a77ac7110dfd3b566b3909f0d5b06b435644ff8a6e13fc28082dc946741345194eb78132027c2c4854512953a9e5a388b7176d3a4e32b94b89cc717542e9858897df472c5f74e3f8b66333271cc60524ad38a621d8cd3285238961f08452808f0f640234e23976a560c5a44bef97de1b7a70fd08315fd380e16f895d0d99377e859933b07450dce1b9919a9b7b3a4409b8e00837b465cb0881bc9b6f181c1058d3d0bde43ca6d7c50b05b936b63178262854f3cd41468efa837b53a40de428f851e0a9c71482931f111ece09987b29b4307446f14d93855e107c9c09086838b07146f18df303b637e223bc4771a4535de316926a9ac3178c45f4d35a61a585a699c2af2532029c02092d48d6310e4157841f210e257435886cc9a4b08348634d23a65e0b72682c103020e2962144c2891c3d33365309583149132ae2ea896526da161a64ac2d91216257616f866305b123d68718132917f53bc20248bb804a221406247db856223d234bd3d10e5119966918f4882d3199489d8169135a359430287db27f5199633289d70d2e57044d24697a276199445d85a70d2e3cfa45dc12b10ee3a5231ac607034e18d243cc87912cd0dde38e83770e4921de43b8d05172521de082810716dd199689d866529fe199489d81691aca26b43edcdc3055e108c6d747b388464152382c1bb0366252a332c665065244ec2c9910f12ba1a5e66691b48ccb44ec315c5a71e7d11d64b2940d0b1a162c600848d0916252c09980f108ea47b22a8d1972221153623c866510ed0d1639883448a4300dc16c44e1885610b46274473833646aa1a2c92906c505a64eb8169068a34d2204c5f509be14821a2c9d702d20d142fa84730eea10242d383c32796092c413882907da1ecc3a983430e4a0a644cd447393ae05a41a285f51342103423989b7085e169c699447382d2275c4d08cef068a17d43038cab0b76069c9e588251062426c3e8863b13fa494c08085f51ac10d164d58a05295a1e143e6923f117e4ee20b4cd77065233bc4eb816908e613842c985bb0c2a209441390150f0a1ecc6928d4507ce0fb4a568a3d07920d12270c7750bea2b3408290092a7655644128433030a181484d8d61163911ce5c98b2d1c4652b20b4cd770652275c6c9877513ae0ca46bb8d930bea33bc9e585a7104a209c414909b100a1d4c24d92530202325445d83b10e0a1c8439287030cde34f436b852526ea1a5c2e784e10c5615442a687db02d211ca6c9cb2d1af752b43c288270b4e18442e4895a9aef0ca44eb95c11621358638892571ac216326b1c5a70ccd358636b84830a4d34d64ff89a50eea286a699c24b079a272a692cb79295a2b32691c49f1e6534160818c589a0703c44a54cf1a5b20b723aec1a70c0e1d748c74cef8c1614e266dc3e51e2d33362bd91aa995705f4044942907be25c47554c95a8522c72628c17d01123ae261ccb790abe294a60dc04322c914ee305853a98030834a2a49ef808601340fb494b9296) (ReplayFast.packedGroup 6 0x10d440c85b310ae55dc7b58827194a061480c8711081133466688ad08ae3310467d8b0688131a748418c8a836715c420481b30266276c5b9c327174510260d983150266587420485719ac64422204c133130e56e4abc4387819a556a0d9c1690fce40940b481b3070e2dcc21d8607220648ec08b819b013a50a4105849b0262182c41989630bde15c42d98027247604042aa86151bf23bec78a8825292e2efc84d840896e72b1c20d8b72870f05a41c387e7884213e21c3c5a70fce06cc812849b026205a42aa860b0c0a10f46b3820b2476045c41991030336009c04e85ef070e15c477d8df9292e3ca22b8c57b0ae243dc4554d67887a181430a8827203241244968f248fcf06cc8128169086e50a471c85a70c2a1f9c41288272652426c3f8901920ba11b436b8a270202359c26a8143018e36b636093c08fcf05a4a1481b30c2a209c80c93290b0f41049db41b38b4e1f9c2fb8613104a4054113902502d206cc302843d125a3c947538a60837717dc7aa910d2b6e2c020d9c1690fce38e436b87110c0a17dc30988272032209484d8205204a36b426f8a270a3e04042418f05037606cc939853d0b0e421416a9050a10b1c4471c81691dea409a782d10f0e2238e434e8799204e17542a284210446491447982d49b5b20b49948c428fcf169c81281690fce10f421a953b020217dc3098825202a442c4139019221236b4782846d01ce359c828c4d502853c1620f8227087a114c6b3892d1e0a414282ac3e108d936b660c957714f91f9e2fb8613104a405488584352a760404116818506121c4434e843d0c0a209c4028dad08da1f9c6b3cd6705ce3bea3f3c4d50976050c2c880e70a7a30343f38a7c9b5b17dc3098825202a10d411681850e221a7488588272032089c82a843d0c0a36b47929050a0c316cc52c505da1062dfa820c41b208141568849053a106303235bc6b709d541464139019104a4054824910b2b6e2b9a77ac43d07a63bd495f904f8d1644e2824d5b71585410620a8ac8a07f55540a15039ab6e28d2813d5b71c3d409630585308d6f1adc2025021aa963cfa1b0c1cd06c103ce21380f29177446c45d4475801211d26b3cd67213d0d761ae92e88ca310dc32849218b36248280ec13305c104ee034813a89ff04c427f4d89a46a0abc21c9477083e3622801c5f7268525360f1894c912b0ef444a47f383921fca16bc42305ad3fc6216842b18993ed631d8a309f5b04cc4f24fa18b660f3c7ccc42f081e092a7cbc0c500493dfe20787dd8b661f7275bc40d04952066088881882d33adc0b48f7f1f1e3d662178f589f1f17dc30988310fa2557c1e68a60976f0c945db4f89864a29827c3c31316e105a675b81691efe3e1a5b9d58f0bea2dca7c3c325168d3dfe1898eb69ed30ac415984ea9ecb44246094eb782d23adc7aecb6f0bee184c54385b310521d4c543940517713ade0b48f470c26209480a894722163ada7a3c5f50bee2e4a4a3c30f16991ace55687d714a51386555837514ed05a627081690d66194c63248bf8dda184a359c31302d113864a381691e8e3da435988bf17fe0c7488489f710be122c3e8942909c23d9245fc5f50c262094418909b0fa222fc1ba8f5c8d6729c43598a8c9ed3251c0b48f47085a3d647b4830514f93da62fa8613104a20c484d87d1117e0c1453a87ab062229cc2458986928f05a44a38f469ecb08fcaef8c3a9ebb577c5fb4f479e8e0c4c584850d15193d66207884b8b660f3c4254f55ab6e28da7a3c5f50c26209484d88bf10621f4441390190626258cadb95df1601258eae08a368c9329c467a8a3682d33d1c4b18cb50c92185441390192212420c611816918fd251e105860b128d3d1e4b18cb5165a192479ec615083652ba4b1c96318ae0c3c5ef4ed5a1062c42736ce6d09e63e82239c0e301ae11ca45fc60724ae4f9436b88be92c717d4305874701fe184c36b89629d6f0c3c5f04963904a426c8d78a2682d3122c0b44947928e05a24a5c19b2205251e8d581b10c0e11242459429084e1d1c4a5465391de1f0a245c6070ca6122c07080d50cee066c11b448b8c0e194c0bb86d1033619dc24548bf8202289a452c42709f105de21281770439206ea218c548e0b0edc54246b38bea0dd2245d01b07f6251ca1342b989d20ae21c3c607091615fc2c285e71a7a1acc36f4339827237ca099c169103604cc9bd42c38c0a495c3888704826705a440d82c3114a05a440d82c327be334c21c82af083e18144d681332a0a45146c980df291a172c39883870a860ce232cc8bf12dd0b0e0b4881b0586169c4d686591aae4adc4b14659887255a41e982af1a8219643658dc31155335636b86e885870b0c0b4881b12b3169c20f860b12b217d4a038611104e41c466a4ead99be3fa2711cf8f05023dda40dc1690c0a206c66982c31c4633bc2dd8ed5087a169c7564e23883e388c75b4f318836563a144c2a105113ade4d8899b1a1f106c438481b9a1e206a6b3cd6724420e442c64d0f9d6e359c16181690c0a24b492b87110d1644e43cc869d0dfa13046874f159df60a2c6fc4eb79e2a05a421e86050b4e3adc792cf051d593c560b482c3083e38fa75bc6a901561a9a756cefb054e0a0449792c31ddd38fe4c294131336388e80784f913a536b620f8605125a495c388868b227209ec41a86df0d3a))) (q (ReplayFast.packedGroup 6 0x21a6adb886883df108c68f82b108860cc410591c304b2095c0f782531a7a25dc9194869960605a456646b198b60c3c5f14645a652161a307d5b71615161e30785870c8a1ac42f9859f0c22209480a81db105a27fa0edc1db0202047c67e8c388d63028c2af8c808c8b3a9c4ac45878146161c322859f0be6184441390191da9161e30780a310d2161cb058f3c8b0f167c2f98611104e107c592859f0be618444139019104a4054157841f0886161c67e810105ee1ac41388191001e0cdc0484869855a21a42f88469103d21a64b38827203221a2307c60f1f5a21aa813c25323553eb61d4844320d1183e452860e8c83167c3058640997754cc0888cba9e63182c46586418b8213da307c0a30c1e19047988f3d8be6167c30888272032176cadb89a09e63183c2cf85f30c22209484d8827203220a43c08f311dab56dc76a4f318c12110c20f9253235619542298101030a06bc1c8839503c2064469e807f17de1b5c4978a270d4e420c5e64641855a1904322cb2f0c8a3202320c6090416110c20f9253235619542298117035e0e241c8839504a606448e18d3d0dbe18b44978d2300821a9c6dc882d179d183e30786410be6167c30888272032161a320c5f30b3e18440b488272032409a307c60f103e259a307c825104e40543c286410bee16cc307910b167e33ec64848699e6221a2694c6871105334615a9024993b039c2139373043a19540b7911b1a3d2e06692817e91ef063447b427384e6246a592d01920e2420c4d04567831a1c1c2b34ab7972a1f6464e49c38876039c676958d0ba611b49c690dd22052656a338896922f1f647988b248c1f31143078b0a8c832b5467d8b8089c3047ca3495ee82d310d4afd40a389c2245c668891709c21fa455581690c82290410480a314ae17dca9e8613020220c43e8831f14f63cf40ed93ad1546370c3d58a988c83245c27087e91556182c2438ab715461904804497f8bea270a48bc91709c225fc09989950b66185441887d11a5255ec20583291f5934a6507831d182d25fe2708917132a1fa40b4860b12fe34a281cc42b085e2e2248bd03909c21fa42d98615122e308281cc7e909c205a42aa901d2072028c5c850398fd213842d98361132b1fa44ca4361aaee32620eac40d0bee10bc0ea861104960d847b54d29863e30bc60b85f508563dfa410cc2111ba32d23f4c4e110421fa4668c13314f6237455b47e989c220840b480a314ae17dc3f48ef52b0229ea3f4c4e110421fa453d8169014623e452b47e989c2208452081690146295c2fb87e891ef02041dc81e0904305a441080a313592086410813311ed31d648b8856904305a44108ef511ef138463a88f716c531d62fb8c750b6618544129015221a334446e8ca498eb16cc30a882720324ca4a229083181520860b484e118ea2b445cc95790bea209c410841d203241bc8388b6298eb13840b485f70c2620944139015221a34a46528b210c8a31d420e907111ba305a694cd63203234a48418b149a534064322906f2afa302a668cb63221a305a645cad119f62df20d9c1b315ed20866688b7c89c313844d642b7940e0adc27544e189c2181c23481688fc710ac1da8d2889c31f8c270882114a6322c0998983063a292a782c40f2b1d322e3f184e1104205a4305897f14d723dc525482189c21f8c4108133130629ac525482189c21f8c4108a4b0636292247bd44510ba1fdc46e90610c29208627087e302d23bd45188a59083e1b046d4800110b61fd491a93c11042031c47b4a6b9a5e296247bd2351b120f82410c091055e111c71c88f721c60cdc08e87e799160902270c9ad0fc61f9c41084e0905729dc18d8a6689c317dc309882720325824270482182d21f8c78287e78bee2084309882720321f9c81c48218bee05a4309882b1076209c77a90512082429cab48447231a1fc41578d89018e038c0c88821023a1b5c36e914321d247cc3cc85e31a821aec9e08a6b0dd141062fb8613104e107c82050518c26209c20f81691ac64106838882d147140e61ba9038a04b10fc8ad4f699332033c4d94f55884e039c10a86cd1e7b109c15780e712b9233615788cc856f0adc17c4da3823204740124d2da03258220edc43f0412109c15780e71b45075620681db1a5a50fc3c181d52b55076e802840d1a5a076ca1f4f2587c654ac78b4f058c1625fe3a384470c0a0abc15e81311aca25fc9fd8423231a370c4ae825903220b6c77b80532532195c3308e051e923c9c14b84ad21cd21ae43583c522fd3bd61578db70ccd3a9e99482af0ccd36de0738d889acf16cc79e4d6387a655a23f1c7e32af1322e0c8895c903348ec21e8605220606c433b841f08e638a412b82d91a463da43168bef1b6d1f562d295fe8ccf108407388cd2a1e5632204c667288906ce67d8c0a82d326b40d9816908122a2c63285f52af22094413901520321f546268819221a2dc240cc43d0c0a440c91d81b10cee406484188dd18822ff4245825729e62c1a3eac7111c72420c77a8c40881306cc0b484090faa295c55b9009104e48ec21d8607220606c433b90192106237454c8a7b0916095ca798a408fab05a40d984090faa20642d985f5087618444148753104e40643d88727080e114c37383a90e4920661878b508fab2e642af94131916122c59c4409886a10243ea8ab68813) (q (ReplayFast.packedGroup 6 0x20a441887810fa2076c2cf95df143223dc5ef41db9932283c1918bd68327190420e843d0c16028c0d981b70b3e01640dd81db0c12078492991ab0a764e342e08d731f06004424d925b23ce563445e82cf05a60dac77795031e6e45b4ad481931e35078630580a3036606dc0dd805903c235ac41487810b3e0e0c4d488f715c90e0e0d9860b014651340db41e19ad6209c80c87850b3e17cc5908a0f283633cc6d48c17018e1aec8438c4d061a2f5a0edc60b014606cc0db8059037607842cf85f32aee076a0f0c3610b3e25620edc36117121c1c1de9057102a4f1a0d9c64100b206ec05181b303c20e0c0ed84490c12161c8d592532c164e346b98f8324b615ae4ca82ba8707329c9a08cb683c306cc32080590376028c305860f0b6617044bf8d6b104e40640f0818d1d9607046b98f830c12494c234824d0cee053c35c41e1a88a305a0d9c0590376028c0f081b3070635ac414875311290e0e0dd805903c2028c32081b303b635ac41390190f0a167c2f98c991642537c1e78eb71fe2221c39e8c1683b7167c2f981db081e40e43ee41b3994e2cec65b85b3077a10ac0d98eb683c304c402c81bb014625fc5be860908d2494c8d58101030a2f2c1de81bb00b2167c5e58d6b10521d4c3c08825101a1eec2f981e103be00ac38383830ad6548433e84a7052645245de86d928692f2e626830f17ad2df605181bb00b225fc6b588272032167c5be9577209a2b425becd6b104e40643c28b89164236a40b48cf30d763134063908718ea305a4bfcca70b6655dc5cd860908d2319c1878bea92b32e245079409020a32923e7c7071f351ae6224820b084256342028455857649a422a4361831a062c5c441db86c22e4202cc05903b619044d68177a356195492981af05aa05dc33b41db83b606ec4bf86b9117e2e4235cc1bb12fe028c0ed86b92bf60f9c3d846b99f4232da0edc05903b615c622183d308d9076e05181bb00b21f3c4ac81db12422df20edcd6b104e4064412901500b206ec85885710d72076c65a94d714311f3e4ac8cb717363234217823f0f9e1fdc7534959979635ac4139019104a40544ac95fb02d233f41f381010e5a176c69b82fd18812f2e5cd87ed191925662ed8b7c90f70c9457241b38bea331a02cc1bb014606cc02c8d6b104a209c80a901910f62cac8588ad1041638fca22831315ee4114583487b814606ec0d9944d00b11ae6a228c208ae342c40b48c5680b3182c65b8b3b03aa2e6ca5b8c8d041632dc18f8c31208a01641598958836706ec051887b1ad6209c4029019036615c49fb944515ee2e540ab902a8ae3028c0dd887b1ad6209c80c87851c7e33ec6798da9018e1aec69b90870ae20c3c5e541b3814606ec43d81b3289a2b440b48d63160d06ce05181bb10f635ac41390190f0a322cafd816907ce15c476a8217018e511439686b903653b560dd8e3e90f72cec43d8cc69d4f40246634e3f8bb62c526b6c421269d35ae2f995e2957b17cc2168f7e8b0f109c0738586837706ec22580a30c16169c2e08abc97630c945d84bc1864a2f0239ec44904161cf26b3c60908924222666cd7919770ac402c8d72972b107c0f783d324e106ee5ca81ba9873028c1704be38102503a5cac13113591dde1f38776956f0c6c5f14995a5c211524b3c62f21311f1e0c6818b13711ac630587c6837706ec051860b0da6169c2e086c11e6d191614b8f768b0f46ac9298f83028e08720ddc5870c8206ec051864505c2282c2cf95771376082c224860923564e346b988971af1191632284490416028c358873d855e047c4ca92328d63028c2d986b10be618444148753112a31241878bd28c8b028c0e08ab70b3e0f8c3228b8517a6062c1e88ec68c8b55dc0c68b4d07720f8c76341bb8846028c305843d0376082430782ad0b3e1914304925326e646ac9c685c11ae6004444b925b043a20cc1678efb1dde0a0471f4645855a167c2f98611104a4054104843d0846182c3228f71055e55a469f8d411ad60b62322c59f0be61844414875302d226e438383bd24be5482307c43d0846028c30580e708da08742d385c106b63cea0ddc60b037614da22ac84d1a7906ee21e84230146183c2f9859f0c2220944138829213640643c081bb04161824b05883324a646ac229938d020206141d48cf703c2470c03f84550d4e56dc56d8ccd15cd1156304892f239e57c20ddc60f014607040dd95690b3e17cc30888290f02209c80c860b08aa0634abb896688ab167c2f98611104e406432295fb07ce4eda0ddc0a30382183c2cf85f30c2220a43c08827203210f421181bb0c8a06345ca84550752078439e904905163b725cac60f0b3e17cc3088827203206ec322818d0146070441487810c16259c82483b903c23b7c1528ef31dc1259e1d481e120923b2c152853109a63b32322d5b71595183e051860f2c161912307c0a312ce16cc30a8825104e426c80c860f172a56dc59f4b95a4a604046664967814619163228d6715a9245e1878bc68c83028c3208f308377167c2f98611104e4064412901502d206ea322c5f7122d161e30585870c8a21a68228d651ac61d1a322c5870146191443484ef12cd2c964f8830f139d259e1568c5b193a2e54ab08cba90d319142c380a30d62167c2f98611104e406419884230886182c434820b2386256648087471ad9) (ReplayFast.packedGroup 6 0x46ac7c1856b049a479ca394177a0821f049298117089218249c68176a083122c3b6d41306121db281ec60b01461d1c7b347c1a8261f02666cb2d11ba2bca3e0c30915e513d638383bb09ea1f043914cbb8a7e159a186ccbb0c121124105830d02663332186c7b7061a40f41848ff0861b0c347d0503d8612261a7f8d41313393eb649791e89f43169c30a8827203210248268ad88f6f107430484490416494c23091ab271a359c3db8651038532ee3048449041646ac6bc8cbb06313e6e224820b01fe46d495c86870566220a65dc13319753e4ea228a769ecb4a5470d4bb7ab02308a4edd58117511fa67b28c988edb0c3c56c4649a88a261a230c7e905a717b4922876d0445046e08d8313064a2ed20f7c3b71ca5068e2308ced11c605ac2eb81a28237276c18981ef05a6046c3478b01076e57b492991ab16162c2408081850be61674383860d104a20a4a1a8753299d0b4e16980590ca62a320f7c2d303de1a3caf6864910621f4431d8bb68c934da48048c6a83df084405180590dda2a3c54588fd104e20a441887850ea61f4432490050c76108c0ab8a8503de49c41d4912f14c124de354893685a70b4c22587dd8c162df2169c0af05a628dc20787dd161617cc3d847dd881e25dc580842b0fba17d458446ed8b66167454742d385a6169c3768f7085a725dc225860b0e8e46d438194130b4e0b4c9ec4a07a5fe281c9844f89a13658127bfc8dd14e13dc630888fd0bea31aa7b3c0eb084646d407f868717dd05de0bb82670c1211249c691ab1f06479c92984252a6a15ac823489f8be6227a4bbc44927ca38e438881b912ed046e81893e101c2035408d49f7865227b24edc9db0266361c17049db86520c4c4ed88dd13ed3cf680e89dc9ca71c1c7294f318b3a0b82770c20b1dc13bcea2c91709dc311243048ccd999a46aa76fcbf51dbb23746214ed5863e303275bc1571b491c063808ea7808a00fc0a1456b841633dc2b58404871310ec1058389072a114420292e11a793a5e81487c11af924ae49582f88a2f460428b4e3fa106059c83f429385263a5a0cfc19f29b138762f68cec9c2338747088f7b05263d9a715c00d0012071a70ece2b050e0a7c70e4e2b9f260a147244e159e6e37f40ec8eb29b933abc75481d31bc502760058dc8812f027404b80249a8705248aa4d3181c6350a67ac97f18ba0c3c5f2471580063abc38a8eb084d7072467a423783f207d405085be82ab01dc0fe411b848e17542e99103046e0fe408d867704d6055268ad48103e9341619990c0873b0fcc1ce4317862e0c145e1475ba3024a2c0a146ff97a20cbc5ed436587a60cc41b286a3237a1a0437f43e987d21d6a37dc189077a1bea67ac5a3119521ce21588728a2f33649e985168f7325ac3dc886c998f0f0c6984c8d880a0bc41d34c8ba3ca0e9a0c1ce1503065442618c3ff066a474a60bc4df18d92afe2708b7c91770abc68546d187aa2afa270c2af09c1068e07386770da2068c45d4beb855e085416c94c50285202640490b729c92f2e38383bb032e385484784f4977b4d249c4896a89c318cc22284e096fb1d1c55d4ac1812a009255fc33125f92aee304844929952aae08888089483110c87092bf209e1d0a4cac16d02ea0092231c36308c525fe19283131785091629f859912b5090e12182450ef925ee20e83e187c202b24accd05151a0414526494b9462065c51d49298836106451a48f7882a106c51c46cf8a7e1b3a470c257004922562fc87c321264ef2443c5f9280120ae29f93c490330c4c1848a76902b1d0439f92ff0d0e4ae4389856f285d1e26303894a8e7b25ec1d990ce8e0b53c4aaf46b9aa0a456229dc53b09211a562128d0d02de0b54111467da2de5234a828d928c1f1b140678cf50f124f022c3c0031e761c547a2453ba75e0cca291c32914cd0e0e71689731c550cce34490b305f50b4e3828a8683270b4c0c98a81063629ba0c9c2d30326265c1938a6e83270ccc0c982d31dea2a441878a6e86670b4c55d86c10326291ca538997000256dc42c87b510a6426c8e880c708360e0c548833314ba494c40c8abf02022b042fc88088667106c36091d1018e56dc42c87b500020ccc1c1c43d083e114c1d482af0122362416c832d245a2a7a199ca910b9a2afa169c19326ca1b4c16987451a2a29ea169c19326ca1b4c3a28d5c8453348c1ff892883c31a5434c848883b7070447041938326076c1928a6e83b7064c0ed822906660e0c0f093871482366c54c82d3084641c416b87cd0752557a1c1ca57268e0b4a199c1e1270e290455182c3881e50c4abd42298326076c1c1822905864d1c1928a488453076c114831f064a297a114c22905870c4c7c44229885e103c36093b70002214c42f8325208a40543e8844d075236640808229045e06142fd82c306650e0e0c981db081e4edc42f87d106260e0c291957b1509148e9a38a5129520ecc5244383864a217c3e8955f076e2992169c3131515078618f8a7a83b70ca40d9c3251309064e5588aab0d82064c51e95b7294e214c42d898f21361fd441d81b314a611249a39059150e040455686d909be4e743748523093e14bc55441b39556106cadb885d201640f442d87f510a61b041018aad0bfa137cae1939c8327064c9c3882a8327263c1938a6680b306ec0d981930c16028c0db80591ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11de1898946868b242405780a2836f0c4c1848b5e800f046c0878b6b0bee001cb0d8afe800f043c08d8b6b036e11dc1a28007083e49e461d843301ce34240a184f5820254ea23bc10f02362dac2fb88bf18790d160878ede836f043c0db8bf5203a11dc57f8fbd068911de087900f09de31020dbc10f1db906a62d2897882ef0cc4212817327c206a468a410f800e467408d8007021e06dc2d385f70c22209c80c87c3209a2c0a0aec0b10289043e08781b70bee242445f8176821f06dc0ae84770bee184441393f7021e2c0a0aec1b702ba11de2ce8473a03a0c620aec5f70c22209c80c87c30e4e0574360900f18ad06de0db84732b822b1a239c42502e657dc27c8b70836f2dbc19489b482b326540ff410f8652267a085c40b0495001e0ac8a830b661904276847302362dac49381b7188a062c42b8c752812209c41487850f0211dc09893c915fe310c48e8cf3021e042c003447782b22a0c08d8b6b031616cc4f68be3176906de0ac8a830c8211cc08d8b6b0bee155463a8bf5203a4f2443c8afe82bb1d44a228bf882b3046c2398159036e05742d38a37023629342fb957482bb10749e484f9151505660db805908ee4f2427a400782b20574003876a89eb17dc2d995770c22209c27a93f70f620f9cafd8f6b1b9e2c2a27ad413160111de9e49413158d06de0db8059187213bc54541b7836e11dc099901d0dda17cc27a9575146d13d627a81b708ee04cc376901d0316215c41388290f024fdc4cf8be315b513d60db8477203a17cc09986ed2aea2b1a23bc4f50bee19442d98857104e4fdc23b41b7836e04cc80e8da50dda17cc0ab8611104e20143c541b789ea17dc0db8651ab0229c20dbc5b309ea17dc30595770c221db441290150ca206dc42083e710e1194610486511c7249a4846476d98ea2fda27aca4d11662d6224cce0f2bb911ce08d860b0e8e3d742398f8f149911ce7ac840f079e4d043d8954116da443c2f9889882ef2dbc2fb817683bf0c7c5764177aa361ec208dc1df2356046c0bb8473187a334c62290d718761c1c0c2859d188617d43068825101a4ef2239ce070fb90d162ce88551885077e0bb811b08e6077c541876d02ee046c23981df150630f49e4941315fd077e0ef80a300b22a2c2778a8e83bf13d421d841d015e46ac0c28499068a4ca422983a903be2984547889f150a1bb43db41df8dda1fec7b888290f0205840ef47fb96122b6c5858b010bea1ede34d87070c1a1c8e9da872289331264530831b14e11266057849889eb2a1c0579413160511ce0bb8473150613d43b6c1bb188113d60bb8473150616ccabc8409104e2fd480c900f209a387a239c47302ee13d43db896289eb016420e860b09ea06dc2f9859f0f6e1db46b58825104e2034402944d0a7e1e2c2b38157172a2c023b6c60b036e167ca26847689eb04cc16984998b66143423bc40915d911ce0bb811b13e230f454385b309320b842f984731606506c7708bf888e7126417085f3150e11dcabc8827100a11ca24cca870b6604cc2048bf888ef2a1c0dd8c5688e716cc3d8878b1d6e546a0bbc11b0c1605dc23984490c121264af690d724a646ac9c6830d022e0674123809b09ea1fec3b6841f0322114c2b5853103d6136c02784768edb494c08095ed122e17d41848c0b0eda303a3fdd1ab030a494c08090d72bda1fea27ac49908e646ac92981850202435caf681770a5613d436c85f511a61674306830f104a3e245e448d3861e2f3a27acc77192232145e6859d0d3213d23fdcc8118e231fc2f9859d0e0e1b64b01449982ee494c08084990146190454d889f153a2a643b6c6d9144e16743fd449982ee12641878a62893305dc24c847327921db42a8877b0c1605f42e08efc8edb05dc23984990eda234a48bc30918191db69e4876c91a70c24539449982ee046c48b447382ee12644b38133062a0ab44e590d7235627f40c2859d08e5052e86b91ab033a1124304938d24a6082c6b39459080a241c469402f8c12112410588e3084e00bc816938d28b624f4483821d080a34f497f814a92cf05dc18a830913b920ce2f98aef0b3a25e23e0c321180d1bd637a833a8df3032c0648c0a893305dc24c86f9062a262c4d0944d20391dee1878adc8df304cc17086f9201e13bc54c46f9a01e190224cc177093215a64ee88dd140912660bb84990ad205dc184941315dd1b7ea0b8c7e8ad3046c0bb86df152a29cc21084610ad20b8236fc609089205dc320877b02ee046c4598c0689330c1c5394371887611b20bbc44902ee40ec3ee430d8932495469e42e9a4a618242248d4725c2401c69e41778c12112408d820b061a46ac9c6817708460d141b8932908a633dc8e182e88ad7182422491cf1f5a34f2174c8330c16169c2e08efb05d23ce436f95451e7511ce34d84f486e305dc1a284230c161d1c7cd43458846494c08b91ab0c12112424580a312ee3d9c239903d0f1220cc12b84531a620b641d486cb07fe0d148e48d3d25fe0dc42b5860b0df20dac6a1803f0a56169c2e38e2d1c1629a22b5cd3101461b2c1b8825708460b641ff81850c161be41b581571a8600fc29585a70b8e38b4705945315c505de0bb8309061e297a15dc309146905de929811723561824105904102ee10742b5833107a61944129948f1482259c15d456ba4a6045c2248609271a) (ReplayFast.packedGroup 6 0x464223918d00b2108c0138d6501220a2480e813303823b5c0c58f248513108c15780eb01b20bac16f895d054a009206fc119067a0654223918d00b20abc013860b2ad203cc6c480eb01e2037c80e8133004a167c0e0929902f61704a9441bb8ca22d7a0d4c5f516c904660138119014601640d485f326d2209c80c828903760c7cb048a7a8513046402c802703524da441390190512209480a8d1d26522a8c8848a748513295c8848a4a8353016405185a5157229fc2fb83748233169c0d481190c16258208cc52b0511036615a811909ce036406242a5823a30c20d4c5a70c1606a4994874683530a242bb80af0c1617040138615104e406420482a7054a18b40d442a5a37a3cd414c82a51dde0fbc6fc42a79df60a9c78a828109c63bba204cdb9081221e45194577804e0a24057833d032a182c3a3932906e606a6305852b0d52171c0d48f35054e0a949628df8835310242bb85f70c22209c80c81a88aef504c52443738dba1c3445542a3a28a51ea144c33d032a1d5c22386b1235a181488786dd0e7e56d431586b10aaa009c2bb857b1e663b5c677849b07c63c5c1518e952a0a363c9428f0705120dca3abc5a7004e182c3a393290eae0c9c3fd831b1131218e192831b13c11d5e0138615104a209c80a90190eae17dc4318871045e10cca228ba690e304144598bae854721c415082a31c0a13647a44871a24204dcab84863930a273488689b08eaf51145a246478c8e1d5a40cc325063629da1c1ce2d070625cc4a088c88c0f4b9c30347e1a17e483a3b9c2a1054a3c3a35fc44528d208d2359ca2b1a9119e62048db90836506410b4649808254c2322cc9527b507360e68da08c0f01341b545798c8a390a2b8c60b0ae10496222820b0af203fa013c125004e15543584579a36a0bcc36e8882824b049419e819524a6047c4d642339f0646aa092c60b0e8e46ac19e819524a6047c19e819524a6048c11980270aaa4ca4a81812485df1c0c9ec4125804e15549948f83067a06540918121083a1114105860b0b82169c6fc8db1112e0bcc177838f1e723bec72d81250ae3126c29c45538c12508a204cae711ba2b62013c33d032a582c170901d004e107423085a70c2a209c80c889d0aa60c9c2044553a88a3fc2263c2f52496363a204c5a70c2a209c80c8785146627cc2048ad885d70abc21191dc804f009c19e960b0329009e19e819505c2182c051893b004e111427687470b4e181c88190211e7e000c2bc8f330cf214e426984c7093613547a48f271c0a1dcc8d38d4a844b167408441b792b226220cac007003206dc11282eb023606542b88553086a0f4c198841d0b4e3dac0c295dd0d3a511ca48926e8aa71acc2b341958be64da44128827202a154c35f84350c92454c1168d27057a218c4c081950fc11afe9fb8a308c93209441390152032454c324455387a60cc420e85f30b4e4da44128827202a20142a98435045a06143c5869d02ae511a2a9c5530acd0bae1758225036e107400c8007023620642b384350b4e1afc7b5819709f22a8a40cc225036e0064003811b27921acc21a86be8bcb179468e46bf8b4e4da47b5882727ee252a359d3c90be6586c518456789de295a175c2250032001c08d82eb062a260a175c5e51a3a0bac4c645538be61674ac086151496209c6d288051055089600c81b7000e046c0b480590b3e10746b588271052201480c8753288a154c1e993f7044a159ca028ac28acf36940ab9332844b0cc4562878b041217b40ab82251ebd154e6b58825101a01642a9859f0be614fca2685671595154e2f9859f1ad620944068827203251148078cbb16b9089611290470c7e499a0dbc019000e046c0db855306261aca2a9cabd0aa605a4a268acc8b53294c68e8aa08aa7403c02c41b78032001c08d81b7103106ee3058a77288a21743fb86bf0c2106de0b481b68033001c08d80190aa6245c8ce88710bee107446084ed03761b042d484f91489230643887810fae407409888d3118225d408448d391a62cfa48bc11b000e154c43887d7061230d2469d3c905c1230630588ca90e30c3c5aa4553803246742a947afab0226722a9c0190f5e21c42a98006835306a444ec9290e5506a62fb957710f22bc40d48b1e8aa7028c9e48131118204442d384351ed606142a988d32aee290c44e810891a725240848b22916717dc4bc4871800e04cc4384899930e55dc4ef4871ab061f5c4c98c7513cd1ebe00c919d0f5d215e04d8ac0908324b48ef47fb93661f764e095808f6f10245b247af8032001c08d87af0f6e0c3c52447b7a826028c9e4830f15851ebe0998309061e2d12166c85310b61df43d7832d22ae0b323c0c05915711db6ac089e08ea318ec27d8b8a8ddb17dc3b2465188323d1c3d845a580b2296a239d4451589051607582dc821310d42fb8f6b1ae2184402e8109104e40640a2434580b22aba00cc007068a046c23980190626169c2d246418fae2cb22d2c007086a17dc09884770b4a3dac6b8861100ba0424413901912a6051683781448b4b2cb423bd41122150d1608d8477000d006600c8345015e242402c8aaf061629b200cc47700320c4c2fb958118490066189860b0e8e17dc2d2876327c21e7c16a85930b7602543088e05104e4064a8c86a90031169621a85f70b4e35c43088111104e40647c98c751845)) (q (ReplayFast.packedGroup 6 0x582c08d95ed0689138e2ce84e28a4b0e1c8d5818524a6040408d90d70b2a14e429284e3164514e686b84e3164114962ca84df0c1a209484d880d0a4a492441e45338be60174aff883289cf0ec46be44e387621f3a1a2c387210621743fb852b068911ce2ca8e26882f0cbc1d887b888130cbc3dc43878be6229a0efc31303bd0d1630691010b2a2cd2153d60b023508de383939a837713ac85e412589f22d8a088d1312889017619e805d003217cc08d810f004e049408881bb046e102421683052a7e05741a24237a33a009a0ddd5811589044619e805d003216740dd8111067a01740878435024a00642f980270c223dac4138197203208dc0b993f302ba1f0c3f44237846e0c1466642378f862bca0ddc33d00ba00642aa8f31067a01740878019022217cc8ca8d870ed9044619e805d00321674088833d004e01740878435003217cc2aa860b0c223dac4138185100a20ac0dd4111867a017400c81110aaa3cc2088c33d004e0f6402e810f086a049400c85f31ae246547b581110f5e065c0b982a708e62842092c33d00ba006408d81250b4e08442f98386824b0cf402e810f086a00642f985a71ae2044409286ed176d049619e805d003215542d39369104e1e1408784351ed6061409280270c1656ec0ddc3d9046d049619e805d024a00620bbcfbd26d104962aa8f311f7a23f208cc59d2329042e58e85e5165d0176013805d023205740b993f302ee112c0dd81250c161d1c3698f51082e169c5b3952b064a042a20bc79f0b761aa4205c6e71e910d16a979540854f07fc0fa85932ab906ee2d386ed02ef009c02e81730c1605dc08c93df27e61d1c369882103531b147a84177804e01740b9842502324f7c9f984f9184105761ea817680bb06ec02e812503520494b0d8ac480bb17dc0dd802700ba4f7c45f8af280bb06ec15383450b4e10bc20d85f7040a1844a058f6b104e01743c2874902ba085a1a2c5a70bee06ec0138611104e40649ef840a8377049447c81bb0832223c56941bb804e049447c93df068a06ea1c3c611212a0e1a1a2c417004e1cac3d8885f0be6207c2fa87d10ea10a9e098811884972b1420d81a90f6106662fa8ad28233169c1258199024a04641538345004e05cc941958d29161b4c01e961d014e135479b42a782320a9c2fb8611104e17dc9fb87ae868b1db42fb89ba8233046415385f70c22209c80c824b068a2eda239c173084a0cc41ea94808817413457942a7849604941538027024a4f7c204d58116bd0e1e82684728497092c2fb88be8497112c12542f3870e3d8c5b1425b97522b84a0b8be08333169c12d802703320f641d482f284b7009c0cc83d904970494a8b410b8be6042c125845d17a5092e2f9842f1ed6092c0cb825a82172d345a28b4b0856042a1b4c1052a750bce2fb8611104e40641798bb70eda0d164328d0685e717dc7cc42a78bea1eda12dc40b174d071e1989179034e26520ccc02704b607fc0b9817502da07f409282f3083a0a9c7d08447033218141b981ab236e22e20ccc1c7033201dc7b242f3804e096c0ff81730c161d1c7028f1705423e82153c365004e13ec1989179034e265493892fb06ce096caa290a509b633ba12dc25b023310e408c425b8b26049430587471c0a3c5ca8b82a10bee276ca05813703f70c7c4e341a7841e33420ccd1831c2601dc0e391b7001a4a7a092d60b24a6182c153917b004e04940cc8d690c121114a838121132a096c0d38409068a00f4021875d03f6426432f91ed0a65096e15381251ad2009c09089950c1645ec30484452a0e096c6c183ef06d2224437584e684b7435c013419983d246aa092c2a7004e182c0cc84252bda494c3a381248333494c09180270242265429c860b054e45ec12d84e3088a089c105874712020bcc69f8571239e1aa42aa81a70936169c0cc4571854e182c48080270e8e45ec12d84e303921acc6af860b0e8e0b846c185952102390c2b88fef0cf21e747bb4539804e096c929812102460562271c331034a0f548bc923303fe04844ca425b804e435c30582a722f6009c92981230242265430484452432096c1b488910dd6138c273d2510e25138e30585bb0a71096e30582a722f61824222825b1b06472430582a704b60b842f9802724a6131c30484452432164c3a3828f0eca276a12dc0270c160a9c8bd84090e12096c12089008333390c7728ec11eee15e40cc44098ec618d20fdc17503f60d147b08368868b16ec04f81fa856b0c6c4e742a7888a046681d802782320cf40ca860b10d2009a152c3b30e09009e08c833d032a03cc06f82af088e0a24051889f004e3d5431b86db1b39009e15a82a701be009c3098825106240543e885a9054a34741928a64856b028c15380df068a0c9453642a7823203cc19e81951b6e037c21180270512028c44f8613104a209c80a9019054e159c68e8a3b2b6e2a8a153d07114890a967da8a5081e726b408c833d032a03cc152904522763592152c0df0232407401380f30266070480782a51dae4da44a5911f104a40542d488111e490a9689d80f38232407406f8423067a06541578027087255a46b1937b01e63624a4693690e6220944138003202a0a9468e907114750a963838a5081bf046419e81950c1621a406f4289888e463421180eb051251dc04840df867a065430580df0e8e) (q (ReplayFast.packedGroup 6 0x296a0ccd60b004201640cc80a3113e13b4416847489df176c54744ed80420164051889f0ffd06660ca811b149d00860108d0f01d2066427693df09c2008427795bd16fd13be074819909da138491a83a90dbe13bc01044ed81d20664270802109da3d1cb0d44ed89da03a40cc84e10042103428f8423021a14e4a78863a8a73194c5c544f5864a2d520ccc19909da001c07485b109ea10f481d81248a3f223c5bf44f589da001c07485b10a72251a277c7752b9a2e2a276cd7b0041138e1ee81fe88e7091c08a42578e62162a0cccd0f004105de0758530824b0c3c5a4410f8ed24ee2086c3d505ad008608780e9083e182c0108d092792039c484821d115e050c0b58531087a11b40f88d0b223601d44aa8d2311fe525416e4021804203a408786df021a2c041878ade821b04340bb810f024a420c271885321360c3c12b85f715562b9a092c17707620cbc08684ed067a0084074810f0dbe107c70f841509c61b04429885910b62c2c34b87531076334c092824f158e2c14102843301422b6c496877d0efe0aa4472410d82ee03a408786df021a06640bb80e9021e107c1978431082a420c271885310b21ed49e6824f061e2b9412b80eb040a527c16c42579586334c574419982ee0084074810f0dbe2c0458390830762216429587532aca208c58241778042001c087843d20761dea010c0e9021e1b7c20f82af246a22ec21c83a90042095c0bb8b230d8211cc00093ea82ef095c010819901d2043c20f86df246a0ea445d82af065e05dc239843915ce2cfc84186c10d360dcc42d8d9d10763352239c41521061b0434b885b049e1fd4b0082d884af0084074810f0dbe22ec12b810d96422c8c086852b163d095e010819901d2043c45d843304ae231c59c4257883e4f7c07584f517d50666074810f083e1b7c91a83a9117613849ef8acb15862b4c20a908309c604349c9885915aa2b3c0ab87b506e6181405085bb03ee53b431a90e911890086074810f083e1b7c91a937b075210e445d84e127be0abc5648b0f15ba2c5c2fb869b03322c5436084df000210140a9825716320dcc3028d9d0c6a1b5c39886e9004220dc41c883f21361fc43fb851f273a2154241846f0b26136c2ca42578b3a1c1c3918854833322ec36f93df161e48d42708ac9075210e420f937b055e03ac84394770a562fac16c8d93080a2c4c3548d3502025314a50800d065a054c12b83830f7a53f448d81eb16321cd42c8410f81d2043c0d180e7121222ec213821d201e055c0cc84ef0bee15e4416847289df2de45c88f471059066608780e901ce403c0cc860b2a7a040438e4199821e03a480788bb03463e1c45280e8821f043c0cc88c7165906660878199159a17dc0748b110c822cac30988270fe2563c36083e72a7604043a484ef00311d2621182af275a00045968dc32782031c4ae4641962203a41448641000d0666074860b157d043e0878d9b021e06643058b7d06262b1a0ccc0e909c2231c569410f821e06642fb8f048333066439fc32515b9066629c80e9051221ea087c0e90b622b240cc8313021d0666074840f05122b440cc958e88e717dc30584730faa32dc65685bb0e8e1bf42d38ff282ef17dc2ce817720511c7e06b82af05d61d8c0c885cb012a3824808471dac1a050a0e3c3d5038d1c262098e3e8deb10fc91846ed8bf258121b2c41d06c9146e009851a898f131c9f3447581461e02230c42108c1118e318846284af095c23a415d92120572175c0e305d51a3e210916085a7108416946338c661a3a36fc41f24f119360038c4681bf072406f4195867a065200cc33d0031054e0a986f4821f0cf408740598392016231ac44712251846326817e8b93174c655451b8036146a2d8c4e1023512c624284b0868b04fc963424bac3e3d3a092c5b10c6903a62d380e90bee57fc6e380e90bee049402e89dd27961ec4412882707ce405480c8d4520a50496092824b1b8e169c30893c90842420c27c885912222eb2125c1250c224f242108dc700ba13e4605412581d2371c09280e90bee17d2092c5f700ba586c57740e981d2371c02e8b5b0c22092c21085a7068a0492125c0e91b8e092a1a2d5ff0bda17241a282208c5718ac5bd46b18d620b2473446b192fa3dca33ccd250301194627c8b508c6b1a6438e89230dd118aea718ace8c23017430586fd0e8e3d6a306c3b11d2d17d6afe86128b8f23745bf45a9830207d22d2c329133916562d88b128af3001c3eb8c7e8aef17dc30945718d523cd229cc313000d0e9e22183a6889b0604106921e834b0694a5143878be61ffc4d04177a6e21efa074d5ed01d205dc1c382e082ef182c074817723560674929867702e21124304938d05aa56345be43878b2a17ccaff811a81d3182c0bb80e92c1614da074d1ab033a1124304938d2bda082c07485ed11b637343d285e721161bc48bd434582ae4bda12dc5db05c105de1a2817704b611346bd8386889b096c1a28329081a14e4a5687870f0a1ed43e683c3089a0fb4436453980ba14ce18f89dc84b705dc669805d0a662c441a289a50b4e096a299c34506520c7c4ce4177868a14cc0bb82e08a670d142d3853305c1149619289ca870f017466989ff0dbe301a12dcb2d201220a43a988c304b50dd61e3871e868b582c08d94e32bda582c1c383450a4a2bec1ba8b3a868b) (ReplayFast.packedGroup 6 0x3ce02e8027004204cc7de810a81d32e4456694a71375037e21183d5034e071c198927122f2238202cc01900ba023c0138021203a17cc0038209201e41143098825202a01645c88b932b1e137c1f5888680b334745058c9919360414360900280330064079808f01d2008408c918708c2016476a900911ba20c43f18c0480b3001c00c80f300b203a408c802108c2037c08f93e5044a05a46b540df85760c7c06f411981d2001c00c8119088e047c91982af05ee01dca2f811f07220c946cc411981d2008407980590032046408d850d1591046e0ea873e823328e4ade8a9a81d3006419480f30a49016600380f300b2066470e80e92c160aea074c0f3011e01640cc80211c3a461c2308019085e212a02cc0e900b20062074d01d201e00642f980f3081e563c1948a0281bf29cc0ea8aee80b30ca407985328033001c079808f00322de4304846901e6023c63f9009104e406402c904d16210166079808f00322de400389ff00b231fc46e900f180d0166079808f00b231f454a94a701d20b44588401981e6023c2fb80190042066454a8c7f11ba301c70e887916210066079808f0bee27fc3098827203231fc4328368800f03cc003831301e6001c08d808f003200840ca8b79152a16cc23b8c7e803303cc003811b011e006406f8b79103a27fa00cc0f3000e046c0478019062a26ea00cc01901e6001c08c808f03490066079808f003240740748a94834b27c43eb8a1a824b0fd48eb410f888e1c446468e3882130c944d840f38abe03cc0878109201e0662087c109024a06942ed80f3033203ac20a808f0c16420c6cd810f07860eac42c842907da1ed41a1824f05ba1d1c36586c90732296c13b8aa4834b023ca718a3c824b0084084c25b01e704240cc80f3024a153c486412581d2023c53b88dd15590426074808f0c16176c17081090756121c53a831d13190426841885d0fee03a40479009155903ce074808f0c16538c51e85db01e629141e1917b0e22150451d40f3880e28f2047c08f01e600840cc960b2792049420f80eb055e0a2416f86bb02120694119827320e22b243ec8b0e84e71e44413900916fe22dc63b4233949e17dc47b8628834b08cc092808f01e6066407582af083e0b7c35d93c92c1609cc20a872d11de0692139c125011e03cc0cc80eb055e107c16f86bb0826369c67d4233811e03cc0cc812501d60424a3b841f087a0abc202832d05b2093c16f86bb279200841198a3b0762105434b423381e600840cc808f024a582c07582af083e0b7c35d810928ee10f4202832d05b2093c20982330762104c34b4233aafe2942084c43d02121b74139422580ba303c46e8c90824b03cc0108199024a118402e93c92af205a64139019288a1542092c55f01e6023cb05816881e7023c21e8225026603cc30481251ac64f7c8c6942304660802092c2250c16501c0478125044a04cc17085f3083e0a9c3098435104d0a9e09982e10be6184c153882681e7023c1c393df01e50e1e092822502660b841c3859f0c2a209c412901500b2023c27c900f09dd13e609982e1083e26dc2ca8cfd20e2040417e89a0870f0e1c4eb8224870f023c0928225070e04cc17085f30c26209c277c41f086b41c41938adc870f04cc170841f136e262c2f2936913fa209c4af82a7a0e20e1a112c2a700ba049421a84ef00b2089427c85518a1a2bba27cc8dd1a2e2c5a277c0e908c3017453988dd153510d602e81250ad10aee2e38b5a854f0494153805d05760c9c5d242bb91f2171a153c05d0fba2772112d2530bda1e6c8d541258abe096c092822501d2176c17084610af203a482f885d1a2e1fdc8048a7c824b157c12d8124844b157c12d81698bea17dc2d8412581d2261c46e899282130abc20f908728ee23d2051c2af0cf9023e04781c900b206540b493c90146046c003810915921f5c58b4109826216cc0928b7f12720422092c7d7024906963f68ad282d3023c0b4855f023505a60518007011e07240ca8315136e05a463a8f3c8147157c047c60b0146023c08d833d034a08940cc900f054e1544522889f119655d2112c08f0236096c05141a5811e046c19e80a3083e10f401090d723560674304938d24a6082c6b39459080a241c45881a4811f089415d8007210621740478a8c857708940ca82bb0c82293a15dd08310ba1fdc804857714b10896051802102660b842f9822505761ffc00342bb887a0aecac1900f083e0c3c32842bba01e008409982e1083e40ec2ed84f91405089605182250576001a112c0a3062a008411289990fae26aa112c02102660b84112830f13610aee010825b8266096a112c0210fae21f411240a3814603a402e860b057611842e086fd0b4e3cea15dc0e90146046ca7182ba814703a42d88635086a194c27794e301460aec9e481b72a75194e074805d0c831f5c54d463581d23dfc54645b181d229aa277c0e909de176c1848a7e8b2b26dc3ec89fc82d305a44db4579918e290a2b3c31506422dca0dfc06b037d14e680789e08a4f4604993821e85770aec51b423589264c7c03a82348a3f47e424984ed80ea050a23ad4210a4d0a9e2ed82a6880f366c51841998042016405181990bee101c23a8027105a2a72203c0590042009c2768021004e06642fb80592b1e101c27c88f689db176c54c41998042066402c80a30ace)))) (q (q (ReplayFast.packedGroup 6 0xafc1ee42d19c023d142578f3a857f006417081110b72052ca7a825b024a06ac294807d08861c442c683192166322a15dce011e8a3cec67c8f02829714d400c82e102960ad40d683dd00320b840a582b5035a06ac08885b90bd601f40ff81710b960aec99083f107ea517c18c42bb8412086487a80bb0cb2111c18c42b58222006417084bd0b7207f42c6871107b9052e37e801905c204442dc814b035a0f7483b414b8222006417085b904b607dc0fe8171056a4c841fa83dd0e22052ca068f96856b006417081110b7207f40fb817100fa086407c80bb07ba082400c82e1022216e40fe807d08860e3417b8318854f3ab466f8fab0e323fe2092c5ed0f4a0094092822284ef380409c8e6084af001c6cf42258dfa3eca0c7c007184e51e450f40db800e331c64183c717c9028e0038cb30786322203ec1a5115e00641708cd3084e01f4157843912be4dec6b08d9301b6172c0c780a30c0a095a0c7c01905c216e415a407d834a22bc807801905c2334c112818f00fa14d2139cfdf1f8e12747f4407d80320b840d58015002624d42468099120a04ac03e425b82d606840fb4225857609cc15386fd00320b843888605034a10f4a5288af084e0824853846d0e620ea413b890704b605ac0d0858903ee13141124277800e06ac13b809903ee1dfc0ab8bdb27262f4215dc01905c20ad62dd82a78dfa0a9a139c1a5115e00641708cd30dfa0a9c2dd893504e605ac012812b0fb50a9e00395a10d523d1213bc48d01322552139c8e3084e088410e893f12c901f6910807c84b7109c2ea854516ea3582112c2251e8908ce61f9393189508963728f52834b044400c82e1031e005400988e3201e052c29a83dd1209052e38889350a69044608d8007141200641708487142a0eac50f402f8236001c4fd8a1f0616276200cc11100324f7c017401982224fd400c86d10236052a00cc11127ea109401782af05a200640d2411182224d141128233201e0ca4099853284670894099825b13fd0896112813304660ca429942338f8227fa112c111005e0d3c0998225065228144db8a03081e137c13a4225846631f20b4c6030eb104ce0999345022104ce088822502d217ac0f7813302ae0884213831f0652277a0b4c111044a05a420a85eb005e04cc395815710b208843a9842709ce304c5058b8511b632646978c9a82d3183450581690642304a112c27306520892139c225022205a4190827284eb17ec10286ce84e710542cc872b10b21d4c4618ba884e312147f24225844a08de11b831f064a271a11bc2b513c108960888601005e10fc2f585550412109c157818f201a403c11090e3002a09c42a382bf25c641ea088c007022228240cac007064e2f42088c111084208dca858195000e089437e86d31b6a3e04128832113b108de11b802f0222108421c8209055e0b4491a83a9080a0cb405184150db61cac42c87b50686093c16d8945143a00548a2945e846f257c0884225800e10545d98599108a1caa088c1090a6e001c3a38381063e403c4f541098e8e0422017c02f268a0444017822527ea27dc61e4225805e4d141128329044a00bc9fa8111046e31f412dd00f0f8108de9fa8233060e301a119c5eb084e08840ab902b100e1b0442c8726844b00bc9fa811113fe103c112830513b9089601785eb084e08840ab81d58e56166489f878a805f001c088802f0c9a071c4fd414b800e089450f402f8222052c22481d5207600bc11b41d58296494c8d581d525064f843638ef283ab001c0a5811121ae31e4a698e531905071e0038274829704440a581d50222071c4af8232846f001c60883211411071e10481c7084a05cc1988f5f07aa411c31f926727c108ce0038c27060e287a0eac11103aa06940038c7917062f2c5e84225800e07bc50a41d5800e110c0ea81c712be320a0eac42702e60cc41ea8367288e0e7caa29139257d071e00383111411052e0a581a5800e09d44e2845d1429052e0038c7908ba2e0a08cc3f11b1904462aa8119034a001c0e3811118ba0cf44fd8119005e3652088c007038e108408c833d21ae314c0a58707076216640888c02838f046418a800721ae285438383b1034f4fe484141a5a356067422492530bd6180c1048d790182179c37888b10a8d046e0038d4e823304640d285eb0896046a0d2c119000e112c3a38381062627ea0ccc6c30d8230820b4c5eb084e05a4110411982324d1408c85eb023704cc0ab8221084e0c6208cc007023231745bb82050bf614fc841813310a61eb40ab92450bda305c6344119800e046408d90830b3221643a988c316ad046e00383810e8e040c08d41958bda49140b4c157026714fc2cc92f68237420c4298859202a1d4ca88895f000e2f6c2cc88c28233001c841859910b21d4c46189d88213001c1c08a1e81e7001c65e408f80ee450a02ec3f12205016615784230a42253a013c0eb210d00863618538803308248124007800e006402e8447231a009c06f808f004204cc15784230c1603cc02c800700320174223918d004e037c010901d26d20ca4412901502163474084410b864a273202cc00700320174223918d004e037c047802102660abc211860b00b203ce1058d850e8e45ec83a80fe80b3023c00c80270042017480e8007088e463406f805926d220a43a980f3170a54ac5a6859d046d) (q (ReplayFast.packedGroup 6 0xc0639b8af306020dc44ce832715b10dc657a86990b021d142968af70da61b043548ff686030c042d7873715e616043a28f3e86031cdc57985812b661c0c3a285b715f617ec0c59057101e406439583e706010d2e2179540860316046d5845d0e06246457842ed90ea2162169cf1329763c3a0aad2c502aa46da133c58129c618a211cc153080905e67558df3293205e2100c62d28d9075e36186c117f906d64378de703ae3aa20b7c6c10d862d8a08fc11f0a4201f42fa831b0a9d047e3b488d90c29023e08f808f19a60b4c0c9942905da05bc3b4854f0772051c2d7869b225905be21d808f19a650a42459054823f023c17682d31a0102fe1048267017e0d2a089c03f007a5632047c43b023e0b8400c81b5011e46ac6b99456811f06d421d842102de48d4157811301da08e433a88850402023a0b7c1b5087610841b8816f0227088c08985d3271905be22a8045071205bc1804389871211560da811f05c2006492285630bda22f21c4c11f05c200640229173235506d68d59253023e0b8400c81af036a23540c982ed07125634442919f08a918467888dfd03ae3aca22ac5c1038a0f4c27b4389836a047c1708019035e23540c982ed084213dc4088266828f1b043a8411f88760bb421093c9023e1954410821d0446174c81694232206045c0a381af04ce0dc4a6d804b0b820c341c4853111fe184208fd2531046270c08f80e101aa19dc22a8238904710ec210821d0446174ca119103022e00440b88f829043038406a90268227087411190dd022513de2e0826b09ed08e621d8421041208e421d84210ba6349492240079042001c41081c7079a153a410c0db103f071c3ac481d8ef61c341dd859487470cc400c8173084a0b849389447035a4bcc1d181f50b764aa2408c0bf1a3d20162e3818b0b391ffe22382af1c3a039c21382151b391fee2ca831f0b3d1f6e38e93cd08c100de21184051b6200dc07187da8fef1b0483942258e8e1ebc112427384e61fa23f8c42326251fb637e87bd1f8e3f7c72484a10fd310d43f1c30f0a711f7613192f88fb70fcc98c47d98d86172a116c5fd04591f5e79a85591e551f5638195b28f9f0bb41f54007800e331a37fc0070dfd1f06003897e8f7f001c67a4317800e0c5a0c9c0070325134600384d08f7b001cad047b9800e24923dbc00729f51ec60038db48f5f001ca69479d800e3e9a3cdc007154d1e1e0038dd08f03001c6cb477b800e3d5a3bac00714b91db60038a808ed3001c50a4765800e27ea3afc00718051d760038a908eb3001c50f4757800e33223a8c00714511d260038c528e7f001c593472d800e31e2391c00719511c760038ca28e1b001c64f46e9800e3312368c00719951b260038cbe8d8f001c5cb4697800e2b5a33ec007173919660038b828ca7001c4e24651800e2ac2320c007197118d60038cb28c53001c6084625800e323a30ac0071411184e0038a9e8c1b001c641460b800e291a2fbc007156917d600389ea8be7001c60e45e5800e2da22edc007186d17460038c328b97001c61345c7800e29ba2d9c00717e516c60038bd08b4f001c5e1459f800e2eca2cec00716ad165e0038bda8b2b001c5f24581800e2bf22bcc007166115de0038b368ad3001c59e4561800e2c6a2afc007135d155e0038aea8aa3001c5f6454f800e276229cc00717d114de0038b408a67001c5f84525800e28b2290c007132d14360038c6889f3001c58644f5800e31ba277c00718d913160038c92891b001c6614477800e3302234c007144911860038c88886b001c6314429800e30b2209c009002a222a203ce0503963ae21f6ce0511123cfa10ac2af277e08521f5c5eb206204421d5c6fd1f810e6638690f0870f195c90643819892316458185fd11450da61b48ad9019a2b921b4c0c901962eb21b3c447261d0ce619c8e56859317e429f8597090a1592163ce6b058e0b24733434389be4c149ba431d8bd6343215fcc65268e2e620a5c31f000e052c1e182bf063a2d0c82f82b910be2e843e88fa4863b052c15f831d268e0c4c5e0431d863a417c1e1885f0fa23e9427a431d864a2ba2188c5570ac2000a183c0a10d510afe0a582bf048a0c16003832515d50afe0a58245057d0b4642c880712d50afe0a583c305a24d1c296852f06260afa168cd9b0c4a21642cc875311862b0a15fcb05160e168434c93392c110ae6b058b7c8297052c1928bce8297001c0a58c1105722afc5c142b9885e036caa042b5925e462a0a5c6fd024b16647ad86211e75046600c82e1284a0464a0f411180320b84af6801905c204442dc8125054e052c1ee86a90dfa41da153ce39122a1ab20a5c1250222006417085b90bfe17ac311807d013e135c29484bf09964a2c36986fd0cd61ab41ee890f120a0a9c39882b906c50496088801905c216e42ff8125029604ac223812d0dfa0ad495a892f2316226a15ac01905c216e4168414b829614d213bc1ad1c721c443af414b8222049403e950500320b84294917110c217ac2dc86fd0da608240a582b503560794861896f0b02092c13b961c82970444092807d2a0a0064170852922e221842dc85eb0dfa08240a581ab03ca430c47882a682970444092807d00320b8429485eb1b1a0fcc2dc812b03fa0f742238e390e221742092c01905c204442dc814b29ea096c09281ab03fa) (ReplayFast.packedGroup 6 0xf440c944e3887e4e2a26ec59f0aae44cc2a844758b3e171c2ab949b0b6110c61ef86fd02fa022475e43bf884e5342066c0cb019a069a114c19b0211087e21182dd04520b620cdd60b009e1efa0acc613077e171a027c4dd08ea494c080960b011e155c299841b086236fc0278551241a4edc26f88530592426c0ac94d50bf216ca027d60b1b7e11d426e85330db2023c2ab9253022e44dc0cd852b009e0afc32187bd0b8e16d412986bb0d86167c10f85b30b8a235a129c4b31b51066e20d91ab04a6066c33685970b66171c38383bd22d110c623a843b086241a4164443189ba34f4381808f0aae106c23a91ab030a0ea41ca85970862138c1ec91690b8d138e2cb85b10dfe531c82f44dd861e11d6b0585a70d36582c23a875f09c610ec20f84530752582c04784f90c9a38a482f84dd09ea216436f875327461d72271c43b083e114c1e9960b08ea1d7c26e864d0876169c04784f90836107c22983a9207651843ae44ddac1611d43af843b083e114c1d48749011e573427c448b8636169a23ad60b08e70c6c18485a6853f582442d87f50d824e7426f885d2016080c80285490ef10a4e2d7912c850f0a1c6f08e9b050a3a62143c2931bb60a1c6ec4293853e0a4a233c6211e91115e6df913688ab3ce46ff81d31da10fa61e7896c875b1cf41d68a9483973b3c6fe81cb1d650ee61b08189173507760ee83cb077232620eecbdf076a2f5a0ecc1dd1d95073e6e481cf0396076476541cf9bf2073c6f343e18d823604adb43b799c648dc01143ab8f7a53e21c4c5950626169a1a6c6a906990dee5948cb1048a31ea1a1c34318a90d363a387bd1e91031615880d7018a13a47014301812a026c0a0813f12a2215a174c60107f60abc15989f9261d02be9fa80af03250ae63a2910e84731094990831d24a60e148d541d78ff60c9418d85ca833b0c4c3af4159a4a6045c224821f0f11013e02795ed03ae16fa027c1d7057e1824224925323564e3408b819d10ae0ae402783d902b1013e32191ab033a494c08b88570cda582c86b95ed009e07fc026856b0705013e32182b9060246ac0ce9253022e215c33695ed21ae582c2248609041611442b58383009e14c427e85090a0e05142f382e904710c06b058aba85930c3c184859e83af0b24103830103ae0c3c1848ba8860314b410382bf23560674929811710ae4d1c23995ed0c864dac3018abb0d520c0430e8383009a15342714301a3560674929844904160c045038d3c8603082c80386f126690afe15f82070602075c1a1c30f17b90c0615f82c98626075a15fc7e32c1610d2134c37b0c0617ac28a81710cee509a119d5b507c1081e9a38745040e2aeca14897b24c9087e20f8d311c51084eaa78cf0840f1d149a38e3705a9075e1198207043e14b4ab686d3268e075c1348193011e47c415f830104260b24633421389be084a180cb0b059356cc2d7857b1fdd084e0b08673042614bc2388bfa857f4d1c1138b09057e2ffc0b0821284674d1c10f852d040e55b40eb82690326155439782c90466310a164d347043e14b4103956d03ae09a40c9872f19c2040404785f90a7e155416490ff05aa1b5c450834304062bfa16ad0ff23f656ca164cc41046743fcad988a123f5087e3a28207840e0c04134852f043e4d1c630852d18ce11c454785ad235606143018449271a170c1648b0b0bd61a5427283aa843f0c042978269268e50a410f8a85151216ac1db87c30d324ce210fd429060214bc8d5818504d24d1c164821f160a2c042d68699076a57ca10fc603268e1124a149253022e1e248d581b10c864e342f5848b05aa25c41ef821f02ae013401f893704650b2620695c4840f0c04134934705922a3449083890f86310c42c8207100e49fc58442c9860246ac0c29253020217e4164834d0dae4dd469687fc869b34f43818894859309a429681930b3614bc8d5818524a604042aa93470c06082c62f834d05921d84407881309ba1e143aa93a50dda2c1c36b85eb0a22233c69e4301a68e09a4543852d18ae1b04393885910b614bc40387f5103509a69a38abb0e8a0c04134936b0a5e31540f78c4a860309a4af693470a5e3182134d5ed04d20c04296834c871331640f78c4e869b4d1c11382bf090a319a180c2692356061492981012bda4d1c11383010a5a03fc15f8c670dae17e423a82c8860309a4af68745268e0c042968c6686034dac9a3852d189a07bc62b42b59c763f4425784ab1fb60ad47dc4269a68e57b4360847126d62aec3a2826918b631642d5853f09be119a134c6c12c12216c3fa939d189e07bc63541dfa2d20fa442141a78b0209c4562820b0892077c8f8874521fe56cc670868725c2069c57793ef1142107451a8af1262a5224202888308ae2b642d78aed069a15ec1348f8c834f16041388ac503be56cc38184150602069c66991691469069e57d83010b02077cad98703034d0c061388ac50b020f241d88a3526d62bc20efcaf30b4a09c4562858115e64d1c0ef42718b0209c41c4899d0e8a0c021c4c581071214bc57a438984e216043a28af30d3216ac3e188590ea61c941e68ad884e31604138899d0a5a2bdc3698d5c84e309c4180c32915e509c61808a350b0209c457b93ef0da61b0437e8ffe84e30c0451a858115f214a457a85e90c0256cc9f786230b72338c37e827115f5))) (q (ReplayFast.packedGroup 6 0x3942a741dd8abe08c42af807b0ca6106c0ee82e506de1bec22e8521055a0f64420854e83bb157c0ee81f50463117c30a41f5a7be1d920eec54f0abe01ec3298521296e185420e81dd063617d20eec76520e214943c88fb080f701ec2a783250eb101ee2af841b00f614842a7808b87a2518203dc609205a1da466982ad00f6381c30a407b8e0e417c42c875306ea153a01cd5690ec900de7418e891d0a07b42a58e7e801f0a2422382eb231a368c85486db1eaa00dc01c808b001e2b941928b2a801f0a2422382eb231a368c85486db1eaa0abc17b8423018a003c01b8039011602dc03b923300f64a6410a80c703ba2b8456686c1000258ac6e1853d04b20b6c1c3853f165e1e6435941dd9b5a1f24b0440b7965a0c94573408b806e00e41758447231a368c15782f70512108c062800f00ee48cc27192992152085406386dd011602dc5cc81dd196902de1758447231a368c1448423215208540638e8e81170bac223918d1b460a2421190a9042a031c1f08289006e00e4157844708460bac8c68da3018a003c27190a90dba085406382f7253201dc04581dd193217f46798783202a443468e8193196e16e405b871e83bb00e415782f708461c148e883a903ba1aec0c982db02aa07d412c86e70c420d743518dc481e716e40fb408b806e00e41758447231a368c15782f70512108c062800f00ee48cc27190a9042a031c20d8e8101162e245c8903907665052045c2890846111c175918d1b4642a410a80c707c100de1758447231a368c15782f70512108c062800f00ee48cc27190a9042a031c01b808b01e608c41f085510c820a9439140f381e60c94299408ba7be064c0458e8f0ead022e045823187c219f2045c5fd01163a3c391408ba21a1e443c28cf2806f0bac223918d1b460abc17b82890846031400780772466138c8548215018e1b6c7aa85370ad2155c39f86970d8210cc04593c101221fbc3fa832d10b658242bc93df0f36182c0c48230801f003c01b4231a02a1eeca648101046217f429b425da35601c492942578b3a482429940c3818610120c7c257031d09062238241125507ae80a87cb173d060e1ea83a2827b0ccc24a4061a37a246a01cc74526f610e40568459052a14b401c86d30a5e1aa4ada932703da0fd484e80d30e9a544c377834708d6335c0d38c0908be305201cc0ad0872116414a852d07ea56d49bd934701a60b941a2946903d6079c08e852f068e1aa4030846b0dfa3ae430086230baa04f401c82ba827b0404715818304ba1aca030d469027a04741a3934719b21b4c354946908f611e4715862d0bfe363c0308cd7224e2eaa030c0610dfa1b4c14c82b51fea128c7f643458872116414a852d07ea034c29783450d5207dc2dc853b071a11ac23c8d83261d0e3629786a90872034cada909d08ce1a6c5e48ae308be2f521b0cb4902ce2b0a0c1cb4f17aa060c5f34347a17e430217ac3b906c2329a14ac4390466034e17a82ed08724d1c0699329268a1d14388936526aa543405683f50a5a0e4c1ca86d303260bdc1a3829505320e34774818b15d10a565a88b45052a2b0a1a3d3650e8a04fc1a3438d8da6057c7a88f071d720a6414093271ded0cde1fa935485eb0bb4994874526ca14b43698d371ea10bb617680ad05da034c9bd8439213a1c4499483932a1a11d41a3928b0c8e1aa426c84dd04d6388a176c0d3071a4ca439882ed07260f5c228891b066e0bd423a831b034d0bb60698711087248d4236838d0e064ca41cf82ed0aae16c42cf85b3058a2ef21cfc2ed0aae1c242d842ed8636069c31482ed20bd0e361d49329071a48d41958628871b10e41d4846d01a60f1c2ab905f10b2201c388896b0b650d1e322932510cd0cde108847509ba52dc27440d3866e034c1a3838d26521bf410883d702fa0584762438d868e4ca4069833707ae56cc37e821102fa4d843094347a652034c37e833704220f5c0be83a9087e1144ad9904d10b21ed41a385c70c261c240b3886d04a234ec19691150ed90d1e99480d307520cdc3e28211230a1a6c3f94337ab660cdc6b6855706364dec0d3433781a60f5c1d49329087e114417a85570636069c15784e3001e0244871838d066e1f9c17c42f59dea4f240c982f50c52167c20a946085eb0bd4195c31b0b610bd620c831b0aa214cc20884df10b2441c3da80c7043a055c162834685a705f437e81631d69034e21f846d015a48d406981a70e8a092e18d855681a702b491a80d30e8a03662ed831b0a65034e0568745265248d406980d90b3e039634d83c705a5036699480d9246a458421f83f307421bd4236844b05ca04c4837860f10b21fac18d84750aa206b407287430b66428429585d30bba14e435487bd0a2e168424284b11ede0cac739419f8b3a0c6c2f240d3815a1d1406c916107ea4d34080843f07e6034c91a93290cb213142fe8629074206148378853202a08aa06cc0ad087e11b4994916107e6107c1cf83a105ea1d6c12580d90e8a067c380847509ba1394274c31b0c5113961e28eed1d5609440af81a689bb0c6c3b6419f81ca067c42b814284971d1412542998d861b045d642958c1e2d4a125c43f22c2107c23684dd265210fc8b083f3073e0bd420f875b0f621b4c14a829923de1aa426c824a85331d6c3d88295053214c405084e485333ea414c8f6c89cb) (q (ReplayFast.packedGroup 6 0x36dc214831b0a71093e21a85cd091903460518461006218d423b86c10e5221643da841504ee11a43f482ed0fb6093c46686d301a109de05183270a71034637e8f4c814703443a280a281a300c40688a17006208fe9c393ff183d034609885348147028c29a40b38d821b0c61440a3a70e00c49a28cad183e1b14a424031856a0c7c1948031014602cc06889bd270e2d82068c0a30166112c21782b3270e06944c8840f072e50fc11f92770752280416b8272816702cc3e682a5006203445b0800f0c5503460d4840d287e0acc0079033001e0ea4051844b029616e463983cd04ee3662059d3f7035100c617280a304164d1c19489e3069e06a42078203068a2804822894f04e60cb4215863b0f961f343be8785203233cc48e96091b5200c405986bd296a03421a2c0a320da1f343d5827326d652dc4c84335855e253c19a87b286671bdc175c3db1be5028e22582eb063e10a419980a3086a138445d86c7035210bca3f8461084604343bd8704814710b405183450d1a09ca051c42d0896028caa0434586661234484863303524fdc363879122150cce2fb840f057e1b1c19983452bf2443a1a2c5f704e6103c15f86c710e60cee2fe848c8667364437442eb823611a2171c9a1019a2c5216cc6f923d50b3e1798f69137d09262498013002a09220e6c1cf032506d643781cd03690aee0c5818917b10a560be81db05290a9e2ee8622852b064c755827184e20f2c1e2860c84e316541e085b083b7076c30581670c25076e0b181610ac106a61388b290aee06a4a258b12835306a459a81db124228fa0edc577082a076c56781a9166a4dac139872b267a139a0edc1a9166a09c45948577052a09cc68e87910c0240640ed82cf27de04b458994e51665076e1388b290aee089c0d48b35052a09cc3a281da852b09c459485770e8a53741388b290aee0a263a288a0840f156479741a984e22ca42bb81a9057209ca0d4c577035216e451f8593040e2b3c1388b29086606243ea81df877a077c39041a98aee09c4594874505124d9429683710da606a459942898aee17fc0968534840f15dc2ff8271165247c4ad9857b025a14d4103857684e3269c13882730aee0a249b582a7052a0aca153c57704e209cc144936b159e10bc71c85b90d5a550415382e315c61aa4980428984e209cc51f83cf051250a41a58ace851328fc59a9553057e2b3a138c2eb0f9a40641389083162509c615f8acf05b22ccc138828905750bae16c8b330f560c4c1598b1305122c1216cd609063e217c1898af50fa22c143d5800f16250b3e2dc845d166909c618f827085670c7c9f8429584e60a5422581a50566052c08682b485770c4c58242b586260c945dd42b386520a9619289d0834b4e1c9fa81a4852b0a541928b4e852b0a5415282b30d221f2c80a90b1166a4e1c18f8c2a856728fc9c3831f14f10a96170904b081e405c45a83a9065240dc51082d714010a56207829505c2412c80b83cb0652274214ac31f052a064c53c80eb28ee0c4c54490451b362a5a14ac2950f2242c41928be6852b10bca70831f081e1e1467980c7079e405c6158c8728ee41141898c6084e70a9464b8295056609cc5c342b3857e0a52152c2a519421c749a29365163e44cc60a42a58e3a14b414ad06b192e1c7414a9345163d0a568358c97141a1c7468b9365182909e621d8603041617a43a29489102909ce2179541063e31cc1898c15001e312a133d4131651098e1088497123908c637e858683e3347436341bb888e4eea0cac7bf02a706540a9875c832b10541e494610b4d054e00e848b0ebd047e08f819502a60c9c2ab4153a96e04be19385c6823f007413340d7823e01ea030c41f2982498432b8060803b035c0f8801d064e01ea06bc1f10aae538c2d8809183e20074027c1c700f5011e1988437093100768ce801d004f10f4834401d8dbe07c41d48027003a026c0f980a10d521ef402780472942116c131862d092a09ca027c5570dfe52ac2d84047803a028435486df004e3534893401d804e013c853844f0dbe07c420f801d008e031c0758091061e13e427783e10a1902462ab805b8a660f842a8404785b2050c16e82b1056604049f3812f013a01d40238d230a56142435487ec808f0b743658e930cbe198429884db0b7608c470885f10b4e14cc2d888090aa10076013804f0dbe07c420f801d02860274131895d013a1edc15480470aae165c37f85b10b3a106c82f84332269011ea5f82790d4d007601386df04f2429c22783a903e2107c07180d701d6011c16782630c6218b43178dbf003a177c202832d0d4e16c49b18556803b1d0c3898d6100b60cec00e405b841a06ea013d0a7089e1b7c0f8841f055e0a9402d802705be4a8c07182630c5a367439a94c101c6098c31780d702a6083414a809082a70abc131862d1b3a287400086e71b81016e20f86bb26fe198c000800d0012024419d896902a618fc02d891a854b0abc16c82db01ae03ac35d8d770002367404887350db60a560a981ba83e3429c20f900f115e501c6768d091176039c36f89090baa174c10e814302d6039422781f103ca342c159911b00ea1624118c7dd1b7e360c3a140e5887a11b203dc0e50eb201ec329842f03eb001caa041dd8e8e03962af81dd0ed207d4072861483eb0774994876881cb0cf4a5b852107ae) (ReplayFast.packedGroup 6 0x368c266434d8a5a02ea12bc32715c107ae05d83eb03da05044304113964a0c9c18a8bb88177079c05d83d507ae044c05081eb000e095c191860c84af02ec1ea83d70226028408882570af20d3412282e086f71f5c766434d87aa0f5c05081110af207cc0f686ad0e2247d40b3871484af044c05081e701760f541eb81eb0646001a0f5c0070b6216548d5859d03d6095a089c0bb07ae0d3205dc1f30176044c00380a106f600741ec928b0dfa0b641a28fe9123e3dd41408f8c86f7044c00380a10699044e099813102260dec09983dc86f704c440f4133803a04b2089c44b000e03e60e383dc817702ec1d485950a82165a05dc37b0176155c003801d1a2e167a05dc3d90b6200740f381f303da0824210958d022604cc92282e10bda2594ab580f929fa02ec710437b87b207cc050809b06f6155c9e4847b0aa21bf401c83451f810dee1ec85b10dfe0ea4a55408d893602321bac49b091100c6255803086e312b4018435d895200c2042c08500610d162d5803086871684018433b894e00c2198c4a500610cb62518030862f12840184311893e00c2176c49d00610b8e257803085b31a7c0184159a17e0562023c3d3008d0b5e047811a859f109c20940b39a2202ca0c7c131031d084e9768212859b19743f84269839221aa0b5c16b04d1052e225814a858304c43e74133867a04ca15fc13107d50ade0988110856b18fc23142b38c0a0e62060c0c1056d0aae1e083b517890a9639e83ad14cd0a76306870d2b9a15e213cc3250ff506560ca864c833b0c5c0ce41f585ba0c9c0fa427380e2500a133c59d003a1dd434d83d104ce1a5c2d7912d0d82403c33e4267803a1dd41e8869b0f89098e18895c884a314ac2948006847f566416e41078d6e179a081c103020e2d1a081c103020a2efa0fac29906d2397a041c083006107c636982cf02de397a0efc2d905c5073601886991e910536aa381cc813b05340a881a88097012c04e8ea683bb00c43548382839b00c43508491070506a60fb81cc8323141427580c10285038e34c8030818b06444a1409d81c6436404e40a9808201bc8fc81a90846029c054852d0ec6031401241a9892a18b4a5e41858f7e060e00781d682e700c43328f2682b3428490782f6828f1214018412d86420c9c2cf4125824a0f441e683bb154104961f4829c81cb28bc5494087810e00c2068c27102b21942048c383006101ee0e38006807311c401840078072034403d803901a21484072897704d6024400387590f1e55ca072c091000e1d641a5865280f7060c03d409181a200e41e9807b07460244170807b01a200e41e9842504123d7c88787111c7218146898a40812301ec04786530a42168c068803907a610dc19884250412024440188530f16055c9d494472a8a438434e80e5288a17d2072d0452271024629f818b0bf6081480a880d0f5a33f42b285190a4900e601c87590ed210ac0fa40398ed2034403d80390a420ef4048854f0d3616bca30912d08321aec0a38d390be90246072807a80731da403d808f0ca610cc10280d1084a02441ec8173250617d401c93e1028e1064a2282ab018e0b3206bc5af03bd00e601c80d18c2a034403d87590222189c29040d180f6035c30a80d112be1482068c415079251842a740b3a1160442051c5b5006302cc01880a303520344139845f18f602cc018812d142e18d405181a90a5a32b48998c1f001e0d0a068c0b30062034465880a3024a06a2096c0b30062410a092c26729c62aa427d8c7a81a300c40598caf0bf2034426f80a30352037e20d82030d9d03460598031014606a465785f901a2049467987830f1a4054406885f01be09cc68e8b8f23560614a4940df816600c431a80a30352110c9b58b8f2216315482f906f18f6307c8c680de824b00c40598cad0c6a18040968031016607742218cad0aaa028c1bd8331016600c431a80a3035218042968621024a285c3a08d652a8a03246dd8c1e83bb00c405985550c6a09cc38380031b06426409240d1806202cc55480a304cd02ce0f880a3035227cc11f841d03ba02cc30180d1032604b42e1942904f102ce059823f814606a40f880d104c502ce0ee874503ba4d940ee823f0a5a1b4c0598f50847f08fc05181a903e224740ab841d03ba0944139833107a6511cad94251814606a4068825113222acc13bd46527ee1e42128c0a3035207c44f9423f83e2034405181a913e629520f8c0a3229a06a2065c0cb2781077606885f703ba11a415f86c703e209cc11f87910676443211fc0a303521e1480c8cf320de36a406384290d76421c3f441f183ba028c0d48469057e1b1c176843527ee1e44885848c83bb03442fb80a3035204c4a5b84d081a307749f780d129b907761d580d181a21d14051823f057e0c840ee40d181a209cc05181a908361d14363823f08661b0c83791d110a6216480a87b503e21ba412883d927be10d4420853884a309cc05181a9040611843ed832f058108fe00e842881a31d1405181a9003a10a468b846901a60c2421a40a381a24d1411f80d101464f2423481c700fa0c84214423f814603449e484690a7217dc04080ab038e13442f6900f0a4e37bc128842881a300c4068823f0c69093e423841081a300c450b80a30642403c60f40a3814611dc0188635011e1b1c12780a3006218d4068833d09a2))))) (q (q (q (ReplayFast.packedGroup 6 0x4beca50827d253a05a21bcc06505ba22040b4429b8d520302024c1310536021409982bf009e01448b3807500920c3635483a28537021409982bf02620c3414d8169055e111c963430d861a04cc028834d86520d3408283a0869b0c9c5f043379bee0bb46fa430d810a04cc15f804f1bae04c40328169061a0cd474f83710d523a8a19ac03105c61aa4750430d855e142c667961107e2517a136c0bb276504ce099808526ca159a099c085026640ba001c0032c1e1c6438b8f34826702149b28133017610e481d86fd009e01440988e011b7a04e491391671cc104ce05d8133087240ec09886fd1c0236f409c94cd1cc104ce04284392076013c098934b264605c4236807d0dfa02ec0988e011e7636f48b885290a1600c479140858266046a027c0850b7a04c4027807b04da0ca4306426d810a16f409885bb0602013c1708329048a15e2027c131010a16ec18085bd003a04c41708321034e013c1228628810b09b4099808484db021481781310b72021402883d703e643fcad993550c021a1c6c1884d07ee186c83c826d206a374ca8293af08fe0302180c01905c108d605e834c81830ee406040498092142c8b540c19bea37ec1888df6810b030411a8e01010a046c2dc8139066a0f54032862102d2108c30082af088e0d9c1db86a91b060c041d6882f06190cd6042811b0b7208d4310813702720afc02881311d2a3994a31838f084604ac9d782af0c02111c1b386a9060209bc186c3b31ab1021608d82bf0b7208d40608593061a0214700430d861a04c417083291d3a2b82186c329178d0b061948594846b046c03286fd02d216e408686211c2e0d9a060c23500ca05a42118131018108d602881310dfa08d48328e90846b04d4730826f0b1e1aa47918f2f06223d12060c4471a65014602880c102d304c41948112818301442b393650181054e0a9864c80a30144060c329026608a2032c32706420ca45d4405182d20034b038445283e4dac301820b098e019429480c100a247243188d8306ce187c984405180a24dac222941f00ca16f4b03812102d200341bc85290fa60c34263813105c2136c3538049009a07fc1ee80590da60a642cc8f3680cb1f4c222941f061a04c417083c10fa61114a0f805126d60c34b0384c70c06440c0b482c102620abc9288065066a14d2032c6a902620b841ee81f50b26019435383ab0a7e237c4ad83c315c107d61d1804d11d501462228169001a581c09086032206507c1608131046a16f4294837926ca03ec02881f5066e1f82028d03b264a132402881e5205d07d609880fb0da6136c97d81f4846b04c4222941f05c205a430182350d520f041579235083e48641d18ccf0092142411f43c1864e0c843548baf0777038c0a38f2a87570eac6f943b987663c7418b8f2a87670cec1b88f18875b396419d8e5c875701fc19c8f0b00920c5c78443a1864e2d321a6c50109d50b0e05c9167127604a2121c00908fd068e0d1824284eb046c00342438cb61c8a0d1c22f0486001c13a81a30ad20b0ca3f8624858708bc16182430617003c00341a38346240c16141a38486001c0d1867d1b361892161c50d061615420d1c1a3193a50a40c9862512421b4213ac42f085a19f4b05850c8487112c08d422f845e0ca44f2422f845e0c4c5fe422fac162d8c2179541079a2eb20eac16103a9074e6f98f0d03a63b1a0b2c0850106171a05ac5eb00324ddc170402d8bf610bc102840f209a075413a853f0b32214c42e81650cd24054121900b1a3608bc67980b5005a13c43b5429f8f625212118c4db0745081e20d8419034d079e70d933f230502ee05d803703d602841eb81e703e643fcad981ed0d0e245417090d1040d07b687f95cf122a1754acb4037806e07ae67481f303da038c7588f3501c6152c7a28ec91e3903a6ad28f3a806f0284674803703d602ec0f381f3053e14a48d580e905860f54388823085870d34161832913310d364dc8acb294e2e2214fc0a119d200dc0f381f305c20a7c00191ab04620f543838b4b064a2e1214fc1e7235612fc10680a1006e07ac05d81f3053e360c42683dd0a521b340f8834d0e6635041579542841b083c1068378869b108c30085d905d20c042239542860334a43a041f181f607c214fc3d501420b840f381f30dfa081e79d82071da500de14f86a906020a7c01b834d1c310c0601b847d053e010c05d83010a6900de01b829f0d5100de01b829f03e647e41d14037853e1aa405d80370086386423e834d0603142c9209599047e335c8938ba90652271a01bc1f303ce02ec14f83a10d5217fc1d1806f0b1e4cec91490b3092a50343168c01006e026c1a6813f06023414449944904c20eaa081d127174500de14f81f30d520e8c24a90b300de48a411383a920ca3e1401b82b302050e8e1d18f2b1e6a0bb478e41039126449c08189c88757449c66b8ba287470e8c196835d1e310e8e79483111e350e862ea89652676565a1cfce891d0e0bb47424397864a274a1c6c4df110d0a7e0f580bb07520a7c1c6832904ad0e36294838d294e0e5a1ccc7771a890e5e1938bde871b10345118fa4870f17fc8be84bf248d0a7e05d80a10a520e1c1c689d3139e27542fe829e871b0e1c05080bb0a520ea41928a191436137c33986c10d3656b48964387814207ac4cd832513490a9e2eb82a68707) (q (ReplayFast.packedGroup 6 0x45e12486390921044e047802f022e023c089813b000e060c4e78185030e0d3c18989c8830f0c648b89606830b023c09d81170226001c0c189cf01da07ea0c1c0c7011e0a5c150818301da0a920c1c2a1052e144c1ed8773297e3bb209dc11300fe045c04780e701c2460405885eb0a260f6c09d80e10a26582c0f380d50bd6180c073819307e208643c488fb0a0a0a64308413b849a0882058d60b0161044e08b81930226039cb05813b01630674058413b81ce4604070960b011e17ac289813b07b637cc0f382ab0ab9044e0c9808f000e044c0c1842710fe0ccca93855c8307001c08986d32c3a37f208bc1850306403408b8193011e1b4cb0e83e504d23c420c2c08f005d060e08b813785ae001a08bc19b270e064c047811728520f6c09b411790c217ac3019427022e4c841f8833f007e14bc026851f053504ee09d823b242225341104137811e09a42f586d30a4e21841638183045e1bf413b40ef8bd6180c07787a50a02144c0a481b111a223ea089c11300d624cc99888608227180c908910300d20fc49af40b1811e08a202fc325022500d6674803500d602c4050852f0a56064c02f868b258a09ec87480d31e220614138405f81623d0409f8e8d014214ac0c984d5122a3bfc7968f3700be33ac3d485a30fca0782058c0e31e8100d648a8035031e1a2c03680a10a5e4b1413d80d3026d00d60a0813f1e3e063c050852b03263cb47468f410ce204c477f8e5f1d9e0a3417380350162213c0c3874e831f3c7c7a083111e5902a624a862d01520fba09ac323026a063c1968fb886473efc7f383111fa10c161f8935685d70bac19880311f750bae71e82ed1c690b9618b8fd885bf160c9b342d18bfe338c2be8f431f6e40fa160c6210047008c1b38dbe845f08bc61042bb8c420e8a15bd3450bd633b415d82b718490aee2f58ced063e2ec215bd345156d0a961f294f6852b038c79a42779cda3d3213ac3171fc1092e6ab8d530062052a11eced91bda0a1476d41dba46e4d9c3a141c58d5206d60718e451fce0cc47ed41a383463904718835d1c89068e0d18fbf05c63f120d1c37100623f9a061c0c30bcd063e09a8fc483070134126417982c2058c564416982c2069a0b2cdf9065a37da0a5cdfb071e37e209ec0a31bf1042613a8109026e04f4243814b001e09e209ec7c10213042409e860d01d6121c82f82d10d9104f63df800f0b960c6c2ca41378f0e047c3a38cda823f1efc0c1807a81d703ac182857881d704f408f8007033604dc39f801d0c160ef420f811f000e1a5c21e816509f20abc0078561065e03ac1bf8d7482cb0c3c2ab411f838e047a09cc41f1c49047e125811e826f04dc2ab813902c903ae35d86c105be03ac2b441658c16007409ec24b034d04e620a808a826f4ca42b0413586ba0bb47ed41258336504c0924127a792039c47f41258e7e062434b4123a8261582090d5ed000e0b5c03d80f98dfa076c68140f78dfa076c0be8ebe81e3066c0034071855e10fc8228b8080b302ac14d40538ade360a028c3f123c101260d18640807b071c15b402f864e01440b2816904160094194859500ca00bca5b9045178d00be032834f04ad0096012816900ca0abc017803d0c0608f201ec27707c609dc017834d024a3a0a017c27707c60124012816900ca09dc2948193026200bc01e813d088a048c0908059027645ac0228e551f0616dc0e2403d805e0124012816900ca0abc13b8529032604c41a791cd228a50dc13e9285007a074c26985b71d8e37cc3b982ba807b09dc092402f809200940b48065055e09dc098802f2a0a4514a1b9285027a109c9c188850a52064c47981b4805f09dc1528049004a01940b4834f088a04843018529032604c4881802f1f0616dc786803d00fe132c0bc854b1e1100f619c8045038900be098928501ee0ce2012c0f9007a09dc3ce8131005e014c9428df3004a01cc03881231df23b1c14585c70b2e06242ce4025807a09dc3ce813100a64a1419c80b91be60094078819301020b02078c0b90262143c2808b8d024d014e098807b031e09dc3ce804900a603c472b83390272132c26a81791e12152c78640f181e20a52029c0090262109c076935f067100f607c8131005e063c15782770f3a012417281310d7e3a0c09b81351be6395c2c784d709aa4a4c01e93311e163c3c7868ec72512014c33885591df20dd42ba953682cb0c9c291404980920f8c02481650326020c19183351be505961918335009204c419b816500f60baa19bc04907c60c8c19a833900ca0cdc30b804907c61aa40b485e906460cd4078850b0a020e7c222893b11f50e7e098834d1d06482c060433780920f8c35481690bd20c8c19a83390a1614041d18d512c1e160c29d423d888a51a411e432380920492152c2a50aba0c8c155433582620124055427d86520e8213bc051010a04cc15f813d864e0ca45f08ae1169a09dc5e94049827a0122027ce4d06ba38d2024c051009e021409982bf009209f419a8065009e3a4c3528683244a0cdc09c8031066239ba19ac131069a09f419a91452a0a48940328169055e0e7c1d580310a963794724818125b6416a1d5ce2f027239c21cfc2e3071f0d746fa43359baa0cd46ee835d1bc104f6028804f0266012413e813120ca05a41a6813d073d09f613e813100ca14d428482dc84fb) (ReplayFast.packedGroup 6 0x12400e86850d5251bc872852b016501ce0eb80490d0a02140038073267e1ffc09d4073810a001c039800f044901ce04280070092247c34290af00ee01cc0fe814309a605da05fc085000e003c3df4067883a0daa024cce9009101860428307000d01260908049017e0184042800727920ea4349855102461b0403383d90526064a033d4bb1e99018605f812100c204b400e80eb01e20214003841b0b3a1aa42e394b70b624ca42cb812f10a6217480a900b028e33cc0808066825f021400393b70a561542096c2c90b4d02fe0308121071101860908049025a0214003844700c257d417d82f90b3e0474361853302621d1c0698597017e1a041b98f4f0e0e16ca05fc0f10b3a165c21986a908320aa410286a321ca197409785512212183c42980eb0efa1bfc05f9548825f0214295800680c30484042812d0d26001c36b867f025e04c43a380610b3e05142a893c904a603aa0a2c4b3221104c60968f50825f021400386c1025e154432e852b0d4904b632b812d24c257d2096c20111da0902024c049024204b435d86930ff604c407582530f7e1b5cafa4131a01e048a096c02728de01260908049025e04b421e813108a61074a5d8fae8263021400380270b3e10f4229841d0b620ec4184859701a6169a097c085000e1b043618551028a167a096c085000e1d1c06d8f170f0e044c40e40db8e8e036ca5d8fb28093021402482510d510126024812d087a114c20e9324825b01243a3829e80930af401387471aba0122030c2af083e018448d82db04b244da091cd770cf504863548085024637c41408def0cba44dc3518dff0dc604846fe41238d52021414b828b1dd6197489b86a31e021b8c77f812184a235da08dd12719ce193a078c0f1010b046c042812e8237071c08d81c909ed046e08d8121064e1672090c1310241046e08d81c702460c540a9412382be1c4471c86050262071c11381c9024604b4210900f09820bf410a950504e60b0a091c1c70392048a0afc1c9038e057c091c2d30245057e0e481c7023610f482a415d9bce58940e9413f87920ef4396407f80fe074c0e881d881871b4c059c7b11e9902c62a2959680cb019411b40918122443c061874724f20fcc67f4091a21e06b42ff85b90c3e02c404880bb1bbe4bccacb803f09f6178422680b304de0c32048c0b1221e187c2dc81ad03fa0f541eb86a9022204fc2dc81f70bfe565c04885e113de113209fc5b9035a07dc0fe83d507ae02c4088951302bd02c62dc852d035a04fc0fb874d016104fe887861f0b7217fc0d680bb09f604fc04d8ddf25e6565c2f08545089a146c42b40b1835a1aa42dc910f0a5a187c05881fd03ee02441ea83d702ba057ca8981a50a4e1b4c0d18e110531057e9148e3882bb0e4c90040cf85c600c47e4404f809e390a061c3d70e8d02c627d86fc80b300b43608211000e016401686c1000e43fc3a295b327de4dec37e921b1ffd016600c80fb0da6033c3a28e7c805b00b44df80c314060e5c50c80591352001c9f78193083602c437d8a0e8187030c50c83c3005a0d2c4df40c3800e030c9a289a88187001c0618a0f082a1cac42c880712d60ae415640c3800e0cbc1d89345295626a2016c15f141e50a4156802d1406030c0c9800702d6286404789a90792168c0ae415f805a280c0618193075e0cbc0b58a19011e26a40af937c805b030c0c9800702d6286404789a9083602c40168a0e818705ac0618a1882d7001c0c18a0f26d6064c0c38a03047205ac4d44187800e060c507936b032646ac0dc892105c1060e22481830326507c0f782e0830710ac0c183b51119060e4d4842b08960dbc00383eb01ca55020b5d4b71406082c18f89e5208a0c4c4fa40c3800e05ac4f28449283e0c044d4936b141e0b8420f93ef0186280c1d4840882d7001c224941f060226a49b58a0f05c20c7c50c93ef082e280a00cc00700320ab40b589e10306261c1f581a7081e1caca71885f13ba1f4427d863b13bd060e0b589e100320ab420783cf0e56217c3e893410c4e50fc4ef89dd12ee26ca0b5c019055a05ac4d9800703060ae44ef4185835a45ca0c1c007268a069c10386fb130e4fbc22f89dc82d7001c047942919a6081c4ef8987005b0ef43ea9168803300b44f0801913ba001c9a293ef034e261c10381d4805b001c225816b1366554c4c383eb005a069a0b5c16b13ba060c20780070472069c0ea89868307001c9b581ef13bd05ae00c800703060fac4908986803305ac4c38019030709140d3416b8792168c00393452b660bbc0d3415d85de56ca066c0cd185e032459c41478866348209dc00f020d04de2f78c008253050410e407da7ea01f208cc1471f9d044e0ae810881ef0bac7e182e51c8503be2e080ef01ed041e08483dc81df16644654039807250f206ec00f00c10356303848081871d149a940b18512001a03dc0c3020d01767e482751c9901669a28006807b00f40cd8137007b00f4047852d00b24a0c0884059807a17b402c8221102e4c8406e870a80b300f430183f1271a440c077803d0daa00f4301852d07e2440c212923d0292437c294938d07ea08ec0948603271a0d1c02c403d811e044c01e81a50c0617ac08c816b10c2088407080d5048e017201ec113011e01ec01e80b1000d01ee0cd807b00f9044e089813b033601ea09dc2390225))) (q (ReplayFast.packedGroup 6 0x1a09cc31d000d04de1b3800682630afc003412f8682001a096cfb7000d04a6ad98006824f4d940034125a696001a090d1f1000d047eac980068237566400341159232001a089d0db000d04269fa8006820f4c840034103a6aa001a07ed387000d03e6430800681e3469400340efa2fa001a076d0ff000d03ae2ff800681cf185c00340e18b72001a06ec5b7000d036e2de800681b31d1400340d78a5e001a069c529000d034631180068187188400340bf8c3e001a059c61b000d02a630c8006814317ac003409b8bd2001a04ac007012a14b40508e19061902568fa80070a5a028404d8095000e43ac0a08915216612546828d770152224c66b82dd0205025e0fc80bb03ed0236003852f1b9608c2042c6af032101fe300800680fb06ec003407780e2064a039c81914be0c7c53340718a5a001a035cf411cba13cc78e4061800e4e1c03e805711e6001c21382af0bd6111c1118d251109016e7868ec70ab23c2a02bc007084e4e3a008c007084e17ac0088220809701fc0ae402ba01a001a008c007002203b4806401d80ae001a008c007084e08249c3807d00e1003e9a280078022003c0e480f90056110c008801d001e07240788085000e109c073805b01a611b4ac681530cce0b3c9b783ff00c21c4471c8851074e012c0c24061801e072407891770b8209ac771830f100a16ca02dc02b0022003c0e48747090e1bf42e0826b1fe500ae008800f039204fc01583df24d900ae21e802a80ab1a24024c01b218100ae00781c9003a04e4008c011023d006e03784ec80230184015801d00920214003843d00aa4ca401393d50022031c07380eb0236016a008c055001e07240788085000e4ca48cb806100360074039821f002242b4035814280e70214003801d28ee03c421e80552652009c00781c903821814ada8061003600ac211825906ae0d24ac691c306c649f487b8115028604dc98e4055810a001c00e800f00e6039c07580c72652049402a86e723a101ce0428007087a03c400e82670056108c994802700e60874676936f06ae174ca52800f0092449c2cb81891da501ce042800726520074030802b0846003c09280550dce1b947678ed11aee2fba030c02b0f7e021400393c901d6504c007405580923b3200dc02b0f7e006c013801c803700742118085000e004c005801b018a083c158843d1a7d00ae00e8085061500760308085000e075c069802b01d600746d48853202a015418d853303ae0184042800701a600ac075801d1b52214c80a80550636003c03985fd221a165a039c0f1033d015600780f10bca42ac88685f280570214003801d00c2003c0e480f103ae034c9e486d300561ee40e08ece8057021400381d700c201dc2aa93c9087211b4015924526de030a015c085000e075c9e486d3003a01247a081d7010a001c0308d6d043601cc18d80e127921b4c210801d0dca14c498181291d66007400780851e9638547468dfd0e6212ec02a802b1e9e3cb4046866f0fbe0dd203bc60503ae021400380611ada4f24369843908da034c00e80492b1a422c2eb807300ee39dc3728e790a621cc404b80b280ef0ea4369801d009202fc06882c51ef101ce039807681a3007402482651fe902fe2eb860500c2021400380d301c6025c0598703017e003c07883e7083217942f9818901ad02fe2eb8605010a018400380d3012e02cc3819169001d02ce2ea800f039203c42e484bb0b21025e00781c901e202140039197142605241c180970285007600e8085000e1ec405993c90fb102ce361800f01e2179485580eb00c20214003801d0b96034c45185f280c311cc03040778c521054007808b0b3d01ce042801d0b96001c9e487b1001e4ca42f985af077a44b434d859e80c31d7c2ed801d0b9603c42f28085001e001c2e6910b0ba21e449e4878501d6081c9ac401d889609e2007c01d0326003c03080851c3a001a00ec01d001e01cc80781d680e70074024807300ee1ec436987471ffa1b947fb407780e6003c00e8085000e242402487470dfa3fec372900080e7003c042800700c222ec484842701ce2fbc4718dbf0c6e1f72030c1d7003b003c04280072792064c8ce8085001e001c9e48193003a1bf4061400f80c203e40308085000e171c039800f09b901ce2e3830f0eb90186030919d01d601840428007003a01cc06980770be6117c3144077865601840398085000e034c03b831b0b2d01de19783b1295603aa039c06102a60074164406183ae042405f806101e21e043d7954080c302fc3d7829c809301cc0248085000e02cc99f80dd00921a1405991b700ee002400994b1267e247c0398085087a19ec3548061000e0344178852b0286064c3d880fd0002072caec868e81a3021400380490d0a1aa405991b700ee47cca58891f0cf6018429581930f62134c7968e8d08aa147406c40b3810a01cc00380d306ca065416480490d0a01cc042800701a64abc20f883500e60d94042800700924abc20f812700c238e4077407380c201cc05980d124d902ce03980490d0a1a8c31e81d680e71efc03980490d0a4abc33d8d1903ad01ce1f28061810a001c039806101a602cc1ea81d71176041a059c07300c2021400380d302260214003807300c2034c06d406180c201cc02486850f7e4b944af83d704f644e400a80090b5101ce0398085000e) (q (ReplayFast.packedGroup 6 0x23ca00ed0b31f22026c6ad80051fce13f400e8f4f00aa4c7c170855b1dcd01566ad855501d6179c2bf8ee706fa018c3d3919319ca3b0c9688ff480a7013c86580092ac5013e07186a91f8900d601a8f1e8093001429a403588f60024860862d08f1008e0718e31096e391200ec09b09fa0b7a009c4930026124200dc0e10226124c009c62d048500361f2895707c5001606b86a9000a006c006805520f9001606b8071000a11e41d1801b001a035c038800508f2030c009801d00ba39147e283171fb5007606180d700e2001423c801b081600d200dc00d01ae01c40428f48801b035c038800508f2006c0428d77003a0124372800c803b01c4906401b81ae006c37380350346030c02a80c480371b9c06b801b0186061c960401b8dca3ff2009cdb31fed00367e683111fc5001600d807f000a18b4006874107e2035c03880230d520fec4ae86d31a5602bc00981070166007c00e80ff01da18bc6c1805301c2179c027807713d211ec0a1827f00e21b4c181806b01ea0e02035c071063e01ac11740af8c5e18b403880d706da12549b390c12b2a06c2009c13521de38640dd400d80e2035c061808500921aa49608199014601da002c00501860032002c0050166003602a800c800b035c6df8005023a01c400990f700460054223807f0c62006c057800d02864a641ff83f5080601ec2b78546815f42cc91b82f70806160a002c0d70d5248a400680c3000a05ca006c00501ae0c32002c07f003601c406b847b0016002487b8005245200342f380b3015d003606b807108f600343188547015e15bc0cf40af81ae01c470c90ef1b9606d437383451e69015600d80d700a9025e6ab832d1aa9012600d80d7009101ae00d806b01ae063c04b83110dc63c8204bce5909e63c62027c0e70166002c00484eb1f15006e06b801b01ce075c0a080eb009e55bc05480f6809f006c05480e7009d00c60a5803106e20b8c78d401b8036035c35480b3017e013e0eb814101ae013c0678feb06e23f0a00dc0d70036025c06186a903ae050406b809d9e92076470240978282075c06b81dd02be08d431b862f00e202f406b8d8b092201e4a06907901ae05040eb812e803707940f085e303ae050406b801b018603042b9815c80bb1b9c02e401b803601dc08f81e103ae050406b81a30462025c98f92370dc6115204bc0d703ae050411890b300e202740d180770afe06a4022817b02fe03f402581a906ae045a00dc11f03c2075c0a0807101ae079c068809d0462053404b801b263e02ba00dc0d703ae050411890b300e215fc04881a903fa006c1ee409781ae075c0a08231216601c404e85e303d615fc0d481fd0036113c04b91b083d70504038809d0a8d053631885430299079e0eb814101ae030c0f38639022603120f3c0e10186075c0a080d70a8e005424980c59e660314188833b1c69047e08f81e581ae1aa208fc0d700e235dc0eb8141023e1244060411f81ae01c404280d103c2178c0eb8141023e03020f0c5e703c2075c0a080d70d52092a0f0c5e70186035c3548dc501ae038a0ecc3711e4d075e03880d725d906966fd8f3506623caa062ce4d062e3f22046c9b50e6e27c2018c0310295021606180a90d761aa40eb808d0a6a35dc0cc8001010a12440d2857d06b20312046c53503ae1aa406180a90d7635dc042808d0002069424890c10afe06a4a4880fd0da5075e06186a9183635dc0e9c495074504be0a5803105c60dc409740319e6a00c478e416582ca0b8c19d8f2883a31a0409441cb81a6071e35480e1038e025424183a2838f07ac070804320464ac483b41b9813603840c1418786ba1b947e5417581b202b2053c09b0a69025604a817501c201bc04c830c812b038405d8095007e07e404f80a70b0a47d407186aa814f027c35480bb013e03840fa409581c2025405384bf09ae061c79580e1017605d40f181b90e361c5c7ea8fd71fb2485c3988fd10dc23f4a0dccf9d1f46152c75d418781c2025405384bf017606e40c38f0a83570d7c37e418781c2061c25f81aa8373038404a80a7097e135c79541ab8b1a1cc438d8fd30dc23f5490b8fd082eb05d4070809502da02ec7854175a562038404a816d1e561c6c070809502da010c26590231fa905b6021806f0972029a065c0cb0fde1fe480a878d073104b60a284bd1cc503160708586812f03840758095035607f404b80912a26071c096401b812a068c0f281990f3e3824833835502ea05b41ad866b022e40440628403056a006a08bd1270531006e247801b2aaa0c146bf40af812a066404b81fd0e9a068c0e484930922147c316890b022e02bcaaa830500fe076a08bc4910c5a242c31b8493001200540c08209014203f408b80a90371071e06c83dc837706d496086e70dc63f741988e46833302541188213012a08c486a86d3036a0a640cc86b283731acc14c4199817e060c04a86d3036a0a641928198826b04d43738fe11fd60bb47e440078e96001a058c0b1000d06c61688006834b3d0c003419f8582001a011c023000d06763d0800683370adc0034195a03e001a079c0f3000d064615d8006830f0e1c00340b5816a001a0c2c1ed000d060eae7800682ef0fac003416b847e001a0afc2a7000d05761db800682a70ae400340af815e001a0a3c2e9000d05169bb8006827f0b54003413b8472) (ReplayFast.packedGroup 6 0x38c3e2912d0042269204cc07f000a02644dd84492bda406c06982ad275e1aa41dd8a1a81330014505843301a6286c0bb80e3134a0d14826885310b240543a983770459025e0698058812b030c11840778aaa01da049c41b03a9014e0058052811b02841df4089800a04240058110810f002c1194085800a023203ec163067a1bf4005817d01b23b1203bc0051dae0bd40c687c70316529c565406d800a05a4190808880a7001401681311656106c826885d2016085c0638d171842538c63e918502ae00545ef869b00a63cd47a295ad06b23c7497382dc80a7108c03f8015290e0b348e480e907f20352004c00900a501ae0029499037d0196050884880bf0014095405d8a1236ba02dc6c314ed016635481cc809b101c76b401f80fe007a021c6a90053013c1d1400d8dd603c2004c16302ce28c2001c0d30006002400686a90462142c284800500520de40b58862805300a4004c0d30006030c021800d001100d603f95508007000c00280d30155000e069803525b2003401a8005002a1aa411880410176000c8cc4035806a010e06986a8806b005400680350086142c1184043806a001400a800301a609b201ac0d3001a00d400180bb002a010c1d14035802a08c428480150462001400582dd06f2218a006c0d3001a026c0328182801b001400686a921663e1401a804d01860a3a026c04d0d5200347c28030806b00d49b3923700fa016201ac00d1f0a1aa40268035002a00c201ac00d1f0a1aa402680352b3600c201ac00d07ca0d4c1a483e31f0a1aa402680350496043c02c403587ca0d241f190b319c60e9a006c6a9009a42cc241803500ba0054671959b00d6001402f829107c6003402d844102560a1c0db82d9010e2314706406b80ba0196671812880bb013435480350906001402e805f812a02aa02ec04d0d5200d4075809b025e034202dc091087e003202cc00500bd00d685991f926ce4c7c0278005006a0b82027c0150b8500d60278e0b006a156c1ae82e31c6501460e380aa809b12dc96c90b31de200140b640458bf60414a6b90fb0f2a173c9d3401d82fa006e3f98eb48007078c0014015803a005406d80c3008a027406d801a808b030c00a80db00130024702401583d2005201ace0b047a156c7258f95050a3df2004cf4906763cca001c045002a00d426b80bb20ee000c70b8009000a00d400a80bb09ae41dc0fc820d0006011403f86eb25ba1cc4170870f017e12fc2f3805b06f6100438d92c0808b002c0028015006a027c26b80bb03f241dc0018177041a02640048095090606ac058818106a2002c39984052236019201ac035090602548fc40358012005400280a9017e14d40e582e119d20dec1318191012e01dc27e8770802b030c004c035000a002425f80db009a0b82004c005006a012404d8015008a07cc0738051099e360c946806d07fa0022028c0350d5247e40b9404d9e7e3ccc2ac8ed6808b012401bc09b00d5005609b8005002a002c01b803505c202d405981f9007e01148a7891504c61a1c95c92ff0e721ad4389839d2aae19e2022c035002a02cc2e982e1014e12fc131800b006e33a400f8e1720ed005601a807f01a203bc67480150e76007c1d28d83099e011200ac9150029011606d8172806b038404a81450906398a00ac1731b7e133a005c175002a0f5c005813e802b0054061843927d200d402281f30159011600a80c301b6002c0ae86fd01863d14797833b1c0900d600e801580b2002c00a919d001e03b40c181270596026c0028cd905c204cc07d859900b9005606c800b002a08c405683d7087a040c09f83f502b100a604d8182802b04a400a80050d52034c01483d703fa0e6c0ff800b060248d41b294870246130c04280fb012500568e7800b809a1aa4002800f009a135c02283d907ae00d400580d3024652ec07580af002a03b421e8103239201446df4015824e45ac14c8014815f013426b804507b20f5c01a800b297e52ec3bf40358d0a46e48db951301e5002e026804507b2002c01a932501b2034c07080b5025a03ec264876e806b013406c8034808b01340e8800f008a013407084d703fa07fc0d0919d0301011602686a30cba038426b81fd035a05540698123290e07fc0b88045004e0214049c283002b005473d40859c360a62026c04d00b302ec0ba404d8126038402c825b009a049202cc133000a02141ec8093294206e40578059133502be34d86fd1ef60a5c72440938266024c079808501c208c41eb83d926de00148f983a9024e055c993877f13964e4c4e6409381c2024a042c0e103fa0214049c2310b0a04a2042c0e103fa07fc0a4804d809a0364007959080ef02ec0fc407182ca0692035c07f01a101a60cd82e080c701a4161405d85ba0172027ce0b009e0b8c11e4043800a07fc021919880bb1ac400c405583a600c200ac36919b9002600a800908fe11ec31884fd2611014e0b08ac8809f37ac6f4835d1bd900d69bd802988ae03b2011c0e31c99007606d86a88027004c00e86a91e5a0cec7a0401d802607140618e4e8027004c23786a90346030c727837101863fda009c03501c6008c859804f00a6004c96c8092802742cc7c88d5b003a006cacd8ce31dce3d3c1be80630f461e9c869919300261554075856d19ca140c96c8ec31cee3de425a80290c9618b412a90c1067a)))) (q (q (ReplayFast.packedGroup 6 0x9400b8052804b001400180cb0dc6001400180430bfa029c9ba83e710021e5c03c4017802a00da005c00b0132064a002c019004e005c002802500b228f2012c019000a0092010c0210151009e00c8017000a00b4012c00b0001007e0698052802f089c001802500be010c00b80e3014600a4a7c4017844e000c012805f002e010c06e801f01b216bc7524025803e036404b80d9000a089c02e8012803f1cdc0028000802f02a40e485a30316009c001818b008607241138ed700fe3a52002c089000a01a400b85a30316009400f80278006010c113802700fe00a2012c00500d2005c0c585a30112089c0e080271dad005e034800f0112000c02185fd006200941158793002e4244b11403180d2000c2218031009e0082018c089005b034c0c9402981863a22013c0c31d95005e00c8017154100960c5819700322a82002c00f011200140c9900f00e500160018043000a3a5406185af1d11001600780250112089c04280c500ca037c0028075013e0e1400780890096163438883e2804b000c0448043044e03e402b813928fa1bf400c8f4d1d223d6c061805b018a02e400280e1039d007e001910f022a007c03487030dae168c022401181c63d24071809a8007000c01280110016003c52140118022000c013820701162b9a013c00f004b004400c802d1845004e01681a68023000c00880131486002c05b401380060044093873716590046007801300220092009c00f0032004c62c4003804e002c0018061282629f2013c019004e00a406980e68053009c001821101a603340c9803b079e1192013c0030422012401380930a1600a4473809d006100a6024850b002a00c40e58028804f009c00a8051068a396a028c0150006084402880e501c6020405483430ae10206001842f01221a3460c40278006084404e80270146396c00c80e4804f01cc001c00301d2064c013842f2a45009e001803b0422089c06c805d004d00ee0408cb4804f089c02f800301d2064c10880a5004e02c40c48ed7017600ea058c081194900ee063803a804f064c88780a90316009c76b40a580be030474a4027822a0e54013405d828e0174094843d083e24c410a80bf016202941c5945e81d3006400180e78102014a001c0d30132039c00a8003002a006455640e78d520d1414a40e5965a01446114063810a50da000c257000100160028062808b011400040e1800a418a065c0cb00010336066800081bf00141614025804a000206dc27d000100be017800080ff0014151407b80fe01ea06bc00503e1020e041800081ab00140ef40d1800a1ae2067c2f3000103260029284807700ec00040c7800a4a4a062c0052a09030643b8000817f13fc00040bd800a4aca05dc005037902d600294ea8163001447440af80fe24f2055c00528b102a600282e0814f22a400040a5800a5842050d5a70001024e0028e50811b0014a4c4085800a4512040d4a7000101e66a2800080df0014a2b40619a2e000202ec07f21f901460648000808704140004039800a03ea01ac081000100b6190800080570c9c000401986520002009c3150001000e0008005010602ac70280c30279000600080d9087a56d40028001001e03640058c508003001400080031436004c1568019032600ac84d8039005a024c4d2402d800a0ab400181930b4617e4000802d000e46ac09d925304ba27844ff8101033a093c9ba87030dae00d2015c005000600b400086c10fde214c9e08f9f2b6e031c01589a48073001400089bb040a000c50d8013055a0e340164019800a000450d8013055a17e4001802d09be0c0406f89a480270014001802d0002286c26f8013134a56dc33988530fee00141018003005a137c00081610a92263c3d695ed0bfa26ea009c005000600b400086c1143605dc0c985af0e4e216442d88070fea004c9e080dd018e00ac3698fed032a1bf2009c005000600b436080388003001402180030026064c1e7802d081e582418f885d10be006480587d100024e944d18007287e26e2000c005000600b4b04885d20160c7c00c86c100020c4c19280130326112c9d28051133e001c0424051800a4114030899a808700140018013032600b498b96088027010c002801321ae042a021c005002657b40f782ac80270014001802d063e0064b04885f0fa20c943b383130026010c6cd89ca808700144d84013800a004c08689c8802700144e6400381a60014021800300320284354805104621424361801280a300140288043000600643618013101608040ad4051808602840184043800a01440534041800a02aa014d1f90085000e03f800500f2034c0148003089602a471c805d092a01bc99d81c72a8a1d0c05291f701ca0104046954d0861017602e80a101a600c635480308153034c053c6a9014d01e603f80a101a600a400180370e6248dc91480790b1614f4054846f068a19a2054c0290d12028406986a900a900a600280d301421aa402e802900a208c202ec11b00b9029e00282ad0142038c1a18f3481430014001801503660014001840f0142006480794130116266a050c31f0005027e06e809d81c61aa40618f488137030c79a402180fe038c354834303b60462001c0050042026c00189ce8137054c04d818301a6013a010c0210133034c02cc0d900b1008606980050132263c07280050146) (q (ReplayFast.packedGroup 4 0x35bc45090ac801b0724a488001083a0f4c93290ac801303741f68007800204a40008007001a005c0928019039201ac00491ff002a03640018ec51ff61a6c1b04015802e00640e4800d00021074af080f1109a360c07686390de64b143248067019209848a192b8801300340548001024a001c00a80092bc2036400fc0d300ed00260018001024a001c2d7800d0392002200cc0030002005c09280070b5e003400a81c901ba0064004c0091d7d006600a80dd000e0004006801703920234af0931d0309005e0e4808d002e0002006c001039202340068017807e003c0bd400d8006001c0e4800d002a03742d780170002049484c92170c5e036421e80ed01a60bfc05e805d02de033c73a400d8002005c006843720261bf200bc129000100560e480408027000404786d31a6e035472f4007800204a406c843b024202b41ca808680030064001800100562d32000c03d0002504c00940018032504c00380008023000c01780da800b028c35480108007000ca098004800700640128027003e005c012802700a6038c00a8003044e00a402f844700421aa40e582b3025e00cc03840298006010c98840278006005c0218227005a038c061802700be4c42013c0e3044e000c021844700421aa41598e8b00aa00cc0688070802f005c04b8192802f) (ReplayFast.packedGroup 3 0x4c94316801d00da3b1200ed0a50129006e000800d285210dc9cb8121035e154c10581c9083e114c67b8405115a02ac05740198efe007200ac3d10029005e37e8f12802b1bf40008009024a006a007d329000100360009329001a000c0008009024a00ac561400d800600342d78009000e3abc6f18083006a03745a4824516a900360018001001204940bc40098002036400481c902fa003c00040098002003c0048015015200041e9800d0392524486e8121003d00560e48001083a35bc004949122ee55a4023813e801b013c00640098012020c00386a90045003604180a3000e390a004c001083a0724a488009001a))) (q (ReplayFast.packedGroup 2 0x40048125001e035c00780070012073c00681c901a6028c03180a0801f001c00780d30146020c6fc400f80020024092807d001e107420f80390025003e0818000801b003c0068015002d003600d8001001a003c37e9429086e4e5c0908009024a001c0e4839100321bf40008009024a001c0e494a104be) (q (ReplayFast.packedGroup 1 0x35cc1058009024a030c05980d300fa02d4037807b26f6107400940078006001c06e8004800f00340048007000207240e080d90099000e00081270006) (ReplayFast.packedGroup 0 0x8800b0002001c090800d039210ec9cb8003000a03740e1814f02a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36082 : (runProg 6 (evenMask 217) (s36082,get4 s36082 0) p36082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s36082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,(R (R Z7850 u58 58) u64 64),(R u1 Z3 1)⟩,⟨Z618,Z4828,Z618,Z618⟩,⟨(R u93 Z1494 93),Z5425,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z6790 u16 16) u58 58) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z158,(R Z4020 u103 103),Z158,Z158⟩,⟨(R u24 Z990 24),Z4961,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1763 u106 106),Z5602,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2603 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,(R Z4272 u84 84),Z300,Z300⟩,⟨Z1200,Z5103,Z1200,Z1200⟩,⟨(R u104 Z1954 104),Z6082,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7419 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z510 u106 106),Z4733,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1383,Z5241,Z1383,Z1383⟩,⟨Z2231,Z6426,Z2231,Z2231⟩,⟨Z3434,(R Z7558 u58 58),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z720 u80 80),(R Z4860 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),Z5455,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u104 Z2478 104),Z6829,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z185,(R Z4092 u103 103),Z185,Z185⟩,⟨(R u24 Z1006 24),Z4991,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1822,Z5663,Z1822,Z1822⟩,⟨(R (R Z2675 u120 120) u124 124),Z7131,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z340,Z4350,Z340,Z340⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5129,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R Z1999 u40 40),Z6154,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R Z7449 u16 16) u80 80),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨Z542,Z4755,Z542,Z542⟩,⟨Z1409,Z5298,Z1409,Z1409⟩,⟨(R u60 Z2250 60),Z6562,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3498,(R Z7694 u58 58),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4912,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5512,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z6864,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4148,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1101,Z5042,Z1101,Z1101⟩,⟨Z1852,Z5756,Z1852,Z1852⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7277 u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u104 Z392 104),Z4450,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1328,(R Z5167 u103 103),Z1328,Z1328⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6242,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7474 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z561,(R Z4776 u103 103),Z561,Z561⟩,⟨Z1425,(R Z5334 u84 84),Z1425,Z1425⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6662 u58 58),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3579,(R Z7751 u58 58),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z932 u84 84),(R Z4938 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5545,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R (R (R Z6943 u16 16) u58 58) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z284,Z4202,Z284,Z284⟩,⟨Z1146,(R Z5077 u84 84),Z1146,Z1146⟩,⟨(R u45 Z1885 45),Z6002,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u56 Z2841 56),Z7347,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u42 Z472 42),Z4567,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1353,Z5212,Z1353,Z1353⟩,⟨Z2209,(R (R Z6341 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3353,Z7494,Z3353,Z3353⟩⟩,⟨⟨(R Z590 u16 16),Z4802,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5365 u84 84) u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z6742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3644,(R Z7786 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4833,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z5433,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6795,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z162,Z4031,Z162,Z162⟩,⟨(R u24 Z994 24),Z4969,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1789,Z5612,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z314,(R Z4280 u84 84),Z314,Z314⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5107 u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u104 Z1962 104),(R Z6098 u64 64),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z3037 127),(R (R Z7434 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z518,Z4737,Z518,Z518⟩,⟨Z1389,Z5249,Z1389,Z1389⟩,⟨Z2237,Z6442,Z2237,Z2237⟩,⟨Z3455,(R Z7587 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z745 u16 16),Z4871,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1553,Z5464,Z1553,Z1553⟩,⟨(R u49 Z2498 49),(R Z6838 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4123,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1042,Z5002,Z1042,Z1042⟩,⟨Z1832,Z5675,Z1832,Z1832⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7173 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z349 u103 103),Z4374,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5138,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u104 Z2067 104),Z6170,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z546,Z4759,Z546,Z546⟩,⟨Z1413,(R Z5316 u84 84),Z1413,Z1413⟩,⟨(R u42 Z2255 42),Z6582,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3505,Z7718,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4921 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5521,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2521 113),(R Z6871 u58 58),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z261,Z4156,Z261,Z261⟩,⟨(R u24 Z1111 24),Z5060,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1856 104),(R Z5791 u103 103),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2770,(R (R Z7298 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),(R Z4481 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,(R Z5195 u84 84),Z1335,Z1335⟩,⟨(R u42 Z2145 42),Z6278,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3317,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z565,(R Z4785 u84 84),Z565,Z565⟩,⟨(R u60 Z1429 60),(R Z5342 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2302 45),(R Z6690 u58 58),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3613,(R Z7758 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3983,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,(R Z4942 u84 84),Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5554,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z6952,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z288,Z4219,Z288,Z288⟩,⟨(R u24 Z1155 24),(R Z5082 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1917 109),(R Z6018 u58 58),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7391 u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u42 Z479 42),(R Z4591 u103 103),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1357,Z5217,Z1357,Z1357⟩,⟨Z2213,Z6362,Z2213,Z2213⟩,⟨Z3366,(R Z7500 u64 64),Z3366,Z3366⟩⟩,⟨⟨Z600,Z4807,Z600,Z600⟩,⟨(R u29 Z1469 29),(R Z5377 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z6769,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3652,(R Z7820 u58 58),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z671,(R Z4841 u103 103),Z671,Z671⟩,⟨(R u29 Z1505 29),Z5438,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6803 u58 58),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z166,Z4052,Z166,Z166⟩,⟨Z998,Z4974,Z998,Z998⟩,⟨(R Z1812 u103 103),(R Z5626 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),(R (R (R Z7079 u16 16) u58 58) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,Z4316,Z320,Z320⟩,⟨(R u24 Z1209 24),Z5116,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 Z1966 104),Z6114,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z3044 127),(R (R Z7439 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z525,Z4741,Z525,Z525⟩,⟨Z1394,Z5259,Z1394,Z1394⟩,⟨Z2241,Z6510,Z2241,Z2241⟩,⟨Z3462,Z7618,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z750,Z4904,Z750,Z750⟩,⟨(R u29 Z1564 29),Z5475,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6843,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4131,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z5007,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1839 u40 40),Z5711,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z4422,Z353,Z353⟩,⟨(R u93 Z1281 93),Z5143,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),Z6194,(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨(R u127 Z3242 127),(R (R Z7459 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z551,(R Z4768 u84 84),Z551,Z551⟩,⟨(R u60 Z1417 60),(R Z5321 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2259 60),Z6594,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3546,(R Z7730 u58 58),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z894,Z4925,Z894,Z894⟩,⟨Z1645,Z5526,Z1645,Z1645⟩,⟨(R u49 Z2528 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z4168,Z270,Z270⟩,⟨Z1128,Z5064,Z1128,Z1128⟩,⟨Z1860,Z5958,Z1860,Z1860⟩,⟨(R Z2783 u120 120),(R (R Z7303 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4519,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R Z5199 u84 84),Z1343,Z1343⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z6306 u16 16) u80 80),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z3331,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z573,(R Z4789 u84 84),Z573,Z573⟩,⟨(R u60 Z1433 60),(R Z5347 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6706 u58 58) u64 64),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3619,Z7777,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3992,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z979,Z4952,Z979,Z979⟩,⟨(R u42 Z1723 42),Z5587,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2578 49),Z6995,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z292,Z4235,Z292,Z292⟩,⟨Z1187,Z5090,Z1187,Z1187⟩,⟨Z1931,Z6038,Z1931,Z1931⟩,⟨(R u113 Z2933 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z496,Z4603,Z496,Z496⟩,⟨Z1362,Z5226,Z1362,Z1362⟩,⟨Z2219,Z6382,Z2219,Z2219⟩,⟨Z3378,Z7546,Z3378,Z3378⟩⟩,⟨⟨Z607,Z4815,Z607,Z607⟩,⟨(R u93 Z1484 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R (R Z6780 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3672,(R Z7830 u58 58),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z714,Z4850,Z714,Z714⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5446 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u104 Z2469 104),Z6812,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z176,Z4087,Z176,Z176⟩,⟨(R u24 Z1002 24),Z4982,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1817 u103 103),Z5654,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7089,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z329,Z4334,Z329,Z329⟩,⟨(R u24 Z1213 24),Z5121,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1990,Z6134,Z1990,Z1990⟩,⟨(R u60 Z3062 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z534,Z4751,Z534,Z534⟩,⟨Z1404,(R Z5277 u103 103),Z1404,Z1404⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6546,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨Z3488,(R Z7629 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z773 u80 80),Z4908,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z5494,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z6850,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4144,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1088 93),Z5023,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,Z5720,Z1848,Z1848⟩,⟨(R Z2731 u125 125),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4437 u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1293 93),(R Z5157 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),Z6218,(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,⟨(R u127 Z3255 127),(R (R Z7470 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z557,Z4772,Z557,Z557⟩,⟨Z1421,(R Z5329 u84 84),Z1421,Z1421⟩,⟨Z2275,(R Z6642 u58 58),Z2275,Z2275⟩,⟨Z3570,Z7736,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,(R Z4929 u103 103),Z927,Z927⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5534 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z4194,Z277,Z277⟩,⟨(R Z1142 u88 88),(R Z5073 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1864,Z5978,Z1864,Z1864⟩,⟨(R u56 Z2797 56),Z7314,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z460,Z4535,Z460,Z460⟩,⟨Z1348,Z5208,Z1348,Z1348⟩,⟨Z2198,(R (R Z6326 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3339,(R (R (R Z7486 u16 16) u58 58) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z580,(R Z4794 u84 84),Z580,Z580⟩,⟨Z1451,(R Z5357 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z6734,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3635,(R Z7781 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4007,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z984 u84 84),Z4956,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1759 u106 106),Z5593,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2589 49),Z7027,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z296,(R Z4260 u84 84),Z296,Z296⟩,⟨(R Z1196 u88 88),(R Z5094 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6062,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7412 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z506,(R Z4628 u103 103),Z506,Z506⟩,⟨Z1374,Z5236,Z1374,Z1374⟩,⟨Z2224,Z6406,Z2224,Z2224⟩,⟨Z3410,Z7552,Z3410,Z3410⟩⟩,⟨⟨(R Z614 u80 80),Z4820,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),Z5420,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3679,(R Z7840 u58 58),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4829,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z5426,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z159,Z4025,Z159,Z159⟩,⟨Z991,Z4966,Z991,Z991⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,(R Z4274 u84 84),Z308,Z308⟩,⟨(R u24 Z1202 24),Z5104,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨Z2999,(R (R (R Z7420 u16 16) u58 58) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z511 u106 106),Z4734,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1384,Z5242,Z1384,Z1384⟩,⟨Z2232,Z6430,Z2232,Z2232⟩,⟨Z3451,(R (R Z7565 u58 58) u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z721 u80 80),Z4862,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5456 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),Z6830,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z188 u84 84),Z4099,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1007 24),Z4993,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1826,Z5667,Z1826,Z1826⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7152,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z343,Z4351,Z343,Z343⟩,⟨(R u24 Z1218 24),(R Z5130 u103 103),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2000 u40 40),(R Z6158 u58 58),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7450 u16 16) u58 58) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z543,Z4756,Z543,Z543⟩,⟨Z1410,(R Z5313 u84 84),Z1410,Z1410⟩,⟨(R u60 Z2252 60),(R Z6566 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3500,Z7698,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4913 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5513 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2517 113),(R Z6868 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4151,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1106 24),(R Z5057 u84 84),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1853,(R Z5763 u103 103),Z1853,Z1853⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7278,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4451,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1329 u58 58),Z5178,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u109 Z2121 109),Z6254,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7475 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z562,Z4778,Z562,Z562⟩,⟨(R u60 Z1426 60),(R Z5335 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6666,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3589,(R Z7753 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3973,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z933 u84 84),(R Z4939 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z4211,Z285,Z285⟩,⟨(R Z1147 u88 88),(R Z5078 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1886 45),Z6006,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7380 u58 58),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u42 Z475 42),Z4568,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1354,Z5213,Z1354,Z1354⟩,⟨Z2210,(R (R Z6342 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3355,Z7495,Z3355,Z3355⟩⟩,⟨⟨Z593,Z4803,Z593,Z593⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5367 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3645,(R Z7793 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4838,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z5434,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6799,Z2435,Z2435⟩⟩,⟨⟨Z163,Z4032,Z163,Z163⟩,⟨(R u24 Z995 24),Z4970,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1799,(R Z5617 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z315,(R Z4292 u84 84),Z315,Z315⟩,⟨(R u24 Z1206 24),Z5109,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 Z1963 104),Z6102,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 Z3038 127),(R (R Z7435 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z519,Z4738,Z519,Z519⟩,⟨Z1390,(R Z5250 u103 103),Z1390,Z1390⟩,⟨Z2238,(R Z6446 u64 64),Z2238,Z2238⟩,⟨Z3456,Z7612,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),(R Z4877 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),Z5467,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6839,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4124,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u29 Z1044 29),Z5003,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,Z5693,Z1833,Z1833⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7191 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z350 u103 103),Z4378,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1222 24),Z5139,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 Z2069 104),(R (R Z6174 u16 16) u80 80),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z547,(R Z4760 u103 103),Z547,Z547⟩,⟨Z1414,(R Z5317 u84 84),Z1414,Z1414⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6586,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3506,(R Z7720 u58 58),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4922,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5522,Z1606,Z1606⟩,⟨Z2522,Z6872,Z2522,Z2522⟩⟩,⟨⟨Z262,(R Z4159 u103 103),Z262,Z262⟩,⟨Z1114,Z5061,Z1114,Z1114⟩,⟨(R u104 Z1857 104),Z5802,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2779,(R (R Z7300 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),Z4515,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,(R Z5196 u84 84),Z1336,Z1336⟩,⟨(R u42 Z2151 42),(R Z6282 u58 58),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3319,(R (R Z7479 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z567,(R Z4786 u84 84),Z567,Z567⟩,⟨Z1430,(R Z5343 u84 84),Z1430,Z1430⟩,⟨(R u45 Z2303 45),Z6694,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3614,Z7759,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z957,(R (R Z4944 u84 84) u103 103),Z957,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,Z6987,Z2574,Z2574⟩⟩,⟨⟨Z289,(R Z4223 u103 103),Z289,Z289⟩,⟨(R u24 Z1158 24),(R Z5083 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1920 u103 103),Z6022,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2921 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z486,(R Z4592 u103 103),Z486,Z486⟩,⟨Z1358,Z5222,Z1358,Z1358⟩,⟨Z2214,Z6366,Z2214,Z2214⟩,⟨Z3372,Z7516,Z3372,Z3372⟩⟩,⟨⟨Z601,Z4808,Z601,Z601⟩,⟨(R u29 Z1471 29),(R Z5384 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2359 109),Z6772,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3654,(R Z7822 u64 64),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z692 u16 16),Z4843,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),Z5443,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R Z6805 u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z167,Z4062,Z167,Z167⟩,⟨Z999,Z4979,Z999,Z999⟩,⟨(R Z1813 u103 103),(R Z5627 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,(R (R Z7080 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z321,Z4322,Z321,Z321⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5117,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1968,Z6118,Z1968,Z1968⟩,⟨(R Z3049 u124 124),(R (R (R Z7441 u16 16) u58 58) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z528,(R Z4743 u103 103),Z528,Z528⟩,⟨Z1395,(R Z5260 u103 103),Z1395,Z1395⟩,⟨Z2242,(R Z6522 u58 58),Z2242,Z2242⟩,⟨Z3463,(R Z7620 u58 58),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z767,(R Z4905 u84 84),Z767,Z767⟩,⟨(R u29 Z1565 29),Z5476,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6846,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4132,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1077 93),(R Z5013 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1845 104),Z5712,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2719 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z4426,Z354,Z354⟩,⟨(R u93 Z1286 93),Z5148,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6198,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u127 Z3244 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z554,Z4769,Z554,Z554⟩,⟨Z1418,(R Z5322 u84 84),Z1418,Z1418⟩,⟨(R u60 Z2261 60),(R Z6598 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3564,(R (R Z7731 u58 58) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z906,Z4926,Z906,Z906⟩,⟨(R (R Z1653 u80 80) u88 88),Z5527,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6894,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z273,Z4171,Z273,Z273⟩,⟨Z1131,(R Z5065 u103 103),Z1131,Z1131⟩,⟨(R u104 Z1861 104),Z5962,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (R Z7304 u16 16) u58 58) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4521 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,(R (R Z5200 u84 84) u103 103),Z1344,Z1344⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z6310 u16 16) u80 80),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z3333,(R (R (R Z7483 u16 16) u58 58) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z574,(R Z4790 u84 84),Z574,Z574⟩,⟨Z1440,(R Z5352 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3620,Z7778,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,Z4953,Z980,Z980⟩,⟨Z1735,Z5588,Z1735,Z1735⟩,⟨(R u49 Z2579 49),Z7003,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z293,(R Z4254 u84 84),Z293,Z293⟩,⟨Z1190,Z5091,Z1190,Z1190⟩,⟨Z1943,(R (R Z6042 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2934 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z497,Z4604,Z497,Z497⟩,⟨Z1368,(R Z5227 u103 103),Z1368,Z1368⟩,⟨Z2220,Z6386,Z2220,Z2220⟩,⟨Z3382,Z7547,Z3382,Z3382⟩⟩,⟨⟨Z611,Z4816,Z611,Z611⟩,⟨(R u93 Z1485 93),(R Z5403 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3674,(R (R Z7831 u58 58) u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z715,(R Z4851 u103 103),Z715,Z715⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5448,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u104 Z2472 104),Z6813,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z178,Z4088,Z178,Z178⟩,⟨Z1003,(R Z4983 u103 103),Z1003,Z1003⟩,⟨Z1818,(R Z5655 u103 103),Z1818,Z1818⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7101,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z331,Z4336,Z331,Z331⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5122,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1995,Z6142,Z1995,Z1995⟩,⟨(R u60 Z3072 60),(R (R Z7446 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z536,(R Z4752 u84 84),Z536,Z536⟩,⟨Z1406,Z5279,Z1406,Z1406⟩,⟨(R u42 Z2246 42),Z6550,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3489,(R (R Z7631 u58 58) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z774 u80 80),Z4909,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z5509,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),Z6851,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4145,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1091,Z5024,Z1091,Z1091⟩,⟨(R u104 Z1849 104),(R Z5726 u103 103),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2734,Z7239,Z2734,Z2734⟩⟩,⟨⟨Z380,(R Z4439 u103 103),Z380,Z380⟩,⟨Z1304,Z5159,Z1304,Z1304⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z6222 u58 58),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R (R Z7471 u16 16) u58 58) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z558,Z4773,Z558,Z558⟩,⟨(R u60 Z1422 60),(R Z5330 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2277,Z6646,Z2277,Z2277⟩,⟨Z3572,(R Z7740 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,Z4931,Z929,Z929⟩,⟨(R (R Z1657 u80 80) u88 88),Z5536,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z4195,Z281,Z281⟩,⟨(R Z1143 u88 88),(R Z5074 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1868,Z5986,Z1868,Z1868⟩,⟨(R u127 Z2828 127),Z7326,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z465,Z4536,Z465,Z465⟩,⟨Z1349,Z5209,Z1349,Z1349⟩,⟨Z2199,(R (R Z6330 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3341,(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z581,Z4799,Z581,Z581⟩,⟨(R Z1460 u84 84),(R Z5358 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2318 109),Z6735,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3639,Z7782,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z985 u84 84),Z4957,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1760 u106 106),Z5598,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2590 49),(R Z7028 u58 58),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z297,(R Z4262 u84 84),Z297,Z297⟩,⟨(R Z1197 u88 88),Z5096,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1949 u46 46),Z6066,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7416 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4631 u103 103),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1377,Z5237,Z1377,Z1377⟩,⟨Z2225,Z6410,Z2225,Z2225⟩,⟨Z3422,(R Z7554 u58 58),Z3422,Z3422⟩⟩,⟨⟨Z615,Z4821,Z615,Z615⟩,⟨(R u93 Z1490 93),Z5421,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3680,(R (R Z7841 u58 58) u64 64),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4830 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5431,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z160,Z4027,Z160,Z160⟩,⟨Z992,Z4967,Z992,Z992⟩,⟨Z1770,(R Z5609 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2605 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,(R Z4276 u84 84),Z309,Z309⟩,⟨(R u24 Z1203 24),Z5105,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1960,(R Z6090 u58 58),Z1960,Z1960⟩,⟨(R u60 Z3003 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z512,(R Z4735 u84 84),Z512,Z512⟩,⟨Z1385,Z5247,Z1385,Z1385⟩,⟨Z2235,Z6434,Z2235,Z2235⟩,⟨Z3452,Z7582,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z722,Z4863,Z722,Z722⟩,⟨(R u93 Z1532 93),Z5458,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6833,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z189,Z4100,Z189,Z189⟩,⟨(R u24 Z1008 24),Z4996,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1827,(R Z5672 u103 103),Z1827,Z1827⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7157 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z347,Z4352,Z347,Z347⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5132,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2001 u40 40),Z6162,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨Z544,Z4757,Z544,Z544⟩,⟨Z1411,(R Z5314 u84 84),Z1411,Z1411⟩,⟨(R u42 Z2253 42),Z6574,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3501,Z7699,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4915,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5515,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),Z6869,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z4152,Z244,Z244⟩,⟨(R u24 Z1107 24),Z5058,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1854,Z5774,Z1854,Z1854⟩,⟨(R u56 Z2750 56),(R (R Z7291 u58 58) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4452,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1330 u58 58),(R Z5193 u84 84),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u109 Z2122 109),Z6258,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3300 127),(R (R (R Z7476 u16 16) u58 58) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z563,Z4779,Z563,Z563⟩,⟨Z1427,(R Z5340 u84 84),Z1427,Z1427⟩,⟨(R Z2293 u124 124),(R Z6670 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3591,Z7754,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3975,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z934,(R Z4940 u84 84),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,Z4215,Z286,Z286⟩,⟨Z1148,(R Z5079 u84 84),Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z6010,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7382 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u42 Z477 42),Z4571,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1355,(R Z5214 u103 103),Z1355,Z1355⟩,⟨Z2211,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2211,Z2211⟩,⟨Z3357,Z7496,Z3357,Z3357⟩⟩,⟨⟨Z594,Z4804,Z594,Z594⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5368 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),Z6758,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3649,(R (R Z7795 u58 58) u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4839,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5435 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),Z6800,(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z164,Z4050,Z164,Z164⟩,⟨(R u24 Z996 24),(R Z4971 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1800,Z5619,Z1800,Z1800⟩,⟨(R u113 Z2615 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z316,(R Z4296 u84 84),Z316,Z316⟩,⟨(R u24 Z1207 24),Z5110,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 Z1964 104),Z6106,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u127 Z3042 127),(R (R Z7437 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z522,Z4739,Z522,Z522⟩,⟨Z1391,Z5253,Z1391,Z1391⟩,⟨Z2239,Z6494,Z2239,Z2239⟩,⟨Z3458,(R Z7615 u58 58),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),(R Z4878 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),Z5468,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6841,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4126 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1065,(R Z5004 u103 103),Z1065,Z1065⟩,⟨Z1834,Z5708,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4379,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1254,(R Z5140 u103 103),Z1254,Z1254⟩,⟨(R u104 Z2071 104),Z6178,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z548,Z4762,Z548,Z548⟩,⟨Z1415,(R Z5318 u84 84),Z1415,Z1415⟩,⟨(R u42 Z2257 42),(R Z6589 u58 58),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3524,(R Z7722 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4923,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5523,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6873 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,(R Z4160 u103 103),Z263,Z263⟩,⟨Z1120,Z5062,Z1120,Z1120⟩,⟨Z1858,(R Z5823 u103 103),Z1858,Z1858⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7301 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4516,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,(R Z5197 u84 84),Z1337,Z1337⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z6294 u16 16) u80 80),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨Z3320,(R (R (R Z7480 u16 16) u58 58) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z568,(R Z4787 u84 84),Z568,Z568⟩,⟨(R u60 Z1431 60),(R (R Z5344 u84 84) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2305 45),(R Z6698 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3615,(R Z7765 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3986 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z959,(R Z4946 u84 84),Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5561 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R Z6989 u58 58),Z2575,Z2575⟩⟩,⟨⟨Z290,(R Z4224 u103 103),Z290,Z290⟩,⟨Z1167,Z5088,Z1167,Z1167⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨(R u113 Z2927 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z488,Z4599,Z488,Z488⟩,⟨Z1359,Z5223,Z1359,Z1359⟩,⟨Z2217,Z6374,Z2217,Z2217⟩,⟨Z3373,Z7517,Z3373,Z3373⟩⟩,⟨⟨Z605,Z4813,Z605,Z605⟩,⟨(R u29 Z1473 29),(R Z5385 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2364 109),Z6773,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3656,(R Z7824 u58 58),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4844,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5444,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z6807,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z172,Z4070,Z172,Z172⟩,⟨(R u24 Z1000 24),Z4980,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1814 u103 103),Z5638,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z323,Z4326,Z323,Z323⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5118,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1969,Z6126,Z1969,Z1969⟩,⟨(R u60 Z3060 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z530,Z4745,Z530,Z530⟩,⟨Z1396,Z5262,Z1396,Z1396⟩,⟨(R u42 Z2243 42),Z6534,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3464,Z7621,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z771 u80 80),Z4906,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5482 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R Z6847 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4136,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1082 93),Z5016,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,(R Z5717 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2720 113),(R (R (R Z7199 u16 16) u58 58) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4427,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1287 93),Z5151,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u104 (R Z2079 u103 103) 104) u120 120),Z6206,(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R u104 (R Z2079 u103 103) 104) u120 120)⟩,⟨(R u127 Z3245 127),(R (R Z7468 u16 16) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z555,Z4770,Z555,Z555⟩,⟨Z1419,(R Z5327 u84 84),Z1419,Z1419⟩,⟨(R u60 Z2262 60),Z6630,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3566,Z7734,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z907,Z4927,Z907,Z907⟩,⟨(R Z1654 u88 88),Z5532,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2532 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z275,Z4172,Z275,Z275⟩,⟨Z1139,Z5067,Z1139,Z1139⟩,⟨(R u104 Z1862 104),(R (R Z5970 u16 16) u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7305 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z455,(R Z4523 u103 103),Z455,Z455⟩,⟨Z1345,(R Z5202 u84 84),Z1345,Z1345⟩,⟨Z2189,(R (R Z6314 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3335,(R (R Z7484 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z575,(R (R Z4791 u84 84) u103 103),Z575,Z575⟩,⟨Z1442,(R Z5353 u84 84),Z1442,Z1442⟩,⟨(R u109 Z2314 109),Z6724,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3632,(R Z7779 u58 58),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z981,Z4954,Z981,Z981⟩,⟨Z1751,Z5589,Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z7017,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z294,(R Z4256 u84 84),Z294,Z294⟩,⟨Z1193,Z5092,Z1193,Z1193⟩,⟨(R (R Z1945 u40 40) u46 46),Z6046,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u113 Z2939 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z499,(R Z4625 u103 103),Z499,Z499⟩,⟨Z1369,Z5229,Z1369,Z1369⟩,⟨Z2222,(R Z6390 u58 58),Z2222,Z2222⟩,⟨Z3384,(R Z7549 u58 58),Z3384,Z3384⟩⟩,⟨⟨(R Z612 u80 80),Z4817,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z5418,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3675,(R Z7834 u58 58),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z718 u80 80),Z4853,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),Z5449,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,(R Z6815 u58 58),Z2473,Z2473⟩⟩,⟨⟨Z180,(R Z4089 u103 103),Z180,Z180⟩,⟨Z1004,Z4985,Z1004,Z1004⟩,⟨Z1820,Z5657,Z1820,Z1820⟩,⟨(R u56 Z2647 56),(R Z7106 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z332,(R Z4338 u103 103),Z332,Z332⟩,⟨(R u24 Z1215 24),Z5127,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1996,Z6146,Z1996,Z1996⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨Z539,Z4753,Z539,Z539⟩,⟨Z1407,Z5280,Z1407,Z1407⟩,⟨(R u60 Z2248 60),Z6554,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3491,Z7688,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z776,Z4910,Z776,Z776⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5510,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2514 113),(R Z6855 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4146,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,(R Z5030 u103 103),Z1095,Z1095⟩,⟨(R u104 Z1850 104),(R Z5727 u103 103),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7245 u58 58),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u104 Z383 104),Z4446,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨Z2083,(R (R Z6234 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7472 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z559,Z4774,Z559,Z559⟩,⟨(R u60 Z1423 60),(R Z5331 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2286,Z6654,Z2286,Z2286⟩,⟨Z3575,Z7748,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z930 u84 84),Z4932,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5537,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z4196,Z282,Z282⟩,⟨(R Z1144 u88 88),(R Z5075 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,Z5990,Z1871,Z1871⟩,⟨(R u127 Z2831 127),(R Z7331 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z470,Z4555,Z470,Z470⟩,⟨Z1350,Z5210,Z1350,Z1350⟩,⟨Z2204,(R (R Z6334 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3351,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z585,Z4800,Z585,Z585⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5363 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),Z6738,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3641,Z7783,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,(R Z4017 u103 103),Z139,Z139⟩,⟨(R Z986 u84 84),(R Z4958 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1761,Z5599,Z1761,Z1761⟩,⟨(R u49 Z2591 49),(R Z7030 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z298,(R Z4265 u84 84),Z298,Z298⟩,⟨(R Z1198 u88 88),Z5097,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1951 104),Z6074,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7417 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4632 u103 103),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1380,Z5238,Z1380,Z1380⟩,⟨Z2229,Z6414,Z2229,Z2229⟩,⟨Z3427,Z7555,Z3427,Z3427⟩⟩,⟨⟨(R Z616 u80 80),Z4826,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1491 93),Z5422,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2397 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3682,(R Z7845 u64 64),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4832,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1500,Z5432,Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z6793,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z161,Z4028,Z161,Z161⟩,⟨Z993,Z4968,Z993,Z993⟩,⟨Z1788,Z5611,Z1788,Z1788⟩,⟨(R u113 Z2612 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z310,(R Z4278 u84 84),Z310,Z310⟩,⟨(R u24 Z1204 24),Z5106,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 Z1961 104),Z6094,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u60 Z3009 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z513,Z4736,Z513,Z513⟩,⟨Z1388,Z5248,Z1388,Z1388⟩,⟨Z2236,(R Z6438 u58 58),Z2236,Z2236⟩,⟨Z3454,Z7583,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z724,Z4870,Z724,Z724⟩,⟨(R u93 Z1534 93),Z5459,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),Z6834,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4103,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1009,Z4997,Z1009,Z1009⟩,⟨Z1828,Z5674,Z1828,Z1828⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7169 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z348 u103 103),Z4369,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5133,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R Z2002 u40 40),(R Z6166 u64 64),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z545,Z4758,Z545,Z545⟩,⟨Z1412,(R Z5315 u84 84),Z1412,Z1412⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6578,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3503,(R Z7715 u58 58),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4916,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5516,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2519 113),Z6870,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z4155,Z247,Z247⟩,⟨(R u24 Z1108 24),Z5059,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1855 104),(R Z5790 u103 103),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 Z2754 62),(R (R Z7296 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z429,Z4471,Z429,Z429⟩,⟨(R Z1333 u58 58),(R Z5194 u84 84),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2133 u106 106),Z6270,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7477 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z564,(R Z4784 u84 84),Z564,Z564⟩,⟨(R u60 Z1428 60),(R Z5341 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6674,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3594,(R Z7756 u58 58),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3980,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,(R Z4941 u84 84),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5553,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6948,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z287,Z4216,Z287,Z287⟩,⟨(R u24 Z1154 24),(R (R Z5080 u84 84) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1906 109),Z6014,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7383,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u42 Z478 42),Z4572,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1356,Z5216,Z1356,Z1356⟩,⟨Z2212,Z6350,Z2212,Z2212⟩,⟨Z3359,(R Z7498 u58 58),Z3359,Z3359⟩⟩,⟨⟨Z599,(R Z4805 u103 103),Z599,Z599⟩,⟨(R u29 Z1468 29),(R Z5376 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6764 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3651,Z7818,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4840,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5437,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),Z6801,(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩⟩,⟨⟨Z165,Z4051,Z165,Z165⟩,⟨Z997,Z4973,Z997,Z997⟩,⟨Z1811,Z5620,Z1811,Z1811⟩,⟨(R u113 Z2616 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z318,Z4314,Z318,Z318⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5115,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u104 Z1965 104),(R (R Z6110 u16 16) u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u127 Z3043 127),(R (R Z7438 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z524,Z4740,Z524,Z524⟩,⟨Z1393,Z5258,Z1393,Z1393⟩,⟨Z2240,Z6498,Z2240,Z2240⟩,⟨Z3460,(R Z7617 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),Z4889,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5473 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6842,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,(R Z4128 u84 84),Z194,Z194⟩,⟨(R u93 Z1070 93),Z5006,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,(R Z5709 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4392 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),Z5142,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2074 104),Z6182,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R (R Z7458 u16 16) u58 58) u80 80),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨Z550,Z4763,Z550,Z550⟩,⟨Z1416,(R (R Z5319 u84 84) u103 103),Z1416,Z1416⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z6590 u58 58),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3531,(R Z7724 u58 58),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z4924,Z883,Z883⟩,⟨Z1639,(R Z5524 u103 103),Z1639,Z1639⟩,⟨(R u49 Z2526 49),(R Z6877 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z4167,Z267,Z267⟩,⟨Z1127,Z5063,Z1127,Z1127⟩,⟨Z1859,Z5954,Z1859,Z1859⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7302 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4518,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R Z5198 u84 84),Z1341,Z1341⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z6298 u16 16) u80 80),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z3325,(R (R Z7481 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z569,(R Z4788 u84 84),Z569,Z569⟩,⟨(R u60 Z1432 60),(R Z5346 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2306 45),(R Z6702 u58 58),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3618,Z7776,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3988 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,(R Z4947 u84 84),Z960,Z960⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6992,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z291,Z4231,Z291,Z291⟩,⟨Z1186,Z5089,Z1186,Z1186⟩,⟨Z1930,Z6034,Z1930,Z1930⟩,⟨(R u113 Z2928 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z491,Z4602,Z491,Z491⟩,⟨Z1360,Z5224,Z1360,Z1360⟩,⟨Z2218,Z6378,Z2218,Z2218⟩,⟨Z3375,Z7533,Z3375,Z3375⟩⟩,⟨⟨Z606,Z4814,Z606,Z606⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5391 u84 84) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z6779 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3671,(R Z7826 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4849,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1508 29),Z5445,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u104 Z2466 104),Z6811,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z174,Z4079,Z174,Z174⟩,⟨(R u24 Z1001 24),Z4981,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1815,Z5653,Z1815,Z1815⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7082,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z328,Z4332,Z328,Z328⟩,⟨(R u24 Z1212 24),(R Z5119 u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1975,Z6130,Z1975,Z1975⟩,⟨(R u60 Z3061 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z531,Z4746,Z531,Z531⟩,⟨Z1401,Z5272,Z1401,Z1401⟩,⟨(R u42 Z2244 42),Z6542,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3467,(R Z7622 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z772 u80 80),Z4907,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5483 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z6849,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z218,Z4138,Z218,Z218⟩,⟨(R u93 Z1083 93),(R Z5021 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z5719,Z1847,Z1847⟩,⟨(R u113 Z2726 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4436,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1292 93),Z5152,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6210,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u127 Z3246 127),(R (R Z7469 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z556,Z4771,Z556,Z556⟩,⟨(R u60 Z1420 60),(R Z5328 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2273,Z6638,Z2273,Z2273⟩,⟨Z3569,Z7735,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,Z4928,Z926,Z926⟩,⟨(R Z1655 u80 80),Z5533,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,(R Z4190 u84 84),Z276,Z276⟩,⟨Z1140,Z5068,Z1140,Z1140⟩,⟨(R u104 Z1863 104),Z5974,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2787,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z459,Z4531,Z459,Z459⟩,⟨Z1347,(R Z5203 u84 84),Z1347,Z1347⟩,⟨Z2197,(R (R Z6322 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3337,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z579,(R Z4793 u84 84),Z579,Z579⟩,⟨Z1445,(R Z5354 u84 84),Z1445,Z1445⟩,⟨(R u109 Z2315 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3633,Z7780,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z983 u84 84),Z4955,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1754,(R Z5590 u103 103),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z7022,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z295,(R Z4258 u84 84),Z295,Z295⟩,⟨(R Z1195 u88 88),Z5093,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6050,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z2942 u125 125),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z502,(R Z4627 u103 103),Z502,Z502⟩,⟨Z1370,Z5230,Z1370,Z1370⟩,⟨Z2223,Z6394,Z2223,Z2223⟩,⟨Z3385,(R Z7551 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z613 u80 80),(R Z4818 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1487 93),Z5419,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3677,(R Z7836 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z719 u80 80),Z4854,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),Z5454,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u104 Z2475 104),(R Z6817 u64 64),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z182,(R Z4091 u103 103),Z182,Z182⟩,⟨Z1005,Z4986,Z1005,Z1005⟩,⟨Z1821,Z5658,Z1821,Z1821⟩,⟨(R u60 Z2648 60),Z7130,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z334,(R Z4340 u103 103),Z334,Z334⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5128,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z1998 u40 40),Z6150,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R Z7448 u16 16) u80 80),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨Z541,Z4754,Z541,Z541⟩,⟨Z1408,(R Z5286 u103 103),Z1408,Z1408⟩,⟨Z2249,(R Z6558 u58 58),Z2249,Z2249⟩,⟨Z3495,Z7691,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4911,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5511,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4147,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1096 24),(R Z5031 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 Z1851 104),Z5738,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7275 u58 58),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u104 Z386 104),Z4447,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1321,(R Z5166 u103 103),Z1321,Z1321⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6238,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z560,Z4775,Z560,Z560⟩,⟨Z1424,(R (R Z5332 u84 84) u103 103),Z1424,Z1424⟩,⟨(R (R Z2289 u106 106) u124 124),Z6658,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3578,Z7749,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z931 u84 84),(R Z4937 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5542,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z4200,Z283,Z283⟩,⟨(R Z1145 u88 88),(R Z5076 u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1873 45),Z5994,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7346,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z471,(R Z4560 u103 103),Z471,Z471⟩,⟨Z1352,Z5211,Z1352,Z1352⟩,⟨Z2207,(R (R (R Z6338 u16 16) u58 58) u80 80),Z2207,Z2207⟩,⟨Z3352,Z7490,Z3352,Z3352⟩⟩,⟨⟨(R Z588 u16 16),Z4801,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1462 u124 124),(R Z5364 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2321 109),Z6741,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3642,(R Z7784 u58 58),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,(R Z4019 u103 103),Z141,Z141⟩,⟨Z988,Z4960,Z988,Z988⟩,⟨(R Z1762 u106 106),(R Z5600 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2602 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z299,(R Z4270 u84 84),Z299,Z299⟩,⟨(R Z1199 u88 88),Z5102,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z1953 104),Z6078,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7418 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R Z509 u106 106),Z4675,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1381,(R Z5239 u103 103),Z1381,Z1381⟩,⟨Z2230,Z6422,Z2230,Z2230⟩,⟨Z3433,(R Z7556 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R Z617 u80 80),Z4827,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5423 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3684,(R (R Z7847 u58 58) u64 64),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36082 ok36082)
