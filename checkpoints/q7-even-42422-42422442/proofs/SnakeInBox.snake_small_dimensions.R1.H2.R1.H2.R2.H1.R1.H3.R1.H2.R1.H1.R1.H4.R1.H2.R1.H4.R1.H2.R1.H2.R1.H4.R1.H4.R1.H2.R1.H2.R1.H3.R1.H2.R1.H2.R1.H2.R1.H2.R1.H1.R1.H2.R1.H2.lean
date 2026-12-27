import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s21089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1671294) (lf 57349) (lf 57349)) (node (lf 131404458762415) (lf 1130533262130511942) (lf 131404458762415) (lf 131404458762415)) (node (lf 9224371956932425629850) (lf 1071986461069115448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260681)) (node (node (lf 13490266249) (lf 7896026217641687826484) (lf 13490266249) (lf 13490266249)) (node (lf 66524816023607) (lf 792723703900438542) (lf 66524816023607) (lf 66524816023607)) (lf 15369543845) (lf 3342663)) (node (node (lf 14429642899) (lf 137998104838156) (lf 14429642899) (lf 14429642899)) (node (lf 864796144030826654) (lf 82467130490902) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407344877742) (lf 1835203)) (node (node (lf 56628003266567) (lf 1071946881670430756) (lf 56628003266567) (lf 56628003266567)) (node (lf 1062962225558880396) (lf 9076861023945032040484) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 66528440393833) (lf 10604232734))) (node (node (node (lf 1409359877) (lf 7895963155152276619294) (lf 1409359877) (lf 1409359877)) (node (lf 105564995944616) (lf 1130538762373087342) (lf 105564995944616) (lf 105564995944616)) (node (lf 15101321431) (lf 9076861042636729712710) (lf 15101321431) (lf 15101321431)) (lf 3522845)) (node (node (lf 94567463469188) (lf 1135017069474971702) (lf 94567463469188) (lf 94567463469188)) (node (lf 1548467) (lf 9076689875064563744782) (lf 1548467) (lf 1548467)) (lf 16577781959) (lf 3309929)) (node (node (lf 10067542152) (lf 1130531059349127182) (lf 10067542152) (lf 10067542152)) (node (lf 614467) (lf 140747555143702) (lf 614467) (lf 614467)) (lf 2007157) (lf 109962438402088)) (node (node (lf 97318121808009) (lf 130852286480422) (lf 97318121808009) (lf 97318121808009)) (node (lf 7852433429) (lf 17180327974) (lf 7852433429) (lf 7852433429)) (lf 140754200477928) (lf 116559775957036))) (node (node (node (lf 11074183301) (lf 7896026211044618059816) (lf 11074183301) (lf 11074183301)) (node (lf 64324987297813) (lf 74770549096456) (lf 64324987297813) (lf 64324987297813)) (lf 1876163) (lf 3162411)) (node (node (lf 95668115988618) (lf 116561655349332) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362575917) (lf 96766955667476) (lf 4362575917) (lf 4362575917)) (lf 1117020815994978472) (lf 3441021)) (node (node (lf 1843359) (lf 140754333892628) (lf 1843359) (lf 1843359)) (node (lf 8412670170696942895236) (lf 140748494520356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104933028021) (lf 963870386754863158)) (node (node (lf 11745452171) (lf 138004682637422) (lf 11745452171) (lf 11745452171)) (node (lf 118211661586583) (lf 130853695766584) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345131228) (lf 13691682868))) (node (node (node (lf 13355786375) (lf 1116985075021316136) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508519) (lf 1153052355618258952) (lf 65424767508519) (lf 65424767508519)) (lf 7047258149) (lf 3350935)) (node (node (lf 10182981059645083369476) (lf 96767426232328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592311) (lf 8560181044298291658772) (lf 4362592311) (lf 4362592311)) (lf 139104127393965) (lf 12080930868)) (node (node (lf 88255274414891845003001860) (lf 1107970730551590934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127556839325892) (lf 140748494667812) (lf 127556839325892) (lf 127556839325892)) (lf 69826975031351) (lf 13422805059)) (node (node (lf 130303739076749) (lf 138004682096696) (lf 130303739076749) (lf 130303739076749)) (node (lf 23086432340) (lf 140753327489132) (lf 23086432340) (lf 23086432340)) (lf 141304157438144) (lf 13691781184)))) (node (node (node (node (lf 1138821) (lf 14228111444) (lf 1138821) (lf 1138821)) (node (lf 1071961176731410602) (lf 140754334302278) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 15101305045) (lf 1108016358136594488) (lf 15101305045) (lf 15101305045)) (lf 3195149)) (node (node (lf 2885787659) (lf 900825490670485556) (lf 2885787659) (lf 2885787659)) (node (lf 66524279119913) (lf 8560027918612425900046) (lf 66524279119913) (lf 66524279119913)) (lf 7047274535) (lf 3293529)) (node (node (lf 12282159239) (lf 1130512367516958732) (lf 12282159239) (lf 12282159239)) (node (lf 1441187619047702584) (lf 1107967979624382486) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449976937) (lf 16912449603)) (node (node (lf 88859811120685952352403462) (lf 11812429862) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 909383) (lf 1153055656032239652) (lf 909383) (lf 909383)) (lf 8121147449) (lf 105564391079976))) (node (node (node (lf 2483134469) (lf 109961767010334) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 792711608869699592) (lf 12148170899) (lf 12148170899)) (node (lf 17248821469) (lf 9076897092324469669996) (lf 17248821469) (lf 17248821469)) (lf 3473695)) (node (node (lf 918828891447050372) (lf 9298276005921082507318) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564851) (lf 1153052356020912142) (lf 1564851) (lf 1564851)) (lf 13282196222757368004648) (lf 3195253)) (node (node (lf 6241296397) (lf 738675560972320788) (lf 6241296397) (lf 6241296397)) (node (lf 1663171) (lf 8707754997987748134934) (lf 1663171) (lf 1663171)) (lf 66528305913909) (lf 963877533915988008)) (node (node (lf 96768365985928) (lf 17181925414) (lf 96768365985928) (lf 96768365985928)) (node (lf 134704470204565) (lf 1044943972181000230) (lf 134704470204565) (lf 134704470204565)) (lf 1040507) (lf 138550008840236))) (node (node (node (lf 1006706695) (lf 112163609182248) (lf 1006706695) (lf 1006706695)) (node (lf 134702322573477) (lf 140746615472136) (lf 134702322573477) (lf 134702322573477)) (lf 1892547) (lf 3408175)) (node (node (lf 10134659219) (lf 136352864649336) (lf 10134659219) (lf 10134659219)) (node (lf 499765) (lf 1062930883167961108) (lf 499765) (lf 499765)) (lf 16040943819) (lf 3359103)) (node (node (lf 303139) (lf 137998775926806) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 1044931881579905060) (lf 127008023060679) (lf 127008023060679)) (lf 139104664461493) (lf 107214598553654)) (node (node (lf 24741897609229) (lf 138005219508342) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804116066455) (lf 891820490170613828) (lf 135804116066455) (lf 135804116066455)) (lf 9335178535360133824700) (lf 136351522422836))) (node (node (node (lf 1122313) (lf 900825490133614636) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 7305649320498383061004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7852564549) (lf 3522881)) (node (node (lf 14295408773) (lf 882790748243132424) (lf 14295408773) (lf 14295408773)) (node (lf 4228309039) (lf 1153049057888632852) (lf 4228309039) (lf 4228309039)) (lf 1135037413930401964) (lf 12886237248)) (node (node (lf 125905692598437) (lf 137999715450916) (lf 125905692598437) (lf 125905692598437)) (node (lf 127556839325832) (lf 9002893903664964468772) (lf 127556839325832) (lf 127556839325832)) (lf 136905775440087) (lf 963886879429279828)) (node (node (lf 8707709976289488486540) (lf 138005219033144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1810635) (lf 1044942872669356088) (lf 1810635) (lf 1810635)) (lf 3219847) (lf 136352327729216)))) (node (node (node (node (lf 1204359) (lf 16913268860) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260750) (lf 1130537662458789992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16980353237) (lf 9003056050843736145988) (lf 16980353237) (lf 16980353237)) (lf 3162391)) (node (node (lf 13624254603) (lf 1117002670831239220) (lf 13624254603) (lf 13624254603)) (node (lf 11511308765289750364200) (lf 1071934784022036494) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 7986798663) (lf 3318163)) (node (node (lf 118209782145171) (lf 1130537656284774412) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575601) (lf 1044931880640380950) (lf 12953575601) (lf 12953575601)) (lf 202317522370664) (lf 1597566)) (node (node (lf 57727112241189) (lf 107762541953062) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430150867) (lf 127555160834086) (lf 14430150867) (lf 14430150867)) (lf 8121032761) (lf 15033761832))) (node (node (node (lf 4630814725) (lf 9297933724652820332584) (lf 4630814725) (lf 4630814725)) (node (lf 16308920467) (lf 7305586267904576503816) (lf 16308920467) (lf 16308920467)) (lf 827459) (lf 3260709)) (node (node (lf 2080497675) (lf 109964048711744) (lf 2080497675) (lf 2080497675)) (node (lf 1466539) (lf 8559964871516177481748) (lf 1466539) (lf 1466539)) (lf 136904835899593) (lf 3309943)) (node (node (lf 156136825651212) (lf 96767426330644) (lf 156136825651212) (lf 156136825651212)) (node (lf 1459212463387459588) (lf 9076861016248450646038) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 112434676557187077582258228) (lf 112163273670700)) (node (node (lf 127555161366664) (lf 138001864065092) (lf 127555161366664) (lf 127555161366664)) (node (lf 1098995421161226388) (lf 1099005860212703270) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2072701) (lf 13691633710))) (node (node (node (lf 1543626759) (lf 1117002670025932840) (lf 1543626759) (lf 1543626759)) (node (lf 134702322458773) (lf 1098975075229401096) (lf 134702322458773) (lf 134702322458773)) (lf 1925283) (lf 3424565)) (node (node (lf 14161436819) (lf 1130481580922486792) (lf 14161436819) (lf 14161436819)) (node (lf 1024061) (lf 1062946279015677972) (lf 1024061) (lf 1024061)) (lf 68726792478765) (lf 3473791)) (node (node (lf 1351843) (lf 137998776074262) (lf 1351843) (lf 1351843)) (node (lf 963880284776317062) (lf 1107982276363206692) (lf 963880284776317062) (lf 963880284776317062)) (lf 9298276040563618382004) (lf 13691846851)) (node (node (lf 11068532865973856059404) (lf 138001863180344) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1108003719927611542) (lf 1071965574777389126) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14093884496544365527102) (lf 13423263798))) (node (node (node (lf 1188972292462395396) (lf 954875282731991084) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 135252682399922) (lf 8560172032700990390284) (lf 135252682399922) (lf 135252682399922)) (lf 16443580645) (lf 3227973)) (node (node (lf 47830836371475) (lf 1130531058946473992) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341871) (lf 738672804811276310) (lf 8523341871) (lf 8523341871)) (lf 8523735143) (lf 1671203)) (node (node (lf 125906229502117) (lf 137999715598372) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772246155) (lf 8707755005684329529380) (lf 15772246155) (lf 15772246155)) (lf 135805189939383) (lf 138549404876924)) (node (node (lf 25841409253391) (lf 1130531062973005892) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827019) (lf 1062958370958917688) (lf 1827019) (lf 1827019)) (lf 3350935) (lf 14362935382)))) (node (node (node (node (lf 1335435) (lf 16912466044) (lf 1335435) (lf 1335435)) (node (lf 106114751766697) (lf 1130534364192292972) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376054815) (lf 9076861041537218084932) (lf 6376054815) (lf 6376054815)) (lf 3375389)) (node (node (lf 3020005387) (lf 954873084379824182) (lf 3020005387) (lf 3020005387)) (node (lf 516139) (lf 1044913185855307790) (lf 516139) (lf 516139)) (lf 16577798375) (lf 3342691)) (node (node (lf 1237141) (lf 138000521609230) (lf 1237141) (lf 1237141)) (node (lf 17248559281) (lf 140749300744214) (lf 17248559281) (lf 17248559281)) (lf 16443662547) (lf 86869874860062)) (node (node (lf 31338833158153) (lf 127553751547942) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929188018558074372242) (lf 108856349229094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141303956300009) (lf 98967589650476))) (node (node (node (lf 13221568645) (lf 900818892795314216) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412501) (lf 8560027915313891016712) (lf 64324987412501) (lf 64324987412501)) (lf 106994141370981130044981282) (lf 3211559)) (node (node (lf 96217938911367) (lf 13691846782) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056363) (lf 7305649324896429572116) (lf 2056363) (lf 2056363)) (lf 1117020816129425608) (lf 3219847)) (node (node (lf 10551960982613777367054) (lf 1062934734143586324) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125907840344261) (lf 891802890870767652) (lf 125907840344261) (lf 125907840344261)) (lf 139104664576213) (lf 109963243708468)) (node (node (lf 90068884478223274941366282) (lf 138004279984232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839052823) (lf 107763951239224) (lf 5839052823) (lf 5839052823)) (lf 114852565098911132447113276) (lf 136351119769646))) (node (node (node (lf 4764917767) (lf 963882481718313000) (lf 4764917767) (lf 4764917767)) (node (lf 1098977826827436180) (lf 140746615619592) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1876069) (lf 3277113)) (node (node (lf 5704425491) (lf 738675560167014408) (lf 5704425491) (lf 5704425491)) (node (lf 12685058221) (lf 1062930883168108564) (lf 12685058221) (lf 12685058221)) (lf 130307900154029) (lf 11275624488)) (node (node (lf 29140078370853) (lf 1130531059885998102) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 1044925280483213348) (lf 128106595147973) (lf 128106595147973)) (lf 2023543) (lf 117661166649411)) (node (node (lf 130304007577765) (lf 138004279394360) (lf 130304007577765) (lf 130304007577765)) (node (lf 189124053745748) (lf 1108013063494090856) (lf 189124053745748) (lf 189124053745748)) (lf 141304224555201) (lf 15033876534))) (node (node (node (lf 13490004103) (lf 864786794422992942) (lf 13490004103) (lf 13490004103)) (node (lf 35737953558581) (lf 6051207674188580175886) (lf 35737953558581) (lf 35737953558581)) (lf 15906676933) (lf 3162439)) (node (node (lf 10256632915856606773254) (lf 1130537656016338952) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575583) (lf 7305649325995941199894) (lf 12953575583) (lf 12953575583)) (lf 909359) (lf 14227767363)) (node (node (lf 8412526037914533249156) (lf 1130512369127571492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793800333) (lf 8707908128071660404772) (lf 121509793800333) (lf 121509793800333)) (lf 9150697582724241866934) (lf 13691502622)) (node (node (lf 11142328842320922066958) (lf 1130538759554515012) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 2056403) (lf 1071984262045827128) (lf 2056403) (lf 2056403)) (lf 3514795) (lf 14228750420))))) (node (node (node (node (node (lf 155653) (lf 15034122324) (lf 155653) (lf 155653)) (node (lf 131403519221903) (lf 1130534361642156102) (lf 131403519221903) (lf 131403519221903)) (node (lf 8389369941) (lf 1099008059235991608) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 900812293645844612) (lf 9150404814656219037748) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 66524279136297) (lf 738668407972724750) (lf 66524279136297) (lf 66524279136297)) (lf 1892455) (lf 3178841)) (node (node (lf 10671546503) (lf 96767426265100) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 891795194289373206) (lf 1581121) (lf 1581121)) (lf 16040935598) (lf 16644333688)) (node (node (lf 88858040197222780681601030) (lf 1130537657895387172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472097464460) (lf 1153051257985663012) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 66528440393785) (lf 94569274638376))) (node (node (node (lf 2483101701) (lf 756691607272882206) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 1130538762775740532) (lf 1466419) (lf 1466419)) (node (lf 15101321375) (lf 9076861061328427384936) (lf 15101321375) (lf 15101321375)) (lf 3359007)) (node (node (lf 112159649513604) (lf 109963377623094) (lf 112159649513604) (lf 112159649513604)) (node (lf 1548459) (lf 9003056021156922195982) (lf 1548459) (lf 1548459)) (lf 1108016365787996358) (lf 3285391)) (node (node (lf 1302683) (lf 1062934733740933134) (lf 1302683) (lf 1302683)) (node (lf 680003) (lf 8560172038198548529174) (lf 680003) (lf 680003)) (lf 68727329415221) (lf 112161461657640)) (node (node (lf 128104984289445) (lf 138004682096678) (lf 128104984289445) (lf 128104984289445)) (node (lf 64327135043605) (lf 1044942872669356070) (lf 64327135043605) (lf 64327135043605)) (lf 140754200461544) (lf 117659287601196))) (node (node (node (lf 13221666949) (lf 819747499614322728) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337380) (lf 891787497707978760) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1876131) (lf 3375405)) (node (node (lf 95668115988614) (lf 1117010368754810966) (lf 95668115988614) (lf 95668115988614)) (node (lf 532541) (lf 81367618863124) (lf 532541) (lf 532541)) (lf 1925227) (lf 3473789)) (node (node (lf 15101075615) (lf 738675561106538518) (lf 15101075615) (lf 15101075615)) (node (lf 8412670172895966150788) (lf 96768029556772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136905641205941) (lf 963877534855512118)) (node (node (lf 15772016811) (lf 134152231018612) (lf 15772016811) (lf 15772016811)) (node (lf 135804116164759) (lf 134152230699064) (lf 135804116164759) (lf 135804116164759)) (lf 9445872513900345131196) (lf 116560312827956))) (node (node (node (lf 10134610055) (lf 1134999473530830888) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508503) (lf 1153055654153191432) (lf 65424767508503) (lf 65424767508503)) (lf 7852630117) (lf 3375425)) (node (node (lf 12147925139) (lf 138000521560072) (lf 12147925139) (lf 12147925139)) (node (lf 4362592303) (lf 8707908119275567382548) (lf 4362592303) (lf 4362592303)) (lf 1135037413930598604) (lf 12080144436)) (node (node (lf 88255274414894044026257412) (lf 1130538756467507222) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 110514207752328) (lf 7305793448880598712356) (lf 110514207752328) (lf 110514207752328)) (lf 113038991888536552793096246) (lf 13423370366)) (node (node (lf 6936768500368374268044) (lf 134150821412920) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12765696389844770111562) (lf 1099009162774216814) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3162371) (lf 116561118134336)))) (node (node (node (node (lf 1335429) (lf 15034138710) (lf 1335429) (lf 1335429)) (node (lf 1071953480082866318) (lf 1062977065811017832) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 15101305037) (lf 140753461166136) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 2885804043) (lf 112163609280564) (lf 2885804043) (lf 2885804043)) (node (lf 66524816023593) (lf 8781388847497343172622) (lf 66524816023593) (lf 66524816023593)) (lf 7986864231) (lf 3342681)) (node (node (lf 14429642887) (lf 1130531059214909452) (lf 14429642887) (lf 14429642887)) (node (lf 175926223028284) (lf 96767090032662) (lf 175926223028284) (lf 175926223028284)) (lf 909421) (lf 1032227)) (node (node (lf 1384489) (lf 16845766694) (lf 1384489) (lf 1384489)) (node (lf 581647) (lf 11811618854) (lf 581647) (lf 581647)) (lf 8121131113) (lf 13691584552))) (node (node (node (lf 4630618117) (lf 9298122870339612098590) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 8781289765007005958152) (lf 16308936883) (lf 16308936883)) (node (lf 140752589668572) (lf 1153055660864077932) (lf 140752589668572) (lf 140752589668572)) (lf 3490079)) (node (node (lf 112161729912964) (lf 112163609378880) (lf 112161729912964) (lf 112161729912964)) (node (lf 1564843) (lf 6051207677487115059220) (lf 1564843) (lf 1564843)) (lf 136904835915977) (lf 3309941)) (node (node (lf 156134677839884) (lf 1130493676355878932) (lf 156134677839884) (lf 156134677839884)) (node (lf 1728707) (lf 9076689879462610255894) (lf 1728707) (lf 1728707)) (lf 68727329300533) (lf 1134999476013858856)) (node (node (lf 127555161366692) (lf 11812429880) (lf 127555161366692) (lf 127555161366692)) (node (lf 1098999269653364932) (lf 1098987168514752550) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2072827) (lf 11543756844))) (node (node (node (lf 1543577607) (lf 954873083440300072) (lf 1543577607) (lf 1543577607)) (node (lf 134702322573461) (lf 96766150508552) (lf 134702322573461) (lf 134702322573461)) (lf 1892515) (lf 3457327)) (node (node (lf 14161191059) (lf 138551887904892) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 96766955814932) (lf 8389107765) (lf 8389107765)) (lf 9224444023324234301610) (lf 3383707)) (node (node (lf 319523) (lf 96767426347030) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 1062946280089419812) (lf 118210990497927) (lf 118210990497927)) (lf 139104664330421) (lf 109964048203811)) (node (node (lf 59926403964941) (lf 17181311131) (lf 59926403964941) (lf 59926403964941)) (node (lf 1108007568553951430) (lf 1044942877501489220) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 14093884496544902529118) (lf 138550545711156))) (node (node (node (lf 1188972292462395396) (lf 963880282963492908) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93696104730989123407855638) (lf 96766418944012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852564517) (lf 3547567)) (node (node (lf 14295670933) (lf 1130511267736879112) (lf 14295670933) (lf 14295670933)) (node (lf 4228309023) (lf 9076861015148939018260) (lf 4228309023) (lf 4228309023)) (lf 9298226494919463764140) (lf 12885450816)) (node (node (lf 99517145063557) (lf 96768030367780) (lf 99517145063557) (lf 99517145063557)) (node (lf 127556839309448) (lf 9076680879959936892964) (lf 127556839309448) (lf 127556839309448)) (lf 136905775440055) (lf 963886881576763476)) (node (node (lf 8707709974640019669132) (lf 17181139000) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2056413) (lf 1062957271447273528) (lf 2056413) (lf 2056413)) (lf 3260675) (lf 138551351017536)))) (node (node (node (node (lf 1335431) (lf 1835134) (lf 1335431) (lf 1335431)) (node (lf 97318524526761) (lf 1130538761970434152) (lf 97318524526761) (lf 97318524526761)) (node (lf 16980353229) (lf 9076843027138708570180) (lf 16980353229) (lf 16980353229)) (lf 3211543)) (node (node (lf 13624270987) (lf 1135017069340753972) (lf 13624270987) (lf 13624270987)) (node (lf 11511308769138242388008) (lf 96766553161742) (lf 11511308769138242388008) (lf 11511308769138242388008)) (lf 7986798631) (lf 3514795)) (node (node (lf 100615985488007) (lf 738675560569667598) (lf 100615985488007) (lf 100615985488007)) (node (lf 17248559295) (lf 1062946279149895702) (lf 17248559295) (lf 17248559295)) (lf 1990771) (lf 864777994370547742)) (node (node (lf 31338833174537) (lf 138001863180326) (lf 31338833174537) (lf 31338833174537)) (node (lf 16309199059) (lf 134152230699046) (lf 16309199059) (lf 16309199059)) (lf 13872496543863466164280) (lf 136350717116456))) (node (node (node (lf 9463472261) (lf 7084333443002902364200) (lf 9463472261) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 738665108229881864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 827427) (lf 3309861)) (node (node (lf 25840603750407) (lf 9150548936441364922432) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466523) (lf 738671705299648532) (lf 1466523) (lf 1466523)) (lf 136904835899561) (lf 3424633)) (node (node (lf 1279072875734794252) (lf 85222083723284) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1459221259480481796) (lf 96768029409316) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 112434528969722038816768052) (lf 123156846370860)) (node (node (lf 1044931881915941000) (lf 108863463579718) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1098999269653250196) (lf 1108015258624950310) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 14020088513050675347516) (lf 116559910174766))) (node (node (node (lf 2617368583) (lf 1135017068535447592) (lf 2617368583) (lf 2617368583)) (node (lf 846776247694688404) (lf 1107982274484158472) (lf 846776247694688404) (lf 846776247694688404)) (lf 1990851) (lf 3424567)) (node (node (lf 7748434236364146507923) (lf 698139315229851656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559221) (lf 1098975076034707476) (lf 12953559221) (lf 12953559221)) (lf 8389500973) (lf 3506559)) (node (node (lf 1400995) (lf 1130511268676403222) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 140749300858916) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9150688575524852891828) (lf 116561655005219)) (node (node (lf 97318390292645) (lf 108862053597240) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108007568553853078) (lf 1107994371796418630) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 115457101795695841518534718) (lf 13691699254))) (node (node (node (lf 145138219294726) (lf 7896026214343152943150) (lf 145138219294726) (lf 145138219294726)) (node (lf 1107989974220161174) (lf 9076861010750892507148) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15638241477) (lf 3260741)) (node (node (lf 30238650327047) (lf 1062934733338279944) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341855) (lf 792723704437309462) (lf 8523341855) (lf 8523341855)) (lf 7449927727) (lf 1671331)) (node (node (lf 6641602578041397330052) (lf 882795697320525860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130305886871749) (lf 8781541981979301953572) (lf 130305886871749) (lf 130305886871749)) (lf 1117028513516142806) (lf 94568603549726)) (node (node (lf 34637770711055) (lf 1062957274601717828) (lf 34637770711055) (lf 34637770711055)) (node (lf 2056415) (lf 1107994367903711288) (lf 2056415) (lf 2056415)) (lf 3416479) (lf 1835208)))) (node (node (node (node (lf 7158066364012550996100) (lf 6715371534432717832222) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318457409704) (lf 1099008061853302892) (lf 97318457409704) (lf 97318457409704)) (node (lf 1040479) (lf 1153051260133146692) (lf 1040479) (lf 1040479)) (lf 3391773)) (node (node (lf 1206988890263601156) (lf 963880283634581558) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 417835) (lf 1071934784022183950) (lf 417835) (lf 417835)) (lf 15638257863) (lf 3178857)) (node (node (lf 10134659209) (lf 85221681070094) (lf 10134659209) (lf 10134659209)) (node (lf 1153027620231151792) (lf 891795194289520662) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16577880275) (lf 774711505823563816)) (node (node (lf 57728185999397) (lf 138004279394342) (lf 57728185999397) (lf 57728185999397)) (node (lf 1744981) (lf 127550328602662) (lf 1744981) (lf 1744981)) (lf 141303956283625) (lf 100067101294636))) (node (node (node (lf 10000375941) (lf 7896017203845363302440) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 8707601867903835865096) (lf 31339638464533) (lf 31339638464533)) (lf 1892581) (lf 3260711)) (node (node (lf 783713206178758790) (lf 963886881912307796) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056347) (lf 8560027921910960783380) (lf 2056347) (lf 2056347)) (lf 1117020816129425576) (lf 3375485)) (node (node (lf 10671546511) (lf 1130534358286712852) (lf 10671546511) (lf 10671546511)) (node (lf 112713432342661) (lf 1044925280483065892) (lf 112713432342661) (lf 112713432342661)) (lf 139104664576181) (lf 1135006073083625524)) (node (node (lf 11745468587) (lf 129754184507500) (lf 11745468587) (lf 11745468587)) (node (lf 7986667543) (lf 108863462883384) (lf 7986667543) (lf 7986667543)) (lf 141304224719085) (lf 11677974574))) (node (node (node (lf 4765048839) (lf 1117004869049188392) (lf 4765048839) (lf 4765048839)) (node (lf 1098981675319459988) (lf 1153029265873731592) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 7315726437) (lf 3359035)) (node (node (lf 3556941829) (lf 1130493675550572552) (lf 3556941829) (lf 3556941829)) (node (lf 16980091061) (lf 140747420925972) (lf 16980091061) (lf 16980091061)) (lf 139104127590605) (lf 11544059948)) (node (node (lf 29139809902597) (lf 1062934734277804054) (lf 29139809902597) (lf 29139809902597)) (node (lf 110514274869385) (lf 1062939679261130788) (lf 110514274869385) (lf 110514274869385)) (lf 69827109511255) (lf 117661167542358)) (node (node (lf 103915728511117) (lf 129752774836280) (lf 103915728511117) (lf 103915728511117)) (node (lf 23086153812) (lf 140753059053672) (lf 23086153812) (lf 23086153812)) (lf 141303956119745) (lf 136351656640566))) (node (node (node (lf 11342520453) (lf 1116988373556199470) (lf 11342520453) (lf 11342520453)) (node (lf 31339772813353) (lf 7305586271203111387150) (lf 31339772813353) (lf 31339772813353)) (lf 15906676901) (lf 3211591)) (node (node (lf 10256777044238822162438) (lf 1107970729612066824) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819292335) (lf 8560027923010472411158) (lf 12819292335) (lf 12819292335)) (lf 8523735087) (lf 1835043)) (node (node (lf 8412526040113556504708) (lf 1044925283906158628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 8781695104366632828964) (lf 130305886822541) (lf 130305886822541)) (lf 1117028512710705334) (lf 117658348077086)) (node (node (lf 11142328850567594852366) (lf 140754334285892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728667) (lf 1099005860212703288) (lf 1728667) (lf 1728667)) (lf 3547567) (lf 1835212))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136353669906516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458745999) (lf 1130537660177088582) (lf 131404458745999) (lf 131404458745999)) (node (lf 761941) (lf 1108015258624950328) (lf 761941) (lf 761941)) (lf 3326217)) (node (node (lf 1138699) (lf 9297978767246163886132) (lf 1138699) (lf 1138699)) (node (lf 35737953542185) (lf 7231862345302922264590) (lf 35737953542185) (lf 35737953542185)) (lf 7986815079) (lf 3211609)) (node (node (lf 12282224791) (lf 138000521592844) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702584) (lf 1044917583901671446) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040902830) (lf 16643981379)) (node (node (lf 88859811084653856798556166) (lf 1130538757407031332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854107422429315212) (lf 9076870031144286797860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147497) (lf 98967321215016))) (node (node (node (lf 4630585349) (lf 9297978755151535980574) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 140754334679156) (lf 3691421747) (lf 3691421747)) (node (lf 14967038111) (lf 1153052362060709992) (lf 14967038111) (lf 14967038111)) (lf 3408159)) (node (node (lf 918828891447050372) (lf 9150548930943806783542) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548443) (lf 9076861011850404134926) (lf 1548443) (lf 1548443)) (lf 1908841) (lf 3457393)) (node (node (lf 1269907) (lf 1130533258372415502) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 8707745990788493377558) (lf 1614019) (lf 1614019)) (lf 68727597867093) (lf 112163273637928)) (node (node (lf 128104447385737) (lf 138005084799014) (lf 128104447385737) (lf 128104447385737)) (node (lf 117112149942421) (lf 1062957271447273510) (lf 117112149942421) (lf 117112149942421)) (lf 2056315) (lf 15033794604))) (node (node (node (lf 13221798021) (lf 900825489865179176) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 1044909887320277000) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1925351) (lf 3457325)) (node (node (lf 783713206178758790) (lf 1135024767264325718) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389140541) (lf 891794094777745428) (lf 8389140541) (lf 8389140541)) (lf 7449976939) (lf 3506557)) (node (node (lf 1843393) (lf 1130493676490096662) (lf 1843393) (lf 1843393)) (node (lf 1630279) (lf 882802294994272292) (lf 1630279) (lf 1630279)) (lf 136905641074869) (lf 1116992774085738550)) (node (node (lf 15771984011) (lf 138005085290612) (lf 15771984011) (lf 15771984011)) (node (lf 135804653068487) (lf 135251742343224) (lf 135804653068487) (lf 135804653068487)) (lf 9445872513900345000124) (lf 117659824472116))) (node (node (node (lf 13355835527) (lf 918833291573231660) (lf 13355835527) (lf 13355835527)) (node (lf 65424633258007) (lf 8559955859918876213260) (lf 65424633258007) (lf 65424633258007)) (lf 7315693637) (lf 3408193)) (node (node (lf 14295408787) (lf 85221278416904) (lf 14295408787) (lf 14295408787)) (node (lf 4362592287) (lf 9003056024455457079316) (lf 4362592287) (lf 4362592287)) (lf 1135037413930598572) (lf 12215148598)) (node (node (lf 99517413531813) (lf 140754333909014) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044945627757707400) (lf 8560172045895129923620) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905775538391) (lf 116561923440675)) (node (node (lf 8707709976289488486564) (lf 138005084799032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827037) (lf 140753998577782) (lf 1827037) (lf 1827037)) (lf 3187075) (lf 117660629778496)))) (node (node (node (node (lf 1597573) (lf 14362329174) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651726) (lf 1130533264412213352) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16980386013) (lf 140753863868472) (lf 16980386013) (lf 16980386013)) (lf 3195157)) (node (node (lf 9597722763) (lf 954873084245606452) (lf 9597722763) (lf 9597722763)) (node (lf 11511056563710617616424) (lf 9002749776382260445198) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 7449927751) (lf 3391835)) (node (node (lf 14429905047) (lf 1062934733606715404) (lf 14429905047) (lf 14429905047)) (node (lf 175926223028280) (lf 882802294054748182) (lf 175926223028280) (lf 175926223028280)) (lf 909417) (lf 1335422)) (node (node (lf 31338833174565) (lf 10402332710) (lf 31338833174565) (lf 31338833174565)) (node (lf 909327) (lf 107763951239206) (lf 909327) (lf 909327)) (lf 66528306077753) (lf 116559507521576))) (node (node (node (lf 2483200005) (lf 1134993975972691998) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 1152999579059339272) (lf 12282388627) (lf 12282388627)) (node (lf 843877) (lf 1153056760375722092) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 1171471) (lf 954873085050912832) (lf 1171471) (lf 1171471)) (node (lf 1564827) (lf 675621310516346900) (lf 1564827) (lf 1564827)) (lf 136904835915945) (lf 3162487)) (node (node (lf 156136825323532) (lf 85222083575828) (lf 156136825323532) (lf 156136825323532)) (node (lf 1613893) (lf 8707908120375079010326) (lf 1613893) (lf 1613893)) (lf 68727329169461) (lf 810742501865848876)) (node (node (lf 1044931881915941000) (lf 16845766712) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 990909030104334484) (lf 1107994367903711270) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056435) (lf 98967723868206))) (node (node (node (lf 2617319431) (lf 963880282695057448) (lf 2617319431) (lf 2617319431)) (node (lf 103915996881045) (lf 891809492369981448) (lf 103915996881045) (lf 103915996881045)) (lf 1990891) (lf 3506479)) (node (node (lf 12013723795) (lf 129752774959212) (lf 12013723795) (lf 12013723795)) (node (lf 499757) (lf 891809493175287828) (lf 499757) (lf 499757)) (lf 1941613) (lf 3408255)) (node (node (lf 352291) (lf 138000521674774) (lf 352291) (lf 352291)) (node (lf 127007083520135) (lf 1071953479344177188) (lf 127007083520135) (lf 127007083520135)) (lf 9298276040563618513108) (lf 109964048228416)) (node (node (lf 59926403915789) (lf 17181925552) (lf 59926403915789) (lf 59926403915789)) (node (lf 999917328870719638) (lf 1044943977013116998) (lf 999917328870719638) (lf 999917328870719638)) (lf 14093884496544902529086) (lf 12080627764))) (node (node (node (lf 145136138895364) (lf 123158725492780) (lf 145136138895364) (lf 145136138895364)) (node (lf 135801968418967) (lf 140749300662284) (lf 135801968418967) (lf 135801968418967)) (lf 6778560549) (lf 3178821)) (node (node (lf 954862087049461892) (lf 1130512367248523272) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341879) (lf 1153051256911921172) (lf 8523341879) (lf 8523341879)) (lf 1135037413527748780) (lf 13087801408)) (node (node (lf 125906229469349) (lf 138000521789476) (lf 125906229469349) (lf 125906229469349)) (node (lf 15772262603) (lf 1153029267752779812) (lf 15772262603) (lf 15772262603)) (lf 136905775308983) (lf 1117010368419266646)) (node (node (lf 8707709976289488437388) (lf 17181925432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1810587) (lf 140750642249784) (lf 1810587) (lf 1810587)) (lf 3285391) (lf 12885934144)))) (node (node (node (node (lf 1597575) (lf 138555109113976) (lf 1597575) (lf 1597575)) (node (lf 106114751783085) (lf 140754334580840) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 1153049061109858372) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 7453250302387237781643) (lf 109963243405364) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516157) (lf 891809492772634638) (lf 516157) (lf 516157)) (lf 6912794663) (lf 3162467)) (node (node (lf 118209782210711) (lf 85221680922638) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559217) (lf 1071953478404653078) (lf 12953559217) (lf 12953559217)) (lf 7986913395) (lf 1134996726899245086)) (node (node (lf 57728185999399) (lf 108862053597222) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309215443) (lf 135251742343206) (lf 16309215443) (lf 16309215443)) (lf 141303956300021) (lf 11275321384))) (node (node (node (lf 10000343173) (lf 9150368779262130241576) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 792723703497785352) (lf 1482805) (lf 1482805)) (lf 942183) (lf 3326245)) (node (node (lf 3154370575) (lf 116561924390996) (lf 3154370575) (lf 3154370575)) (node (lf 2056371) (lf 792723704303091732) (lf 2056371) (lf 2056371)) (lf 128108474212521) (lf 3449251)) (node (node (lf 1288081174635470870) (lf 137998641856532) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11953940565910645915652) (lf 90163711885348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 112434676557187076642734132) (lf 94568939765804)) (node (node (lf 1400875) (lf 138001998282822) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 140753326932006) (lf 1761367) (lf 1761367)) (lf 14020088513050675216444) (lf 117659421818926))) (node (node (node (lf 4764852231) (lf 109962438098984) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675319574692) (lf 1044909887320424456) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1990819) (lf 3178809)) (node (node (lf 1220629) (lf 1130484879457419272) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 140749300727828) (lf 12953559213) (lf 12953559213)) (lf 139104127639757) (lf 3539327)) (node (node (lf 1466531) (lf 891797948437413910) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 882795691481956388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9298262528114529304756) (lf 116561655914580)) (node (node (lf 97318390292621) (lf 138001997414456) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798001593970114710) (lf 140750777352262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224751841) (lf 116560447045686))) (node (node (node (lf 145138219294724) (lf 9150404811357684154414) (lf 145138219294724) (lf 145138219294724)) (node (lf 135252212596886) (lf 6051198666989325418510) (lf 135252212596886) (lf 135252212596886)) (lf 15638241445) (lf 3293509)) (node (node (lf 47830836371463) (lf 1130533257969762312) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953575607) (lf 738672806019235862) (lf 12953575607) (lf 12953575607)) (lf 1040495) (lf 1671235)) (node (node (lf 8412526040113757855906) (lf 1130511269615927332) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 112713566560397) (lf 9002902910864219226148) (lf 112713566560397) (lf 112713566560397)) (lf 1117028513516142774) (lf 100066161770526)) (node (node (lf 61026049777679) (lf 1130533261996294212) (lf 61026049777679) (lf 61026049777679)) (node (lf 1826971) (lf 140750776483896) (lf 1826971) (lf 1826971)) (lf 3449251) (lf 16913072252)))) (node (node (node (node (lf 1089541) (lf 7084306415907579953182) (lf 1089541) (lf 1089541)) (node (lf 105564995961004) (lf 1130537662727225452) (lf 105564995961004) (lf 105564995961004)) (node (lf 778271) (lf 1153052359644790852) (lf 778271) (lf 778271)) (lf 3440925)) (node (node (lf 112711552835723) (lf 123158725574710) (lf 112711552835723) (lf 112711552835723)) (node (lf 11585104751533025017898) (lf 1098956382189060110) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 16577847527) (lf 3211625)) (node (node (lf 1237129) (lf 1130511268139532302) (lf 1237129) (lf 1237129)) (node (lf 565315) (lf 1044917583901818902) (lf 565315) (lf 565315)) (lf 16577880243) (lf 819747502097350696)) (node (node (lf 57727112224777) (lf 129752774836262) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852433477) (lf 129749620293670) (lf 7852433477) (lf 7852433477)) (lf 140754200477940) (lf 105564659515436))) (node (node (node (lf 11074117765) (lf 900819992306958376) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 1153011673687425032) (lf 64325255864357) (lf 64325255864357)) (lf 1925349) (lf 3309863)) (node (node (lf 86871016292486) (lf 123159531028564) (lf 86871016292486) (lf 86871016292486)) (node (lf 9224227824150015983770) (lf 9076536755975767752724) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1049465172316979368) (lf 3391869)) (node (node (lf 8191210140077751713934) (lf 1130537656821645332) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 1062939679260983332) (lf 117111747289221) (lf 117111747289221)) (lf 139104933028069) (lf 109963377926198)) (node (node (lf 11611234443) (lf 138004548419692) (lf 11611234443) (lf 11611234443)) (node (lf 65426780905495) (lf 127555160834104) (lf 65426780905495) (lf 65426780905495)) (lf 141304224719037) (lf 100067638165556))) (node (node (node (lf 9597689991) (lf 9150548923247225389096) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 9076689871766028861448) (lf 1499191) (lf 1499191)) (lf 7852597349) (lf 3391803)) (node (node (lf 5704425477) (lf 85221278269448) (lf 5704425477) (lf 5704425477)) (node (lf 16980091053) (lf 8560172037099036901396) (lf 16980091053) (lf 16980091053)) (lf 139104127590573) (lf 11543273516)) (node (node (lf 88253503491431971867082756) (lf 1130534358420930582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147913) (lf 1098968476816965668) (lf 128106595147913) (lf 128106595147913)) (lf 69827109511223) (lf 138551888207996)) (node (node (lf 130304812916909) (lf 138004547862584) (lf 130304812916909) (lf 130304812916909)) (node (lf 189124053745748) (lf 1099008063262589036) (lf 189124053745748) (lf 189124053745748)) (lf 141304157634784) (lf 12214845494))) (node (node (node (lf 13490004101) (lf 7084369478396991160372) (lf 13490004101) (lf 13490004101)) (node (lf 66524279136309) (lf 9076473702282449567758) (lf 66524279136309) (lf 66524279136309)) (lf 16443547845) (lf 3260743)) (node (node (lf 10671546515) (lf 1130538755527983112) (lf 10671546515) (lf 10671546515)) (node (lf 12819292319) (lf 9076536757075279380502) (lf 12819292319) (lf 12819292319)) (lf 16040935654) (lf 1835171)) (node (node (lf 30239724216359) (lf 1130531060825522212) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970472097464516) (lf 9076843009546522525732) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1112522164304265398) (lf 15033679902)) (node (node (lf 11142328850567594819598) (lf 1130531063107223622) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2056395) (lf 1108013059601662008) (lf 2056395) (lf 2056395)) (lf 3178761) (lf 16644669560))))) (node (node (node (node (node (lf 1106053) (lf 138552693194836) (lf 1106053) (lf 1106053)) (node (lf 855780697969082510) (lf 1130538759688732742) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1024093) (lf 140753326932024) (lf 1024093) (lf 1024093)) (lf 3178765)) (node (node (lf 1006739467) (lf 819754096684089396) (lf 1006739467) (lf 1006739467)) (node (lf 66524816023605) (lf 7305649321597894688782) (lf 66524816023605) (lf 66524816023605)) (lf 7047274567) (lf 3277145)) (node (node (lf 14429708439) (lf 85221546852364) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047702584) (lf 1062931982679588886) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 131407344877742) (lf 16912769148)) (node (node (lf 88859811120682653817520134) (lf 140754334023716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097415308) (lf 1153052357497307172) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 66528440295481) (lf 100066832859176))) (node (node (node (lf 1409392645) (lf 819742002056183838) (lf 1409392645) (lf 1409392645)) (node (lf 12282405043) (lf 140754334695542) (lf 12282405043) (lf 12282405043)) (node (lf 17248821471) (lf 9076870070726705397868) (lf 17248821471) (lf 17248821471)) (lf 3440927)) (node (node (lf 112161729912970) (lf 963870384271835190) (lf 112161729912970) (lf 112161729912970)) (node (lf 2056381) (lf 9076870019049658892302) (lf 2056381) (lf 2056381)) (lf 8121032745) (lf 3482023)) (node (node (lf 1269899) (lf 1130485979774369812) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 8560181045397803286550) (lf 1630403) (lf 1630403)) (lf 68727597867061) (lf 954870334661230632)) (node (node (lf 128104984289417) (lf 138005219033126) (lf 128104984289417) (lf 128104984289417)) (node (lf 121510330671253) (lf 140750642249766) (lf 121510330671253) (lf 121510330671253)) (lf 1024123) (lf 136350985551916))) (node (node (node (lf 7231862348606289805445) (lf 864783495888109608) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517816152213) (lf 1062924286098194440) (lf 99517816152213) (lf 99517816152213)) (lf 1990887) (lf 3359023)) (node (node (lf 1543675923) (lf 117661166977110) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 1044916484390043668) (lf 4094074925) (lf 4094074925)) (lf 16040960235) (lf 3539325)) (node (node (lf 15033958558) (lf 85222217793558) (lf 15033958558) (lf 15033958558)) (node (lf 12027736550504384708614) (lf 891809494249029668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104664461525) (lf 1116999922186387510)) (node (node (lf 1417261) (lf 135251742646390) (lf 1417261) (lf 1417261)) (node (lf 122609976533143) (lf 17181311032) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513899808129212) (lf 15033860148))) (node (node (node (lf 13355901063) (lf 9150404810258172526636) (lf 13355901063) (lf 13355901063)) (node (lf 65424633159703) (lf 792723703766220812) (lf 65424633159703) (lf 65424633159703)) (lf 7315693605) (lf 3473729)) (node (node (lf 12147925125) (lf 137997836550152) (lf 12147925125) (lf 12147925125)) (node (lf 8523358271) (lf 9076843000750429503508) (lf 8523358271) (lf 8523358271)) (lf 1067481769849749676) (lf 12885426211)) (node (node (lf 95119098552453) (lf 90170355662884) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044945627757707400) (lf 8781532974780047196196) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905775538359) (lf 116561924350036)) (node (node (lf 8707655931444491223180) (lf 135250333057080) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1810643) (lf 891820483057057848) (lf 1810643) (lf 1810643)) (lf 3195139) (lf 15033958464)))) (node (node (node (node (lf 1138823) (lf 16644833400) (lf 1138823) (lf 1138823)) (node (lf 1071961176731410574) (lf 1130534363923857512) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804045) (lf 140753998102584) (lf 14832804045) (lf 14832804045)) (lf 3277077)) (node (node (lf 11476770955) (lf 963880283500363828) (lf 11476770955) (lf 11476770955)) (node (lf 11511308769138242404404) (lf 9076536752677232869390) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 7449927719) (lf 3539291)) (node (node (lf 100615985488019) (lf 1130534357749841932) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926223011896) (lf 891809493309505558) (lf 175926223011896) (lf 175926223011896)) (lf 893033) (lf 1032259)) (node (node (lf 22542605918217) (lf 16844783654) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449665551) (lf 108863462883366) (lf 7449665551) (lf 7449665551)) (lf 8121131065) (lf 117659019165736))) (node (node (node (lf 4630683653) (lf 9150359772062875484200) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 675614713446580232) (lf 16308953267) (lf 16308953267)) (node (lf 942181) (lf 1153055660998295662) (lf 942181) (lf 942181)) (lf 3195173)) (node (node (lf 25840603750411) (lf 1135017070146060352) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056383) (lf 792716007721582612) (lf 2056383) (lf 2056383)) (lf 128108608430249) (lf 3252619)) (node (node (lf 156136825651220) (lf 137998641709076) (lf 156136825651220) (lf 156136825651220)) (node (lf 1459221260487139394) (lf 9003056025554968707094) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 112434676557187077582389332) (lf 112161730093100)) (node (node (lf 127554691563656) (lf 107763951951940) (lf 127554691563656) (lf 127554691563656)) (node (lf 1098999269653364884) (lf 1071984262045827110) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056427) (lf 105564793733166))) (node (node (node (lf 4764803079) (lf 123158725460008) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460757) (lf 1044931879700856840) (lf 134702859460757) (lf 134702859460757)) (lf 1925315) (lf 3391797)) (node (node (lf 14161207443) (lf 1130480481410842632) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 1044931880506163220) (lf 8389107757) (lf 8389107757)) (lf 8389501035) (lf 3441023)) (node (node (lf 417827) (lf 85222217941014) (lf 417827) (lf 417827)) (node (lf 1035945575462789314) (lf 1098975077108449316) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9298276040563618513076) (lf 13691846691)) (node (node (lf 11068532865973856059428) (lf 107762541953080) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1108007568553951382) (lf 1062958375522631750) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14093884496544902398014) (lf 105565330604086))) (node (node (node (lf 1188972292462395396) (lf 109962706534444) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 104465887019158) (lf 140746884055052) (lf 104465887019158) (lf 104465887019158)) (lf 15906709733) (lf 3195205)) (node (node (lf 1237015) (lf 1044920334828765192) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 1153055654958497812) (lf 4228243487) (lf 4228243487)) (lf 1957999) (lf 1638467)) (node (node (lf 99517413499013) (lf 90170355810340) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 8560181053094384680996) (lf 13758980235) (lf 13758980235)) (lf 135805995245751) (lf 136352529105016)) (node (node (lf 1433647) (lf 1130512371275055172) (lf 1433647) (lf 1433647)) (node (lf 1827027) (lf 1044943972181000248) (lf 1827027) (lf 1827027)) (lf 3318163) (lf 1671368)))) (node (node (node (node (lf 1204363) (lf 16644030584) (lf 1204363) (lf 1204363)) (node (lf 106114751783081) (lf 1071986464089030764) (lf 106114751783081) (lf 106114751783081)) (node (lf 8523604055) (lf 9003074065242245660740) (lf 8523604055) (lf 8523604055)) (lf 3326231)) (node (node (lf 1155085) (lf 112163609296950) (lf 1155085) (lf 1155085)) (node (lf 499755) (lf 1107982274886811662) (lf 499755) (lf 499755)) (lf 16040927463) (lf 3195235)) (node (node (lf 7896026205551422750854) (lf 96767426281486) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17248559293) (lf 1107982275423682582) (lf 17248559293) (lf 17248559293)) (lf 16577896691) (lf 89620801896478)) (node (node (lf 57727112241161) (lf 138001997414438) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430134419) (lf 17181311014) (lf 14430134419) (lf 14430134419)) (lf 136905775554793) (lf 95669054717996))) (node (node (node (lf 11074084997) (lf 6715425583125804515368) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412517) (lf 738665109437841416) (lf 64324987412517) (lf 64324987412517)) (lf 843843) (lf 3162407)) (node (node (lf 96217938911371) (lf 117661436018774) (lf 96217938911371) (lf 96217938911371)) (node (lf 1400987) (lf 738671706507608084) (lf 1400987) (lf 1400987)) (lf 136904835670185) (lf 3187075)) (node (node (lf 1288081174635470862) (lf 1130531059751780372) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 117111747322053) (lf 882795691481808932) (lf 117111747322053) (lf 117111747322053)) (lf 139104933028083) (lf 819754099167117364)) (node (node (lf 3154485291) (lf 127555161251944) (lf 3154485291) (lf 3154485291)) (node (lf 7986667591) (lf 140753863868454) (lf 7986667591) (lf 7986667591)) (lf 14020088513050138345532) (lf 15033810990))) (node (node (node (lf 2617434119) (lf 954875282463555624) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675319574676) (lf 1062924286098341896) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 8929278100447367282850) (lf 3211577)) (node (node (lf 3556941843) (lf 1130485978969063432) (lf 3556941843) (lf 3556941843)) (node (lf 16980123837) (lf 1044916484390191124) (lf 16980123837) (lf 16980123837)) (lf 139104127639725) (lf 10940039198)) (node (node (lf 1351717) (lf 1130512368188047382) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 891802890870915108) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298276040562678857908) (lf 117661166649379)) (node (node (lf 97318390243469) (lf 127553751547960) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120885333) (lf 1099005864239333480) (lf 8120885333) (lf 8120885333)) (lf 141304224751809) (lf 117659958689846))) (node (node (node (lf 11342520455) (lf 819750798149206062) (lf 11342520455) (lf 11342520455)) (node (lf 135252682399894) (lf 792714907807285262) (lf 135252682399894) (lf 135252682399894)) (lf 16443613413) (lf 3342661)) (node (node (lf 47832447049751) (lf 1130534357481406472) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575599) (lf 7231862349700968775702) (lf 12953575599) (lf 12953575599)) (lf 8523735087) (lf 1671363)) (node (node (lf 8412490009117514285188) (lf 891802896575283236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306960629957) (lf 9076689887159191650340) (lf 130306960629957) (lf 130306960629957)) (lf 1117028513516011702) (lf 105563719991326)) (node (node (lf 11142328850567594852390) (lf 1130534361507938372) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728715) (lf 1062977062656868408) (lf 1728715) (lf 1728715)) (lf 3482023) (lf 1638526)))) (node (node (node (node (lf 872488965) (lf 900812295054360606) (lf 872488965) (lf 872488965)) (node (lf 105564995961000) (lf 1108015261108060268) (lf 105564995961000) (lf 105564995961000)) (node (lf 8523603999) (lf 9003056051943247773766) (lf 8523603999) (lf 8523603999)) (lf 3490077)) (node (node (lf 112711552835717) (lf 1117002670965456950) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564861) (lf 140747018272782) (lf 1564861) (lf 1564861)) (lf 16040911047) (lf 3260777)) (node (node (lf 1220745) (lf 1130512367651176462) (lf 1220745) (lf 1220745)) (node (lf 581699) (lf 1107967979624529942) (lf 581699) (lf 581699)) (lf 9224480056519836713138) (lf 864783491727163427)) (node (node (lf 57728185999369) (lf 138004547862566) (lf 57728185999369) (lf 57728185999369)) (node (lf 5704818709) (lf 134148203675686) (lf 5704818709) (lf 5704818709)) (lf 136905708437736) (lf 13691617324))) (node (node (node (lf 13221601413) (lf 918834390816440360) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 96766150361096) (lf 64325255864341) (lf 64325255864341)) (lf 1990885) (lf 3326247)) (node (node (lf 95667109314694) (lf 1135023667752697940) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362575925) (lf 1153011674492731412) (lf 4362575925) (lf 4362575925)) (lf 1117020816129196200) (lf 3416479)) (node (node (lf 1581215) (lf 1130538756333289492) (lf 1581215) (lf 1581215)) (node (lf 8412634141899923931268) (lf 1107975676205776932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104933028053) (lf 109964250497078)) (node (node (lf 15772000427) (lf 130853696135278) (lf 15772000427) (lf 15772000427)) (node (lf 135804116164807) (lf 129754184122424) (lf 135804116164807) (lf 135804116164807)) (lf 141304224653501) (lf 105565196386356))) (node (node (node (lf 10134560903) (lf 963862687690440744) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 9076861008551869251592) (lf 31339772698647) (lf 31339772698647)) (lf 7047258181) (lf 3522875)) (node (node (lf 5704687637) (lf 137997836402696) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 8707745989688981749780) (lf 1564735) (lf 1564735)) (lf 130307497500845) (lf 11678277678)) (node (node (lf 88255274378863047984037892) (lf 1130537656955863062) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595131529) (lf 1107975676205924388) (lf 128106595131529) (lf 128106595131529)) (lf 66528440148023) (lf 13422805027)) (node (node (lf 130304007577741) (lf 130852286480440) (lf 130304007577741) (lf 130304007577741)) (node (lf 23086432342) (lf 1108015262517346412) (lf 23086432342) (lf 23086432342)) (lf 141304157634752) (lf 13423345728))) (node (node (node (lf 110512261111941) (lf 900819993112264756) (lf 110512261111941) (lf 110512261111941)) (node (lf 35737953558569) (lf 738668406764765198) (lf 35737953558569) (lf 35737953558569)) (lf 16443547813) (lf 3293511)) (node (node (lf 12282159251) (lf 140754333794312) (lf 12282159251) (lf 12282159251)) (node (lf 12819226783) (lf 96767089885206) (lf 12819226783) (lf 12819226783)) (lf 131407344877742) (lf 1835075)) (node (node (lf 56628540153895) (lf 1062939682415673380) (lf 56628540153895) (lf 56628540153895)) (node (lf 990904631520952460) (lf 1153049058962374692) (lf 990904631520952460) (lf 990904631520952460)) (lf 2039929) (lf 136350046027806)) (node (node (lf 105015240155279) (lf 1062958374113345606) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663131) (lf 140753058463800) (lf 1663131) (lf 1663131)) (lf 3211529) (lf 16913105020))))))
set_option maxRecDepth 524288 in
private def p21089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8fc2c180ab832609840558cdc8cb71b2c32d829c9abb12cc22b4d25893634926adc0c7073e00bc0704d598a2e15ca6a8c3b9063e35426abc2db04a535460c984951aa2355612f8d1c8cdf0c7433746b180ae124c30a4353864e126c1ae8352876715b413a43b187620f9c1d9466f873e00bc1ee86850d121ae4348866f0d620cd421785629a8b016c6a24d5385aa078a30bc6170cc21a2a1a0c3250681354668783469a9f11c433a4d4d87ee0fc41e54d4b87720d1a6a4c02f073e031c19a80fb0cda184635b8610991f323c05d4433886610b46a3c25f030d34d6192803f1a6934ae33f8d2b0ac5351668d8d0f19bb052c66e4d438cde0e7c35c868507c1350606380fa9a7f1124225801a9a7b0c7c1338cf71a3a343e687867e9a7719bc35c8d398bfe01c269bc32708de00fc1ac8d3586f60cfa1bcc37906ea1002692c4731a490efe1df84009a6700ec0514d31809e346a697c5bb0bbd0a3611a8303051934b61ac84bc8d2f1ae434b84389a571a443584675893212ea297c025073a332429785ef8bde19d2356c6b70d5902fe04680be811f00ec04781d5014134a621f84ba8007000c07d4d278296013466ec49319b901d626384e680e701cc00080749a4b0d6425c4d23898e1402690c1c305793346668866e9a3f00946644d1d829612540c34d1b863e12441db83469a33010c0904d17815633ca68ac48904be16446798ccf1a15344e2fe80709a23076c0ea82bc9a1f1a4431e4d0d87e20df2685c45b0951141e24e857d089a141a684ccc30d35341e272844d0a99332618e8469073a0cd21e9c32706b633221e8c3d107de0f4a682c391079d340e28b847d08ad34061cf83348c5b0c943164cff809603ec001807099fb00ec6714cfb84ce33ca67cc25b0cf933de24883bd068d33d6677804f0d4201c4301c6910c0509de250806106a909d613a82a904ed19560a4865499e7052c3514cf18296064c0c286a7900e01c2351c48900ae061a1a7c327069d18560a580c704be061c07d85578c76096e351861484b3096c15082588aa31a4c09a44ed8aae10fc2a844e989da10f427446458d4e1912677c487095133b61d2840099d702340504ce98a2e153a673c51708fa153a551c2fb04dd2a7622a801a95332a8c54c858b15392a8e2c8858f1545057e0a48029039a057a2bdc5170d4915de2bb84470af53396192840908160d0a32fc6d5053a19ac32f46538d6a194a671c08d0145338609380a28d531ae43544cb5811a02f25ecccb517b1337e0a981bd00353376130818699b7004c22b4cd98406087a66bc31f00b60d1a66ac2270579201e28185fc8f97201c3e585250f85201e2938529100d334e037862f8c5e334635c85fe999f140c34d4cad80de19e633c86b70bf900460088cac999b06ec1034ccb93ca08ec49e4cc980720d02663c4570b5a146c2004cc5892e12ea359c14918fe058a2fac5f50d650cce18e833299871adc33c4cc187da0ffc1bf4cbf84c220f265ec14902bd16ce2d385b29977125c25c45198b5a146265cc31d08be0cca28cc5190801195611d8461005a058231bc45f095102ae14886370d6e1952053c54b0b8900260538009015532de207833706fd17a617780b5026d151e2a3853908ad171e20985c68bcf00142f485e686af019c19383c909420d5a5eccbbd0b122f6265ac5910b0a2f12659c46102bd32c610180c2995f09440764cad802e02f2655c5450b3d1a1e11382708caf327432b45ed8bda1a1c1ee4ca98582187a32cc6a30cb1329e1928151008a006a652c47906ee0d0a355c509133d183635c860c8bdf17bc3554ca38902011419f4ca18d2219d264fc685193b1ae43174c9b8276030231ac49b192517c62f88634812b049c04a4c998d3e325e3518686992b024c05e4351864e0d42649c32706a5324624f84fc991f005c08b4c8d89de0832645c4c709f903a607280e90035322620783ac8d5f0c9c1ab460b8d5e182a307c6a30c1d321e28b854c990b102c1bf4c838b56171a640c6b90cdd31fe33a86910c6531f61ee861d8cde1ae4342461b8ca21ad430e45f38be6186c0974c7b8cde1ae434e4c798246049c05e4c778a4e0b2c2da4c758ca21ad43604c73893a13f2638c1bb041131be24c84b8898310ec2ba44bf897e10ec2604c6d888e113427e4c6b887610f427e4c69861a1b12633c097099a317a352c49d0ae917de2fb86a4989f0b346274c658d921aea2e5c5a9083613d42e54c578592315a631c2b1042131860a981550579317e0dd81e88c3f16a427a861e98bb0dbc2004c5b8b560b7427085c8988b169c6224c5980c602f262bc5a7080e149c2da4c558cca190635f861a8bcb311c18341b98bca19040dc4c5382ca0b640f1464f8d7e193a194c32906561002628c0d50a420eba627c40709a616da626c227189706ec16c82bc9893101c0974c478d7a1992622c4070b6918b623e83408a0b18b4281c6b70c6d030e28184450a090306060800f0185310e36a8669860e17ee2fd86688d2b179434a84388c971a9c3254c4185ee177a323c6cb0c8d30fe1c883ae8d7b1afc35e4c3d80ba02f261dc2e5061630e609b8c378cc6188e3658622986b04dc349c6d30c571a4c31546c98d961b22619c2d903c9187e173841b0ba217e6185830f8d921b2c331430d8bf2187a14ac30f052a0c32618c36d06f9) (ReplayFast.packedGroup 6 0x325c33e4abd9a360edc3c64ab798da15f245bc189116e2ace1c58b38916f062445b838b16dd22de0c48a8b04ee0d841928b71023a047c1c58b7316ae2ae46c28af9032a11f412f8615116e1f44263849d0a2e1b6422b478d8cfa325c1ef418983122cec13b835b166e210408f8ab2831309dc1ad818915122a143c68a829557127c357478d8912065431b8d6f0d3629d4281811b14f215e602b8d46831309dc1ad85790f1a0474555811f16b22bec12f8abb01f3031c017839f07c20c74029814b0d0a1a0c64085e70c22140c19a80f9085a02bc0c44aab84ee15e41ad878d032a047c55b88419a8635da3c6cb65032a2d522abc2670776155a2bcc27706b62dc4420811d00a61e4c2bc811f16ca2aec1cf878d076216545bf457989122d9c34d8503023e12242bc8d4715ee35bc555484180a60d6c4208b5f16fa2dac2448cf71ade355408d8abc90830d6c08e8cf104ea099c1dd884096e3020413b4b6988120eb2078c0f10bc52d9e254845d08be14345b48b6716da2d7628b85951ae122de029818708b60e2c5b8457996b212245aa8ab7116e35dc6b784a10cda15fc2c5850316ba359c28b825d0af1340e30e832e99f3102c1be4b7b871a1abc24f8b7a99ef117c2c88186996711742c684a8967f00ac65c4afd87762d42545c489092a2dba13bc351023a09dc53c8a870772016408f8a75150629fc12f84950d73350467c834684ef09dc1a8811f07162d1c35c86b716e51ae65ab8ab908e611c45b183b104b2340c5ba4639876e2bf213bc35104ee047408f86b914f229d45418a8914fe18e45434a698772185235cc6b907162d5a35ccb3f07162dbc55c8b39032a164435c8d1d1afd22de5aa8ab716b233dc6b747538932165c6ac474f99662d0a13bca8b023a09dc5428a791b122a1c1dc88b7023e29d41cf8d49117509de545811d04ee0d5408f8b3f00a20e2c5b18a6915720c740158087018e0e7c198866d0bc61d3c3a98d49881e0eb41fb837e84ef2a2c13b811f07162d8c5b78a6915722d5c0158cb9073e16443514b3f87162be23e8c3b907762dda13bca8b023a09dc08f827519e201443e88b7d1676099c6c547d18fa22d5455b8b5f166a0c7422f82671a911f463e88b3715662cfc18e845f04c635261dd8d488fa3097c3e84cf195f62bd457b8afd15e2117c02986ca951704746b68cf1151211cc1aa8a8715161adc5404cf194f200e46c48a8700b20ee424383470cfa325c1ef83db0b160e6c6784d8994f209dc5478a7f04ce0eec13a889a9adb0e2c6c4847306aa00e41a0833f023e047457c8b5716e62ce46b6825f04ea2ddc6c5c3bb113536261a8811d023e0e2c57c8b6f14d22d5c55c8051010e1644063802708622ce231cc19504be0ee42ab44318296097c6a38195030e18e421885e69b0f021c2f34d8595f22dbc5ab8b3916ea014412f81950b2211740c34d83875218b21a8c06106a133de67b8b5f0b0a2d621aac06106a9360608f83ae9adb103c24b8d6d075e0fdc64583829adb125c239859709712dce1c5838d16e5357e1b7809492f325dc4bc84009aab097c1308afc9a7b11bc25e4d1d9a6a2dc268acd0f08cd340e1cf823f111933de2c4859116f933c61a0847d15192a2e1c58389151532ce5a48195166531de307800486ab126c1aa40cf8652033a627c04d19e11b2e2448d6c8157013405546bf80b6354235cc1951a291ade24b8d5e8d6b0134365443380ae10ca34cc3251a051a4602d8d3c8d1f0c7c67b468d80b63552344c1491965029e2d580a68b73169c2dc41638292058a0aec14902b905860a48160865f0c741974331863a0cc20c4c14b0311060e0a58182868f0c7c1a34185829606122e6c5a90b99174e2d485d28b9f16a42e7466b8b4e313a330c5a718ed16d62d385b48b6f169c2db45d18b521742310c66b0c41181633086048cff1a44344465d8d2219fa328c6b50ca117ae35f85ea853b1afc14e46098d7218222f1c6b70bc510e634c843887c71a3c1f145eb8d1a0f8a14ec65d053900162f580048bc7178c0024d078b7611dc683444d889a1392233c05b1a3909de193827682bf119c0af45c78b56171a2f4c41d0bd119560cd8654994b0c9465240d3824a034a28fc5ad0a3d05ee0a8817a82f305440bc417582a205d20bbc15102ed0d0e1928342899716bc26545c58b5617122e1c5ab0b8517062d585c086ab0c9c1aa423382aa08ca1ccc32b073105ce0a88172827b048c09e45c98b561722622c2d118890cfe192833e9ac312846b04ca3864a328a62dc41318b535fe59c8b63091235ba02ac05500b629fa667c2b1055609c207ec0fd0035061e244814b199e061a0f6c24b0579079e0f382a303d935f666486a38c3a0f822abc057029635042ab86a29af712846494d7980c2324a6bbc02f1a0134d623c8d34989b0bec6264d75827602ea31fc6610c7d351e0ca8d469ae70dbc1c14d71893a15ca6b7c02f0c6e31ec6804d6d832a161c66e8ccf999e12a26b5c5e70cf5185e30b80fa9a030c7422f8d009a9700940384ced98aa0c1228cc31f1a95033e28c8401019e0e6200bc01701d90e9e1d38cec9ad3052c0fa8184866b0c7419a4d678296061a6a3c14b0912351a677c45d0b1633ba6b2c02100e1358e23b84c70b76138a1dfc3c5077d3586193806707920d5230ac0570c29357e0d384bc8d97)) (q (ReplayFast.packedGroup 6 0x17f464e85030d12058455982c7036e1922575c6331573180c039406b97be01ac61382031b091926244804d1566359c11282e90c912a9617481b70c930a7432481fa94e7125c52fc59b0975190e0128d3b199118260108d6519a23402219c13b022d01ae616806a886307bc06141f38912164431b406b8c1230142188a5f154a01240f98c19004a01bc2fe85030bfe32745d9806b1662097c6a384330306308c0f78d9317bd01ae08c806a8c1330140358bb302320514598827504be1f620f9cc2d0c1107462308023091201242ff85fd193a140c34481611566359c11282c703e207cc32d864303a118266c58a730c12308a539c601192e01ac0218aa5184e125c239838b18420d641a0839b069e0ed41ee857f197518262fe8503176610c452f8aa5009212246b38c05176601ac12f8119166105760108b6680d701ac55c8bde80d72bac2188a5f180a2ecc0c98021154a01245a6842d00d617fc2fe8c9d0a0606145ef81ef043a071c304815d170118262188a5f15d600845d98c0503262a94024806b0bfe18240e381d714e6021c04d415d847605725a6cbdf180a2ecc2188a5f03262bac0108aa5009201ac2fe85030bfe32746c88c231b2607bc0c18c27092e32041c58c2116ce30642398359097a1f7c0d182791699364e10f821d0346071c65e8b809b2310c452f8aeb00422ecc6028193154a012403586030d4217f428185ff193a122432a8ab31ace2e045ef84a903de087c10e827d050205943df4d7f890235fa6c7c04108fe09440bc4d8d878e1aba6c5c43100e6297a6c4c481008a0d0a6c2c0c3184d360e00f804900dd35fe02283409aeb17f4636ccc315192cde59b8160984f31b4611850d184d31b66368bde9ae3010c6c14d6d88e60cfa68ec23d1ad9326e238859b097131b66138bb3091e30142188a5f18da29cc00f8d1d185a31ec5528d130a0606145bf8c9a98f7123c00f8c7a9adb11ac0b04d6b88da0cca64dc1ef19362cc26acc0eb04ad35561b684ca9a9f089c13946578cae0a4268ec43114be01345d94b37966e0382636cc2718da2ecc247843114be01340d18b81004630146168cd9154a023468e80710bfa140c5bf8b3100c635d268ec43114be07bc6274c6d9766309c636838d154931b6613848f0862297c0268c05185a023468e8c6d184201941ac8c19004a01c462785fd03de140c05d8b7f02762cc268ecd1d1a8704ec0318cb49a3b3014598827519e3097c41e4cd9891e013463dc1f500de201c0c24c6d8712309a62fc49b09790cfe1ac833e985b10c452f8bb303263012614c5e30c0e026a5c2c02f047605825bfc05704be359a5bec47f02f12dee1f283ce96ef0b6462f4b7581d630fa5b9c10101a52dc623a817696d700c42368b67047619dc2f8816096cf0e7c19a42938476195432b8292886310c45ef4b63890205e2218c43117652d7e240817694d3075c0bb4431823a10c46118b3114d230841a9c06106a529a608f8aeb14d22a940298495151a0ee433e825b1a82097c6024431886206546024af9951a0ee457ac5ed0cf90c7e0638087004e0c7c6b58a8c8863122457c8a69154a014c08f8aeb15ea2e0401b8c050b2235bc60c848102ee075c5398087004e047459880c708612bd62308af50caa301257ac489193a1a7457a4af9823e2bac0c581a70342308c6028b8109122be25a6c16117012bc6030863495730c646164a6980ba29a40c58ab918322d9c6118af118092ae66028a691572308c578c19517652ae655c835d1766308424a8af1023e2baa578ca8f169a19b255cca69031601740418037170230140c68bb294d32bc460c8a6903422e040d38c23180a2ae401a8b5e95e329a4040803914d206845c081a718462bc4539802908c230145d98b6315d6360c08d8c29166208f402b81610a0a351a5b1ca69180a069c61181a117022d8c57cc655193a1a7457c4b378c1e18c2534c05d023e2bac5348c2316ce30640178ab9006e2e042368c0504760584318860f1ab62cda5b3c03906be020a534cc0516c6047c57585911ade306402e803901060d6c6108a6917652ae602e8ab91846069c5d9808306ba3084534c495023a047c6028b3114d22baa55ccab916c712245d94ab995e229cc55c8b3f18f62be25afcaeb16ab19543198ca11aed2d366618a8d166f04745984af9834230145c0859108c212a257ac4a90b223012578c05d0a1a309c5ef8203017d2ae62868c27185a2f7c18c8cd8956712240cb8184870f01340cb8d6487030e041f48386951f00bc55c4639877218e2546c0590a3119be2c4866e95130ee457a4a8785ea0c6a542c3b9023a2bca541c50d169929fe113825294f3070c22b4a758a8a150c1a147d18fa22be213bc49701f311bc25d405596e2015407c8a830afe16442c7858915122a346a78a8e83130ee457840f981f201545b8838b04ee0d745ab857f0b1e16245ba8d4f16ed03e602a8277071601e407c8b6f0b222d5a07cc38d16f61abc2c284a1093e2e1202ac27703120d741af80f914fe2a1c5428055092a047453c83b9068e19f464b811f07ba0e7c53a40f984ee06241ae8ab3071603e255cc39f06612a2e23888b78932165c25d40f984ee06241ae835f16c6047457c811f16ae2ae412f80f88313062445b8a7f15122a1c5458055023a29e41dc83470d0218fc6a38a8295ef) (q (ReplayFast.packedGroup 6 0x25fc0d1883e867f0ffc1f68097070635ac68e89f31702010c19f4c0584be276a5c2c99d003e01245aa8d830bfe17f4640838b13fe30142818d6704ba2e12602c42d0912124c5058a1f1ac20d6419989f2970b01240928123071627fc0338117079201ac66e89da96ab2674575c19313b52a760c8897e9397107c09b4871880e0b442db483781ee15844b04767880e365a3b2c123028d1cbe4c48197136d1c8e4ce895b13fe35444ed40e198ee038229bc3b90cf101fe03f878a8a5f14140c245138082333a273c04f195a34c2261c49709f909de24e8c8a808f013c1a34029808e26dc4d5802911c2067c03986030d4209da229c4870c6d09de2c88277135e07cc4c44277824a049c653896b08c212a424489888053011c4db89ab0b22240c229815112d626240d5802908c2066c244872109521a7434d8c8104ee0ccc4d9835b135d114e02389b71356114c2c88125024e006c1928327135e26cc22f811f023a24c44a583b91809114e01c8037006a26bc4b58b5512610316092812708a62a72023c15d07fe04941f68127008e031400d832506fe0c944d7844f08de0fb41fd89cb09c616ec4e183ab073a1d9a245c04f033201c20d6c19300e10316481815112d600a415282b703c61144023807502ba11bc062818b0916139c66081ad06be26cc470804f04ee344a245c98902a225ac15282b703c6114423782ad07da0acc27384e5097233041a0853f138617142cc89ab04e209544e3823d04c21cda062c0c511c205444b58989091606344d5448b87fe0fb4390835f06fe1c8a13bc98900b612540a8896b024a048c2818cc3151a0d1c4a583b5022e09744d5818d08cd03160a8896b1312063c36c4075824a049c69f404780ea26bc39788e1008e062c00e800b001a05742378cc1018a122c263827708ae138c2bf85130b6214dc4e184690a5d122e4d7831d08de0fb415983fb137e12ec4e5859b0b32270c1d5851f138e11a41ce8cc90a2a115c24587650cda130c34a40c58936031441b89b2818b0adc15681270246125c10480c48e5f01d43974865888a13aa397c9af006a24c41f683fb073e0eb466087f8808f01d44d7801d008e238401b803512d624c4236839f066a19dc2f88b851355011e397815d08de131c03a8069135e0fb41fd8cc110e2139c4988047075a059c1cf88568e5f01d44d7872f11c221c44988865151d21c600e804112d635ac432c6770f671814039472f80ea26bc1f683fb006a24c41d6839f137e0adc156898904121cbc48b81f50f6501d60ae82b7054a011401c81e312d623844328074906f0e2c48b415f84c220da03ac03911c2007403a815f093612644c489b3138e1bde1db867880eb11bc19d835913660e2403a89be82bf00e4470804512d6007403985ff193a272c64d89c31a3a26aa0aec6f71376240c0ae89af00722384022896b10ca2bac0af4865833226aa0aec90313761bdc00e846510ca07344b5803700822384498815d0cee1814036804d131121961f683ff065a0e1437b82a5056e07a4432804110e13726027806c90e324c419683ed07f621c2432c3ed07fe0cb41c2890313761bdc00e82a5056e07a443288e112d611944d5819902be18cc650833290cb25ac01a893110ca08ec4d54865854a0acc43246b38d660cca432c25310c921c61d6839f10e125ce4b98045007223624b9c8e9006e25ca397c1270246031237bc2a5056e07a41ff83ed1376240c37b838312d6073439746f787fe04941f6812702a2329c00d83850ded1cc617283088e5f0494093872f0e62006a0d6c35b06b206b2053c41105b6029a57ac3b715ea346a195c32b064e0f32264c5af099210026e3c3910759333e128817a8d8314ec2a48456888f111c21d85528ca30fdc1f883ce841f1b246d0417b88fe05ea105c20f0556082a2d9cccf0411090e29382cf09a616cc36086c30ca219141214dc5860e370e18785ce9b6f10346db4dc1872e034a641c2d7190536fe1f383ce9b7b13dc6ddc2f3083e17426dcc47b02ed34ee06a8d3a9b6f1764641465f8b521574112865f0b9d32360568c8c9b6b150412a464d8c9a07ea6d9c47b02e91936315864c848705640e7829b048536c627b85cc9b5f1b246c84dad8baa36ae2a085c49b530b9c6c5c4171b15369e2908c449b4b0b9c2e74d91883636426d1c2cb0a5a16d26d0c41d05e636426cfc285060d36761f883829b3711e41a04d998ab203bc13a4c21883e30826cbc3071b2b311c2db4c7587ee0e0a313c0eb075d09ae1658c750b6904e6175841901ee157c09c826b0ca6189a6c9c18f1721364627a85d09b17156c2e74d858b7607926bcc16504a9351e1c883cc9a77148412b4d2d82fa09a255bc49d156d34061798c350b9d3346250834e997713ec2e84c7598ea0912330c6cd0d7a1982647c2b103c931f615581e4985b025c09945258a4a3112613cc650b69308e2b085ce98430bb42ae85ce983312846bc4c1788fe05d20b9c04102e5290e077855904e528c623a8174945f305c518805b00b228ba518cc171486015c5184c17809601340278b028cf3013424a80710cf20d1a602c39f005e31f419a4bdf88ea00dc0bb435586ba0d525d9c4731a59195e68e823d0cad29ce2388a72970311c42398c1696cf00c468e8c7f19912d3624a8184966304ec559c063191d192623080230bfe) (ReplayFast.packedGroup 6 0x86e0928127043507d62428581095102a612f818680bf14fc2e2403381522384019807500be00a4670831f06f607d202fc07907ea0fec3b4802900c2017c1e689b312960ee43f8417588da05d23b4c03300ea34d418f81f48d1304741e74033800e00cc014431f824e07840504175806205d20fac96b135e00c40fa4015802a336a0fac00d00ea049c05081c703c225ac2368175866631fc65e40a980ea02a44d98175071226fc24b8c8a81530c7c0328917055a0adc1038989009a05d424d800d00ea02a44818c7b0d1102a618f82ad056e01941038989009a05d424d8075001a02a403885fd0a0607d4344cd23137d0c7e193831f131201340ba800d00ea04940938029003602a469b8151135e25ac236860980e217fc21bcc8106650c7e0038029007624c401e896b007e26bc0068b6b135505d60ba89b68437054401e801a82eb05d410d8007007e00ec00689af12620c7c48b80490c110c7e0918cb4843705d421b868900ea049c050821b18fe0c7a344cce102e910de0ba80a900e90c7e1bd8cb9135d086e0068075038e0784344896a8153049c00e8025004626bc4b5837b03c202a20bac989043605d418f802900c600344d985371295086e0ba89b304360c7e00f89028437245c00682ad056e081c03a838f137e131c10d84e7138d07d6247818503ea245a0bac2ad0052019415b8207001a01d44c489171206007c66c89bf098e127c27f400d80ea003418f811791c226240c989aa80ff00f421b400d80ea1da4006831f0e81003600684ef031607641018007056e0ab463c807e801b0c7c0c581170e82125c263846f054a0acc0a8820303b20104006817509ca1b0412b4117822e26840c989de822f0c7c08b8121063e062c3b54117863e062c08b876b8e8201041014117863e062c08b87410cdf01141014117863e234c237818b11d21dac3a08203000e22dc47288dd024a0ab4159812304e223ec08b826109260ed4337476b863e062c15282b30e82095c0ec8a308ed301d418f85198a3223bc46e819511c91d063b588d911ba063447246498ed2192447745198a321d023b5c76b0332064c4b3476b931a063c4b747698ed226640c7897a8ed3065c0ce89668e83275c0cb898c8c9323740c888d88a33067c0c98998886f11ec0f08176863f047408f85190c92062c18f87c306be0d741fa83fb079a062c15682b304de1dac3b4825f031a10dc1dc80790e8110de1ff83f507da0fec4d9843712f11d0609281270e821d0c00d476987f60fb41d68125024e24b44ca876913211f0e0c58649063e11bc041805d00c21f0c48a899513121adc1c789a08f871dac1fa83fb079a0acc156826f0316097c0c687c313660ee43eb47c388de10dc35b897712260e3c4c0476b8316251c0c6894b086e250a18fc76b063e26323b5c933129e04941fa83ed07f6049c1af835d075a273c1e689d30ed30e7c1dc876b0ed201e400d431f929e015c0a5893307ea0fec041805d00c2246c1e689d3077212543e18d35063e241a3e1c93307da0fec1d689cf073e22ea324c18b007219244a78933139e263402b839f00fa0cfc69e84bf13a612642bf8af513cd19261fd83ed00720eb415282b3006e094c03482ad04de19244a1892912ce25cc1cf825f00fa2262324c3fb07da0eb40c6892d132208ec1cf87c28a33062c28c89d7136e10dc4bd818d1331146628c8989032a26aa297c361010514660c584370a0314040cd8191131914064b7819512cd10de01b8202867f11bc62f421b893a1402101c1d91b7107461d48cae82bb11ac1208b368177126c5d9407f8422086a03ac0bb124610dc101807f121a00fc0ae835b00c201d4649415d80fe080c05d892302ba25fc46688f30046012419f8b55133a276c03785ff0bfa074464e85031416347466e8d251436165c50f433f93fe02ec1c5892284070fb41ff837d13e602ec491815d12fe01fc486833f19c2071c01988f30092080c0cc89da840711b40188cd3197902ee0ae897f00fe24341ff83ed024e048c4dd833f038e19240328519017627cc1be81ef040600c42368ce1142e2674019848f11e6063c026852f197919264dd81230c921c8e10180c08c9327fc1c48a168a3301fc486803f13760cfc093812300ca02ec03a82030426285c5d9850d14150cfe1ff83ed024e0024050803f06f9057603f890d007a049c4dd81d7014101fe4ce833f11e62bac28c833f11e601fc49183ff07da025c1c1864914161c8c0ae81a30f151c8e026806500c61c8a324c33f11e6007c026806f0bfe320428c807f12460ffc1f680970706049409384a5167e27cc6538ca300ca0da228cc33f11e6007c03f88cd12fe1464505819d133a0134286864900dd14664ce897f127227cc19f88f3031e0cfc479804d003e01fc49183ff07da025c1c1806f0bfa140c66187ef02460d644ff849508ce14641a3818504ba256c1da81ef156524e619f88f3003e35ac33b8605133a0134379c18f00dd0cfe03f8923024e048c61e407f87fe0fb404b8383024a049c19f88f3133a0e341c58a1713fe0c9c24f806119260d74505807f0de6006a03fc037153a01fa21bc38b13fd0cfe4ce8aeb1b06201c0438049133a2e144ad814b003e0ffc1f6809707060ab41598d830bfe320464e838b13fe26ec6028d6719e610dc50585e7018e24e44ed826f067e)))) (q (q (ReplayFast.packedGroup 6 0xb2430d8df483fb085417b82d503f9389610982fb195d375e1738dd69c47020425c4e17857e385a710c2c3061514fe29f8c5a9c3f37d4634890c8cd30b4436686d5189219a270ec151035516862b685a09c373124332405f8822017a70cc5d70635186e06f861a9c2f0b9c70ac2870611381e2ae8e069c2710946824e098c461b244e58dbb015a3822708c0810241383e24a8c4e9c1b006400580a08a7b104c29e4e0b8a7e1672704c4ef0421381e176841f1236197c05681b5040d381628b85748b831334641453d89b614f42e04e038936115a700c53f0b8116ce17d82171c0218ac36988ef1b76156427785b29c03085c179841f139604d405680ef11a60ac45514c4985a231226ffc22d154537f623a81789bf7047c1b54b7f8c461b2452182b116fd07f60dd8c670d9a18945bf41f983fa0a640fc4df9821a0eca6fbc47503cd349669286ba9beb0b2420280df025d319e16884070c821af46334b7f85e62dfa4bbc2eb12ed319e3f88c670b6d1986203866118412d8e0228b629893190435e8c49047e31126f9c15916c137c6238854e9bdf025c1c04da3858a368c1824ded85ee085418d461b8c360912310c40705a218843f84daf83d2079401e8b7c8a6b00f401d82528a6336bc331442f8a6a10bc29840a585ce3642020ccb500ca01741b2403584ae010412a400f806a06a2003c00f000e02926f5c41f05e604d26f4c2db0a9610442e44de7832632e246cc2f311b1272e17989ca9bcb1b246104de386920da26f0c2e10609377e0c78ba09bbb11d423882589bb70e44644c3371911376623b84e49baf310c2e84dd58bee14426e9cbbf168607345354c359b760bcc20f8c349ba3017465a4dcf98d605da4a3c47b09c9174e176841b0ac2174a2a1c2270a86251a690c5af1a41373620b85d09aa3134c4de44458722103c19b83aa841b111427241138d9235442d482eb0c461b244e58265015a196c0da820c821f044c087801a84cb0bb420f88ef04ca04d24dbc5ad136d372e160830a9b8f11ec12a4a43883e0bcc31186c9148536e6129847f04ad36de0db8d969b631b4c2e94daf8d9223ba6d3c2e706152f7e1788bde9b47311c6224d9d894215d26cbc4f90c99291618686d294830464129497b83362e42310c62112f528ce5208a33033629126c9c3f907d60eb26c6c1bb04260792602c2c31809113e2278b491b26293a227c44f032e067459945938742164a6c1c05d040d35e60848aa29ad70ac412481e499fb33f41034c7d98fa0c6a63cc2e918f1113e51a8191147d1126224844f09f92e162ac80ef170934a624c8d290ae935462778dba9a7b094c69e86210d8e369a69fc55b123534f606a8d3b85a2312269bc59b0bb934d608d82568aa30bcc20f85511b7534961768dae995f0bcc6574d2385da3642689c22704dd2dc6168840716e125ee36385b891c325ec0a3472f8e5e2382680c8e319ef26b40cf89b899e7157c5e24ce18a9a095266dc9ad1316064c4714cd993da28540cd898699a712642ba4ccf87321002660c41905e6239407b85509977091c15e4cb9974229240cc8b40995f06ec1038c71015a13bc4e586931b7532b61ce8bec99270bfc6254c7b81aa31ea646c2c50b6931fe2f9866498f7025c0954c798aba36c263bc2c30c3d317e2a280eb04b1250e16c894304a530ee20c8c3a92b7152c4ad4c238b760962602c40502612f7e20d8cba9767042c1a583d0970b15444774a4391de290c09a4b8182aa274a081c2e702052dfe6dd8c8d13952dc62db8c690fe12dae1f28d9c837f16bc0df82bc96bf0b640b8854304a9040e35d86c711b219a207ec10301f92d5650b8c48969b047c12c4b378cca0c2a578c0f708322bae1828a9d986e04d253cc1250452312a50fc40705a2287c09749df8172277a534c16f01ce096250fcc691889286e19b8dc6942f3154185499d881e2672505c2d90562091c0f149ff844e23a24dfc2b105460adc4df49f385620a8c12a49df816e006a4edc0e3003526264c486c693a708a400d49cf85b2312c630822b08ad19362f482ef0c9926fe6308a79057926ee01e8b7086570cac22b49b784560af24d7c2bd18c206fc22b49a1807e0d0a28dc51b08ad0a6e1b5836100c21aba0fbc29b03ed267619b837c93330e4c1d54995837e35524c8c2e5026d26262fd830a930306fc265497f807a29a24bdc227119925de07b8973883204d24b3c3f706f909ce113810504e5256e19b83b0928f159c1384943856207aa49cc24703d524c61138aa2925b079c0f581bb043d159e2b3856b08ad0c7e24a831e835b01340d6492985e232ea0fac45d03e9248e03b81a884870a24121491b883e34020f9c19503e5245e16c8d78837305340dc48ef883e23ba472c2ed11c922de16d88b68fe30b443f84915806235aa489c05b169924362018da2920f127c6c6468f80b21a3a481c04516bd23ee16b8db691e706945ef48ef85e6173a474c2d1080e190435e812f1a763112472c41718452376160830491b3107c31186c9026a098c2e740e1810e009c07048d385f6081a313c5450c4d233608282fd04dd22de2a085c291330b6464782548fe3101c09847ef89c2171a3ebc37306ee10023e1c02508be121c0388cf50bfe17f46408cc3066a0f5c023476b8046118467a476986be2bc22c0c19519ed0c7e5468d0f16fd) (ReplayFast.packedGroup 6 0x166404580cb115e14f445540cb811612cc25885990196214c29e8848819716642cb84b108ea11bc239808b0966032c1428b610b32165c258847508de11cc04584b301960a140ad84730b2e16642bf8c0d1afa2fb2065c4590afe03c445b813310a609fc06680ca826730345f68b610fea00c421785ef066903362ac856d019903c6449853d1115033645b8259118a232c06a8c5f082e0b0c45f8da5080a17cc36640cb914222dc43f408b82fa12cc239846f08ea12c422c859709321664099843d0116032c41c86b304fe21fa065c08b0b3212642cb84b108ea11bc23984b302fa04cc21e82c508b21564066828501962fb46068c0716c20b9c18e8523099e05246cf89150cc619b4364869509e21732066c83d04f22fb46038b6109a605d2065c5990932165c258847508de11cc0be8133087a11641428bed181a301c5b0831d0a46133c0a489150cda1a545d0817f01960ed444b40cb831e125452c835517e9022e2cc84990b2e12c423a846f08e612cc0be8133087a110c22085590ada022c17e80f1076221541428bc7181a301c4f68b610fea134c12088c1117221bc56d8a57081e0e141d5803b03aa076c10f83ef0196277c06643b18ab216642cb8459096211d42378473096612640be8133087a15b407882c505ce0ec442687570eb20a146cf8bed181a301c5b086630a46133c36489150b9a19b427886948763166424c8597096211d4237847302fa04cc21e8559157d022e2b685990932165c258847508de11cc0be8133087a156404580f1912a2afc447408b896215b412e85990932165c23a846f08e612cc0be8133087a0b142d385590762215444b87610ebe20a414282e508320a545f68c0d16c2198c332815b046e188c48a829d026a04dc336808b01ea03c21d8c2e70b960ec43a545cb81aa172a3a5cabf1176100c29689888b970b9c436443d911210f422c85cb116231ac27a8b87047a30ba2e5c8b10e9a1d2c5f68c0d180e2d8429184cf122a19b434a84f109fa302a099c86b04b203544f9855918be22b420382d10f5a134c43482d903d6025c09986190d92172c45846b397da301c5b084d300621aca435c25901aa317c43582e110db0b145aa486b90d621b244bc8a30ada231a436c89d117a089c3d68b5f09a621b2435c86b0ada343444b486b967a226c1138407118e2d7c1738d9510d52cf621f85590afa089c5af8abf10de230426987ac957f0b9c20b8dc31b4d1fd66568c0c82fb16642cb84b108de05f472687f494af0fdc1f483aa948f10846a34a3b87de10aa3d6cc1b18550a3e1478a3b14ae0634523428f851e06640c98b3c851f2d6c0c78b9c82fb166423a846f1c9e2ed42cc84750b2e116472784d316da05f4147863396c2377c52c428f8c66379a0bec5990b2e116423a846f1c9e134c7288c7d16da08545a68e530c662d045c4839d065e0c0c2bf86730cb205f411f811f157d05f63d6817d051d18ce018818d1a062edc319839d19420cd2729cb61181a00c41ce83350cee17c40b18241023e2b6a681c163031a08f45db4ba79a060f725b6ce4f08e611d42cc8b6d17da06345d34e5189a605143d24bb5980e2e0c0c68bb49afb0e746be4e4f828a393a63ec2d518f9393e259879098370e7460d4d0d881634342154e4d85ae170a725c409187d35661138d589b2b0b142698d951b95310e1738c431b21017e2eb805e9b8b0b9c6e24e1589560d82696c2bf050e34b24adc2f31b15241e15f8e148f8703ac4ad476b809e1f0a0cec19d0ed5122e011848a8af716542bd42b780ce241a152c2b70066133415281e88cbf0bb432f4ced858633b2724c2cd026133b6676813096e7038c5b94e4788fa0d0a4d0c37b13413916166812e9c870b6c2e44e3d82a238f2647c0a302de323c29a4e4183ae0e0271fc2d902de29a466782529c7b054c0f24da7858a369a5b9c39716e538ee238847504a938e62398340916715742b088b2986f30dc6e54d6b85ce2622667c2d91ad51b0616d86c10b9108ae11482b50456333a71bc2c30e6130e60a881ae972305440d44b7384522dca432c43b10c92cee172830a966b096412b82d902ed26be16c89ae93b700ec4ed49a188f2268252ac061006e020a51cc2e5187128de02b80a8946728e452a8a37032206745194a559472067c0ca8a32946f28dc0cb8b34947328e452a818d033228ca52acb9b031e295251ccb591676064c51c413b8276048244cc17108e22262527ca4f17162e440cf8a3e949f38dc5278195149538de0cb8193177938b611480e301a5344e0318d129c4725dc3e749d398c2274c15e4c47988e0a52670c15102aa3382700c06300ba04824c4c2c513123232670c455088633826eac2c1058a1ea2696c2e71886362a632c4111c01033609180cd02792b4e6ea86d08b830fb42e0800c8c3714a430d45b798ca16da28dc5211c5909b623f854e819b0af413680cc86530ca428d84008a3b06ac71181a8846708f411d8ad2819b033428e823283ef05f414181f71a5938d623b85549c6703fc6ff4e3198862392717c5451ab134ce1648e06802f00ec00b8d3296ff0bec5bf4de79bce28f270cc2d705ea386202fc2d700bd091615f8244998f12846634e2d81aa09125c2c2fb05e6107c5518b8504e11fbe16e87ee9bc330dc6f04e2b85ba0af2714c47d0aa5389e23d84e28c37)) (q (ReplayFast.packedGroup 6 0x6144f081ef09fd07d6193818b0b5e0ff42d682bb07e60fac1e484a1198e15f42b98459096609742bf818713b101ce0d0818b055e0ad4137832b034601cc473898f13b22544026848903ea27a422989d10a6e117c2d684a90afe1594352831f13b914de35086031a95114e0d189d9091216bc1fe82bb07e60fac0a883250902331c4ea85cd07e6054419283eb0b5e0ff415d8481198e27540d088e703462764244818b0b5a16ac67789e508a605940ec826d13ba15fc685445387e6054419283eb0b5e0ff415d8481198e27542898935004214da0fac1a100e6239c4c7804d12a20cac0d189d9031633ec31e85030c061a6c22981f513ca144c6b2893489e316b42d5845f095207d42bf826d13c9114e19581a300e627640c581d913ba156427885ef063f14244f0407386560c7c22985f30316068c039899a8c6b162405545f386560c7c2f985650d56114c0c580739a4e18f4301818b00e517ce18f832b08a6062c2c384850aca17cc4cf89491346116c254869b19861a3c2f789968acb16bc2d585648be7013421e8cdc8bdf16bc6484453834606840c588f111be235c2c384530b1a23dc24f869111d916362d785ab0a1223d42b2c1d9128d114e0c58cfb0a061a6c0d085af0b5a05441e288eb08a623b4193845708f623d428484fd11ed0c7e19581a3056a0abc13781a1031616b418f856511e2237c46b88fd091215e42508503078a15d434d88eb0afe18da2b2c3270b5e0ff415d83f307d605442b28949134e012c2508cc7078a11fc4c98643134915962c684a10aca284a2c6c04d064e16bc2d68151078a115c22c847f0be616342f7857c8b1b258c511858d015117be244804d0b5a0fcc1fc83cf0aea15fc05484a912a6257c2f7869c8be727c43218a108bdf320468f431f8656068c15a82af04de06840c5831f078a28bc2d686350bde23c446f88fd11d6097c2ba845f0afe061a2f7c6350be617ba31ac5ad12b2258c4ab8953076215f42ba83b50afe0d1c68484528be7097c2f9868d0af227f22f9c5ad0c7618f412d860319fe01c41da80250afa27e22f7c5ad1336265c4d389930aea117c012857f19e90c7e0d0818b09060c7c46f8949132e35d403945cd98da1a6a18fc1a10656068c0c5831f093a284c47e856592c615e421ecab90c790c7e24181a1145e0cac0d182b5055e09bc0c584a3063e097c4ab895d0aca15dc21e869b0a0613e4489456587e60fe41e6431f87e60fe41e6818b0906359c281869b034615dc18f8483031627f46598a090b2a281218fc5770316120c6b385030d36068c18f843d92b232cc4b2859512bd0cae15a82af04de06841f983f902a206c423a832b087a12b424b849b07aa159447e89e9134e258c35f8a068acb0abc15a826f135a26d415c82af041215944a489a304c60ef42e684f7114d15962b2894c8b9b21d4439855b10ed159613083bd0b12229221ec151056a0abc13781a1036211d419585af0b5a0f1421e84568a671d243a1855b0e8d13c64c7895113aa1a444f4443d864e0ad4157826f031610f425b853311ce263c4a889d509e22742299c3f307f20c9c1ea85331292265c4d383b704c61d0a299c32707e60fe41ea853312c635144ab4533864e097c3a487430e8e156c47e8a0713f213c60128536887b0fcc1fc832707aa0ad4157826f0e7e1d6c3b184178ac227a44d3825f12c50cae2d785ad07e61264195857c834b16142c889e8834306940d089b9082e068421e446389420f242be444193aa016c4c7443d9316140c4d68579023a253220bc1a1034a062c0a8869b1372262c4d684171392122465989c50b5e07cc4d88699093a10be28689c0882f12242c384a908be26c41e28d450a1a26d41eec49f13810f162d785ad02a20c942408456865f118c1ce832e8763121c2448996874f134c3ff43a5891212a21c2c59719d10bc620f82f10bd213ec3158db083f70b8c185829703f50d3e05a8db6846f0b5463341db85b610346d6417d8a661aa4342413b82762aca0adccb90326063451e4149847608f457740f186da0e0a066c18d172d00562cc801514b203342cc80f1002a29643b48bf50116165c606835f070a15fc5d0849515f100562cc82371642012c0ad8a6f003e01b42cc8237164200545fa83b9029217f20adc59901e208dc590801517ea0ee42cb8c0d011615fc0ed838502b605f20edc59901e208dc590801517ea0ee402584b7174204cc340860503b62d840ea8bc6802b166424c8597011603c411b835900d234646b683b1068227ac4f6801506ea0d3c1d3401581e2022c1ac85990b2e01a411b8d19068212646b683b1074a103c4f589ed002a1f5c1a7c3c5069d005604584990706334431a836d0aca00521d8c0691a320d042078c3f069d0e161cd83a10682010c56d423781e2166411b8bf506b2358211bc599178e16641c58389153e32c4605417f834605fa0edc0230de507560eb890282fb0ee41ee40f18b322fb42cb8c0d01e2296468f86770c0a00940be8b21009601b20bfc1d7137505f62cc8bed0b2e30340788a591a3e19dc302808b02fa0d5c1b1417d893235845fa84bd009e00940c5806e82eb0b1c11b8389154903c62cc85970fea2fb4606857f01e211a45d3415b8d0605266618ba10267125466b40f1876a0d545fa83b9019b047459040cb83de244a045c17d0962) (q (ReplayFast.packedGroup 6 0x11fc09d41b193a206544c941a190a6212c296883883070c642f0416d8326349a09dc0010b5a16ac6c78d930a99032600083fd07d60dfc03f837c817f018c6514073808e26e2031c00107fa0fac33781d50705011e0a8847500cd00762d68d9c80030684039816d000202fc02381b1133600742bf80631426060c02281f50276032449b41f58316284c693863d0c06075c485801f0359060e03189f1004a062c0fa8a1282d30134038413b8a26167a064c6b50156284411a817a80c7060c4f883c5093a283c1f9816902a20fac2d783fd05760c9466389fd0ad2159c0d0813b071e248403180c9086504ee1c78921126e008470781ef0275060e012826d035a17fc640828d141a11940c1428d83b2144c547893684db28442348183804a01340c5860882d301340c585ad087612044f88025030627f424a81691ace09742be83b50cf1060e4f8804d031616bc2d683c90afa09740b48d670306123c0f784ff141d05a601286a6803b011c05f800102da01cc0c585af0b5a054400e83c513e20c74136832708ae116423d847f02d22834508828d079215ca146c99b02960abc2d582b504e2284c24982611a4e160c28a863f1152219c268843884db011c000801d1336062c4fe826d030b16b42b98575076a09740c2401d817e0004023899b009a06840d8818b090609b4250849d13fa283c00e857704ba10f46b3401d876a19e41c7801d003e248448581d719d509b60008047133606840d880bf02da062c15782b504e2284c1308d270c7619640c585ad0b561594506832b0b06285450885df051a09b2195c5ab1152134c4338a150432177a023c16d07e60abc15a83f902a2068c23a8067008e12b424c84af04e20f2c15382af06560c6c1bd83a51146226c2ad8a26874b0a0445888b3144d0dee44f88c911861584513432b8b56061e2ee81450bbd011e0a8847500ce068c05f816d00e616bc2d683c508ae011c4f78025031616b419581870b322822195c997140e07d669384b30c79011e1f982af056a0fe40238271139207d425b87630e7e15841e5875a83eb07d419585890edd0cae1f983f90ac215741e5876c83eb0ad4157827107e60fe41e58532808f011c1f583f903ea16642cb84b707561d541ce8a2483eb16b40c3c573021a15d20c2cd150265011e0c585ad132612540c289f9030e15cc2ba83b504ba119c6878046830f16644fd41859326062c693863d0cba34c205fc001034223c40d188e280cf16bc2d683271c0500060b680730342062c25281b103ea061c46f88eb08be02fc476818500020d5c47e858704c20e940d088fd08be12240c585ad0b561a7434d8c810d5a019c1da85630a2a35bc47c833511aa11fc278406780ce068419586ae830b068405f88ed0912062c2d681f30d36140c66e8d6711fa097423140bf8342062c0f9845f00b61b2c47e84890d3a1a6c6408503198606146b3834703de09741da850711ee0e3c4688063017e233c18fc02b0665061e0fa81a1094a06c40b680730316114c0c3831f004a117c67a431f890e264c21889f9063e013c243869b0a06330c0c28d67068e07bc12e83b50a0e27dc1c78b311239061e22981f5034212940d8816d00e6062c0a8837b132601340c384319a4e140c34d8489063f342c2b289f4830f27bc2d689f9063e0f2425084590afa09740c3437b88a605b4039818b08be10c4284837b19021a7425483a507620d5c4d3437b831605b4229843108be0dec30186a1074a13121bdc18b02da114c218837b0989142622f848509521a7434d8c810a06349c262cd1f134910c622f8025031610c42428437895210dc34e443188fe117c2d783fd0b5a0aec1f983eb02a213141938457198e120c25486a10c0610c2278c39b04a21552262c45f004a265c1d286a10967180c0d644538b2205b2218c9a706f701346a5431f8b5e0ff415d83f307d627e44f78327198d07d60b6859102da068425281b103ea0c7c218818b06f6114c22d845d0aca2872229c01f19e910c625983a908a50dee0d084a5036210c41e285ab08b611744888a1d03ae0dec4324431831605b40d084a5036207d418f84b308620e9455c86a088630f14218801f1202075c28989a519de1a6c6618d31134e12741c489a2886310c467a81d908ba144c4d244b3831612cc49785910042159421844b38b220f14241818b096600846a2893f093a0e2449d44b399ea313c22d84f903de030c2b28a1888a70d1425281a106d235fa218c99f08b633d218fc1f5034212940d8816d11be06841e2818b1a8a23f424e831e83a301140e841f5878a068425281b103ea23b4195c49f063f163447b41f582da068425281b1078a159403589971402013422d8509140612743658a0680d70f1424083250b5e0ff415d83f307d60544663849f03ea2884284806a83eb0f1424f850d1432268c22d804d0d9505b60b681f513b105b60b689d1078a0684473898f009a062c25281b1090615944ee850913c212744f485851a161a6c2818431030905b60b689d503ea27640d088e703161daa0fac1a3135905b62d785ad02a20c9c0b689d908ea380a0b6c98f02a201cc0d088e7009a07d44f48327094a06c40b6849f13c214242b289dc82db117c24981a111ce0c74026814b031616bc2d6815108ae11ec23f816d13ba279427885150d3a1a6c34b8503098a) (ReplayFast.packedGroup 6 0xeac0d0418589320612229c2af056a15641388cbe8893285c098443d87a60bec0dd8227189a29e409382a50a6a006c689820685470ac41518252887312fc24c808b097910c65ef86930bd10f4e21c866307a610c4388443987a60c943884433857e367a218c2e71c410f4e1e986ec82770b0c09d442f8bae1fba1eec2f51a9d0f4e0a28700878b0bdc10a8c7087471d3c1d1818d12f50e960008975073a260a0f2c2b903c90e8e5c5819117790e3e1698a8686f716dc6dd41e580020792096c0d5012e04b21b2c2db1b550d461728e20865709e415f8de112ed0c9e140829484e70bf413941b7836e02d432643258d92029218fc2cb0bca243218ec16504b10aee1c4838b15210a7621083cc84db0bdc6664237884210aa0ebc4130b8906c62828d1c8197032c69d41a5829a053c14e413b85ce0c22065cc6910e1032606a8a1e810f133404b8b7080df152c6ac406b842a08da031c35f08e61ada02ec4a10d31011e4f685911429001e1f983f90796237c47e88ed04c20edc44d400180d601740038001008e032c33780fc808f018c000800716c6021c03780470aee0fe41f58626808f001c1e2806f0ad612840eb8046810f001c035805d0002021c05f866f0b22277205fc5911359021e00383c500de15a4031800110a20cdc42d406f80c601ac2528007078a00045b183f307f232ac043806f034a21744288349079501be000800700d6011c02e806f01fa02fc337835b01922802099c2d10ecd03f64c58195135901be035805d000e0f14000849f019619bc03740cb933e06544ee4087876a021c023800706b60d42043c047010e0ee41db811d12c5021e50383bb023a255a039c9b5076e2722031c0071b12018c240804707a604ec0038481008e0f4c1e2849d1b12018c035806f936a26b44c58133139101ae023805d000e0004035835f141a19bc4dc406b800e00045b18d7f017e03ac15382b504ae151425f89b8808f011c037806b00e626d2035c04700de26d400383c5093e10ba023c06f00ba001c000866f140223d44ee804700d62832037c05d000e0f14000834500de02fc337808701930e2450c4087892e0da2037c8e3009e017400383c5000226f44c5807f120a007c04389b9085e33dc03785fd0a06032c0614087892e0e244e0405d8192021c47180c901fa26d400080071206133415c82a7019207a40d88001000e2d8c0228325056a0fe40a8805c81fb0004003835b14a9017602e808d196a329c07e89db01a503260438007078a02fc064835f008e125c476838911ed032600380631b1200045b182a707e60fac2d582b5019210ac18c8e2f0bbd0326000800716c6018c6c485ab019215140c185a2819316ac2ee80c883af0fcc15782b507f204741378197879a15da099c1951a89021e00383c50a1e021c099413b93820e244da41338a1626e424b89c0810f01a4000800716c608d41e280bf0a1604cc1b4849f010d04ce24b84991442278431a89a28193143c50a40878a1e142c50740078192021c0238007026627c44cd802508ca013419986770c0a01bc0c989d88267143c064c00700d2021c023836b010e011c00380c90002212409982bb141a065c4cf4133810e011c67b8006810f04cc04389fd000e01a41b280c9000221240cb8996810f001c0998069019216bc2d6815108ea021c500850b1406125c22b83630ea1021e064831c800f04cc0038047136a001c0998047019216bc15d8a010a1604ea003c133000209b447689fd006e001c484852f026600dc02e8087123d001e18f8037019200040eb80070a5d021e09989ef000200ac59f80870ce2182c04d838d038e373c501431f826626d2136c26d063e143419385af19222862193c327019216bc2d6815108f60aec1ee8456863f09b40648a0d057626e2136c3270b5e16b40a8850b04da143c4f88a0f093e115c23f8a11065e19cc307811d023e256449b89d9047e356a136c50f11e107d608e80d28277130c50141338b5e04cc2618133027626e4658838b124104ee064831d02760d14000850f133e065c47a826d071624920d8c38b123104ce1c481b1019207d450789c108ea0c7450c8465000225fc487802b063e19b433b8cc30c0a04cc6e488f68267000401b8dfd054e0ad44d1849500b604cc1da8d1b151a28844ae87531a6907d61c480c9063a143c50c41b1819216bc2d581b113e211d40fa81b113e216bc28584c313ed0aee2d785ab08f60764275426d806e017429741b1836204ea0fac4e313e904ee09d80c90b5e16ac0fa89f508f613ac0ec89b083eb04ec0fa850f13e107d623a813b0b5e16b40a8850b13ee125c2248456827707d406a8345000216bc2d681511b260aec23f813b073e212c393826c857707d406a8d93068a000415d84a506c20e7c42542bb83ea03546c980c90002215c1d182bb14210a3618c85de83eb00041f583f903ea363c1d5828c863b16bc2d58e26851b0324000828d10ad0aee4f280010e4a16bc2d682af056a054423a8457093209c44d28a2304c220fa146c00101921c9442483450b5e16b41f983f902a20d8423a84570956126442d83cb07ae21620fac935068a000415385ab056a05446c981f508fe11d46dc893d06c206820fac3450b5e16b41f983f903ea0f2c49f83b70b121ca4426885d04db385422b41f58b5e0e24639893a8277))))) (q (q (q (ReplayFast.packedGroup 6 0x8e00380470046047403340a98b5a0fac2d583f90a9e13b423e83ac80e716542768ce70759019e033804300e6263c4a485910152047c49740a98b56195411d82930c620c0c32c85df052216542494073856a019c02180010b5a0a9c2d5848900e6254408f8253126a02a423e854f0b2a155c4f440a9926a000415a82a704a60fac2d583f913a20eb40548d6e80e701cc055811f124d02ae2c885ab0caa08ec1498631060619642ef82910b2a09844b140738b22118451b406780020a9c15a897112d216440ca806704a635c408d8975128a117c51b4067800225a44b88067023a2512033c489032a00042d685ab04be015c2c089751ae211f4495854f0c2a16541dd89848047001c0008463004625c44b48591032a019c268811b146e2512033c00112e225a40ca859100ce251412f8d1680cf00044c182b5054e09541f583f902360ebc49583a11119008e08e8007008e008c25280610b560c642ef8d7b0b3d008e15782b504de001c0218463094a011c2d683f30b560fe41e683190bbe15fc2cf857d093a0ec4254869b0a06330c033802313aa15e44ab40678046265a021c19b0322263a011ca8d07122572003c047025201cc00381a7097e166c011811f09a1008e0948073008e001c0d384bf0b360fac1fc802308e600e46c0834080470ad4094804700e6001c0d384bf0b32166c00082a704aa0fac1fc83ab111a0ad4157827100020a9c12a83a500460e744f289a50086288a011c2b5055e09c44e88993008627e2003c129008e000415382b50046239c46d8007097e10e42cd825511f208f447e800111b6239c15782b511be09c4021c18d02bd001e47382af056a010c47c8c9b0932126c13880068087237c00088db11ce16bc2d682a7055e0ad4290858f047a095402188fd0b322242021c3d30ab20984138873708a6220a011c129008e010c0c58001004602ec4c1800112d201344b883fd07e60fac1fc864312ea11cc03389791a8a06144c24067800225a44b882af056a0674033827109662612011c129008e010c0c58023017605840ce81ad015627a414689a68157008c0b0819d035a126c00082b5054e09540ba8589034208f405541ad93ca269451181ad100e05b20cec2af056a3584137819c8343269411e8b670e72264c239806682eb008c4f2898f009a34e41e9846b0b5e16b42d58c81193a332465e89d1038e11cc262845713ba134c3ae4161804616940d089e513aa263c220846b092a01c42ff85fd193a140c0b08cbd1226359c1c581748343008c0d08a05132e0a3668e862f03590686011804f091617fc2fe8c9d1986347468d89a5144606162cc8184817704a403980470b56166c1464043897e10e42cd84eb097e15fc1fe83eb008602ec19f837d097a2122021c3f907e60f2c00082b5054e095402181991072213411e8a23076e2812021c04313d227540278af48087000415a82a704aa0e6c0d089e507420e7449a89d1008638e20d0c5ab033206845118467140913ae00082b5054e095425f857f07fa0fcc1f585ab07f2260c4c284eb079625e402783b715ea223c29688c489d70ff41f583f901760cfc1d583a506fa22d225ec199031e263a039c12909d616ac2d680470a0a13c41f583f90a1201cc23983ab138a13fc4d8839d111901ce2d685af0a2601cc22584bc80e716b42d785130b3216ac28284f107e60fe403383cb09fe01cc66d883a8a270f4c5c884528a1316ac0c380468a0f05142ee450580020a9c15a82550b3606a425f44ff800226b44b6823d138913ae0948047000216b415382af0b560ad408e811f04a609bc0ce84eb09a213c62cd8df089d70fe41f983cf00020ad41538253135a0abc15a826f129a272413183bb1101134600084d112e2260c11f892a89a3332c11e82411269131623784e4895b00044b68905039a26f2249c263134d114e2568d5c833b16642414129937204a44cd8001035e27644be88f103320abc15a8453142606746b0895904de33c20cec9d90252266c000897d11e206640d78453142616bc639819c825300044be89d9008e0a9c15a8319023e04741298937005a08ec249890b02522564000897d13b20abc2d582b504de266c0c6825f110e221443e82e71312163c32b449393b200044be823b12b20abc2d582b5012e09bc4cd825f110e221443e87f118aa369a233c04f1579118e000846108ba260a0ceca0f071227f2054c57f09d9011e000898713da118c47f819908ce011c2498a1508c213140ce8a091ac2259402580a913510676000819d130d13162498a2713da00044c3846311fe06644d481af08a5124e233804713da00044c3846311fe124c51384c5144a08f405589a8898b124c513846311fe27b400089870332008c23884c500ce282437b89a8898b124c51389ed08ce26a4259c2610e79124e1e9846713da00044c385af0b5a0a9c15a84990906022c2cb8457144a095411e8738808f27b42bf804709061624513446784ba27b4000898708c623fc0cc82af056a26a4138826f1ac22824233863d0c06122a231c4631399120e2d68cd288d310ec2b9446393da00042318cd9142a26a4000898708c212242c884a90d3a1a6c64e85030caa15e44a0811b12c9118e1e989ed0002261c2d785ad054e0fac2d582b507f2069c4d4818d0e42114c513849908ae11c471d8473144a) (ReplayFast.packedGroup 6 0x62c08f811d002a165c5e38b19172e2f9456a83bb0d6100560a88259002a1672064c241159500560a880150e7205245a94013802600a40d0829f02aa054412a8253023215042908167033a165c70e83a301921caa0d0c1670052004c17a829f089611540aa81510aea29040cec2a50342067458541a184ce06845c542a5978a068458b41678052004c17a829f02aa05440b3871d04a6047c5c84167853e05540a8816704aa0e8c2cd80cd82a22d4c0668bc682cf059c17a874508aa112c2ba8151051b2d44130c5891685059e17a874502ce06341898bc682cf115417a844b0aea2e542c48b8a805305d437e4013851a004c15385ab08a2110c18d84e502ce00a470e82611aa21caa0b3c451088616ac272845509e20a942d584ff02ce26f2152c4ff0e590a3600982a702aa054414682a50636166c12a42a580260a9c2d5815502a2094c0758ce0852705540a88d3d04a90a3600980291c3a16ac395826108a2110c2728d50805305444dc896d0322262a009c15302aa00a416b801280530a3401482d302ea1cca130c15104c100a61468317005238345368151039a2d4a148c26b14690a360a981550027004c15e426d969e2e4c0c78a5084d7064c59940339686292c0c78b8a805300cc63084510886139418b8be08027002c0098019014200a2131c4e105ba38f2128c2f905ae3182123c1410dad061617282e70e2d05d63708175057e187c3864175828a1ba20b8c6390fa1059e269873a8273166425d40bb94720a52054c29f04dd01ae03d8167035100f62a58b748077203c409855d0fb100761d3879e800f0074152800705ee06ec16982b304120c6c01d825704a6059453980a91b0609ac0a8843d0af6271c397806b0566048c169803d1046210c42f89770abe189443088e90bae218a035c3f507f60f2a01ec57b07ea0fec091803d103615841e58820807b13bc1fa83fb0aa203bc1ea878f106e1e1a00ec01d00760bdc169831b00d600f40f08c22807b0bdc035801d000e312c0dd8c33199e00f462d8ce3040d01ae0038c4d028a20443ec88131a4601ac366401d800e0bdc0dd82d3136e31845bb81e308f604e405d801c828713842ee40bb88f60bdc1e284c7092e02ea09cc1850789007617b800718960b4c0dd81e304922ddc0a1859f003a04741e88138828709dc1e2413985ee0b4c0dd81e318a605bc0038c4b189a081c0a28c6114f202fc05682230efa1e4440787d910160a0c09c401d800e0bdc16981bb03c6312c1248b7706360f1413b801d16ee0bdc169831b078a131c52781bb03c611ec62984e30bb21e4201dc1bb000e0b4c17b803b14160a9415e403b800e0bdc0dd82d3063608240a18c3302e205941238251057a02a4135803b198a15fc2cc8119135626cc4e389c31296124428a826302e900ee17b81bb028630cc1698007048e0af4054803b04d70194103403b8376050c61982d305ee001c12382bd01520fb413583ff06fa360c0b8803b06d203ac1a0426b85ee06ec0a18c3305a6001c12382bd024e323a0a1c2f70376050c26f8cfc849728d40f2c19f1685050e17b8007099a00cc625824b03760b4c01d82090636131c05d849d092e09b4671801d89c2167c283400785ee0b4c18d82b50b5616b415c8001000e0954129801d03ca078c23b81430a9a26842cd8dfa82870b4c15a800104a60bdc15c801d04aa079423b80d50a420c6c00385af0b5a16ac2a283a9041217740a1826b143e1c54657877084d7008c0c2849706c100760a282d3056a000412982b905ee09ac00e820684d70ad4169800104aa148412985af0b560bdc18d8d371bb212b41358001035509ae06a85ab04d6047c680426b943e20c2130c1ab07461c6a10dcaaf07722b320d7c471190d06b61618c7f0275069e32086bd1a7631442da41a184c6097c5ca419d962e098457f419780fa01e400d4185898e127c0114183858a2cea070cd3b01c21fc20bac68f077a34aa0b0c03f13420d0c23e85c882bf0f4c4d7412987a61b0208dc3d31701043e1e989d281fb0f4c08740e987a6150a05fc3d313bd02ee1e989ce81570f4c4df40a987a6086a039c3d30acd019e1e980e8808f0f4c66f404387a6151a011c3d308ad006e1e9801a803b00ec6754007800e1294000801d035e008c15382b5008602ac00384a5000200740d78023056a0abc023806710a21654138883d0a4216ac03985e1108a16ac42982c510aa31140818141103d01ce02385db109d019e02180bf000d010e0238319000e1294000801d035e008c42a85ab10a6011c15382b50bbe2114021883904aa1514290884b080635aa021c007094a000400e81af0046215417385ab10a60b142bf804301aa019c039883d044a09e4135898f063e0c1c22e84890cc612a4364869f11ca17b2039c007094a000400e81af004621542d58853055e0ad4138856d0ab22afc42640678b56001c01184a5000200740d7840710a5010e00384a5000200740d7802310aa16ac4298047054e0abc1f582b507f2094c41c84d10a4202a40398271107a0bb402185db108a09e46d14043808e16ac0c140238002008c0218970804700040cd819512d1007600384a5008e000415382af056a008c07e81ab023a09bc033801d0157095427f8838803b0fcc1fc8595003a065a033c855055e0ad4137883d07e60fe41e784171099)) (q (ReplayFast.packedGroup 6 0x2022225c44b1009115e3e68e1f10310f8e1f1809d002511562f487ae88a70b9448343ad88a60eb43c24453850a09fc3de423184623702228c0a3024111361f38b7a8897205429687c888930ac449c444389be136400a43e387c6004a0f1c1bb0426078a12bc59504ad11060008cba887b12ac2588014827b0bfc09e441789920ea21f1c0471abd04060858100845b08b41d341f78aba07da080c10100250eb613c8786874b0a8c6c2825883cf059462981e70b7627ca19ecc651c16135401140fb866e0d8a002c0fb04b60012194c531064d061621f844c81c306140704005830a0012191c1850bc50c860c28694863f06142f3431786c2128414d41c983922d82188c2e70bf224a2187c80b06220c3a057c051015e04c63208130855f101c1574311901a0c4421887b48263061416884071a7604c406380271851099617985a90c461b24132865a862b0b4c11388e906090c4e1138b8486230c443e2880d05920c4a188c80d06221e8c16683139016051430f87e48623001c63b87e4800f0854003430f82821dea14fc29f14850c360c2852700a2315c50f86c5018e036c18680fb0fe2361c30943058c4a1b344778deb0ab203bc1ee4185830a1bfa16ac2c315e10a661728cec80f7089413e861a80ef01ec71980770025091e6e582470cc5059e35e86411a76059c62242978842341200dc01b00260cf41d642958a96316a01fc03f0c590a4e2ea87ee830b061437741cb98ae0a1c6234185830a050438c8c7703950a4619b8a1b088a03542dd8def0255072e0a2818502821c4a0c2c70f03960a442ec86eb0522368436a85fb083e16a436681850396175420286f50e0a1be470b87c30dc50a460e586f50fde1b740a28ca90dd5098e162873083971c240e5826284db102c2154263828a1baa11ec6230cc60d420e5c40706460c842d3841d07c617ec0c141a18d9a36820cbc2d319a904f6014813c830b0c8419185ea82eb135400a4155881a17220a9c21311a5054614c81cb089104a61dd83b7163503f60e0809481d306ec10840cd8552318a064c2e5052d02fe58d83b7163d02de24c85990971002e00580b68147002c0cb405d80160172050c00b025101ce005832880cf002c07e4043801603a2014c00b017d008e00580728037002c03340198016010a00ac00b0045004e00d800b80260c0c0aa800b0e0e00a40c28293028e0b840d0400b81460334009801502ea002c0a880190b7e0b6c16e86e101421b6c1428dd2814703340098175002a05441d180a3047a166c370828502a62d0c5e1811f019108f60a88175002a0e8c225818b088612ea0a9c01502ea054420b826d047a0a42051c175002a05441d180cd0316112c221815514be0952009c1750016006400986e902a60b5404b80a31c7a098c2668b710e0d004e0ba80130dd106de27d81b6819b00540ba80cc84cf0edc5ea415d874200b40ae401582ea005436c415382ea054c0a88d530025056e0ad863282eb05d40a286fc82eb1bf40ba81850dd1091e3648623083e091c09a4251984e256a0bac17502821bf2120c30f064d05d60ba83110dd20b7c36b82c304821b94386830b0cc6188c3648deb048f3664477424182ea0c44374824105861b5c38182df05020c1421e866284830c4c37e417582ea054c120831505ba1ba410e82950cc61bf41238e090e1909060ba831f0b56055463083ed07ea263412083170232047c137894f18721b9413389e70dfa094421542418dc205d42d58c61131a0c7c0aa82411266046408f826f129e30e4372826713ce27ac128c44b08aa16642ba42418592048c36b817502a225bc12089e313d60c642dd86e900ea1c3420f850b1bad05d618f81750dd2085c12882190dbe1b5c1a786da82eb05541818175062e0e9408c870304de0a0437241758dd2055437082790dca23340ba8146863f16ac225844302a21b64228831f0dd2114c18987030516110463085010976275a220c6d908a20c7c374845306261c0c145844b0886115410f84410976129c17d811d17362c74372857504ce2ff2229c6d908a20c7c2d58765028e087c17f8c60863f16ac18c831e88a30c5416e822088831c0c37486d90b56112c22181510442087c25d82dd0c92318414a82ff05f6198c36b86e5087b3794386441782a200ca1fec4130b9102e60b7811a816f02e405b801b01fa37fa1f5c22d1b810576063815c87ab0fc41f78cb718f632220d6c0df03590f4e0778550878b048c64943a585b60e9211bc409046d0ef616a8dec87630bd4343406f85b601ba1c2c471070902ae15580aa875313644ca42e9800225b20fbc2e903ed03a617d80e88567039c71f422b856608aa15cc46f113102ae15c80aa845f08bc28f43a78b5638aa1d2c15502a236d2122c279044a091219fc40501be0a1c0d6431f86221704630431782aa05446ab431383b605d2128c1230b56094214bc5e9016a188c331830b052e365a183cad31b75059e290816685f336fc21542a7880a06b2149c151054e0a4a157c2e51b290a96623866a830b05d438382af02820614149c4071b2a0a9414942af8e0e05d40a882a7854e14842e58258854f101c6b542a585b21cd20d0c8cd0dc9059e06a8e4a802b112c2218151002a14720a4c6631b9504ee298813a802b387400a85991722047413a819d0dc9005670e84b71722) (q (ReplayFast.packedGroup 6 0x16ac0ab87c70512203c02f813f10061df44098df5148a3682006c2170f6e0c6400640438cd62042006c81101961e440b9800d042a1e9403a8813032e010c3ec813f0efa14dc4384043808606120cbc8130f4a1f1c0ac8b8309ea08346458b8680870bdc1698227008609520c2c791101e090c25387c705a629fc1778a15049d032e18c879101961f1c10a87a500ea37ca065c79100ea0b4c0658a7f04b2065c2a083190309065e03a82d30196094c11182590a4229fc3ec8173042a1e9440885a7059e0c6409f877d05d6101c31085b90d76072432d40cb82e60354065819705a60c640eb87fa832f0b4c10a807502e6065c1278791001a0bdc0f681c30ff606d46ec81f90b7606120dac11f051d065e15a85ab0b5e27746ec8254830b203c01d84a7181e12445ff4173842a1e9426684cf09a6204416b83190b8d055e1278a7e80eb085403a8c171b66055c3d284cf09a6204416b83fc82af01d43e38215182e05cc6d98319180e2bb411f8c2a80eb0c1c40882150f4a0614000815709a601d416788710d761b0c3648645039e06d40cb87d91a46204a183c2d3030a0c642e387fa830b061409f877c830b204c266821508f60bdc1838811030a08340558e090a790c1e40984cd0f221fec0fc880f094e0c1a10bc217028a1eda106c43b041913ce2c883e0895b322c25644cf803a23ec3fd4441883e197a0e2c80f0fce071414087d8838b23842a1400f801e071400940cb819620421e9c6cd0da6246c32086bd0c56149427e4251880e09421a0c35f00720d02191c59110810c866bb82398c3a0f6a0dcc5ab1c8637a4067413585e6107c0b386cd0c4a23bc09a8559088106460dc823903222c741dc8bee84732e641dc8b0083732a245ab418187a60f3a099c40d0baa10aa06dc5ad0b5e005206bc16505b2314c28f8a7e81371f9c3ec82790f8d022620382c50b4e38dc6768da30266198c33285230a56133c323814d0c8234ec06b80db0472196c044809b0c0e0c8c0dc8321016613cc0c044f18a5e04d2028c2e5080e0b0c71b805109e1151e19b899d0b760eaa2a2cd910daa17ec46e45438f8e1f9c143880e8a371edc178c81305e21df2201c58b0b1e2ef2134c4031b29091e1738246837f06fc13445079bb6146c22244ef99821f3a200ce230eed019e16c8067049e089c53f8d790a0d09a613488168763089c16d84ef0a92371a00dc40100350bbe16983b085630b94177422d824a08b20dec09d03790a462088290812b0ac404a43a585b20e92186c661061914f635d88708a6f236435d440f96fe1aea177c2f305de21e2200c12708010ebe20883ae82f705ec5df4401881e10041b7801a8a670a146214531850633ca14fc29f13fd014633186650c82188c2d38137029a0142282c825105a239441544fd80a237aa235c46b0615093e1138d7901c6019e093806683db093c0f644ad986213f2209c3e718e9010e690804284cf099c5f2416b895e12d400a400f82d6003c15141eb83d60f320e0c1c11abd0dee028813486cb134c1bd41fb89a60b3c28240e18c52188c325866303f50266335813080a30144070812e800b0b347248099025e009c00242fd821a12b20fcc41306c906060c081f884d3157c3ee423b891615f20dfc55b0ac21f6a0dec1bd1abd048e13f826880470b6409182fd044e09cc5af81bf004505ee568823b047e2d2c0bd8bdc8037103c00d41a5857e169c1858665034a198c31182a5083a04d409b852f8162014409842ab9c360c2a137c2ab056209ba280c4110a0102a615080a8835b10140d643b1844e38ec25d849907610c1e27a83068a272ef45188b42867b0a0c289401989fe006206cc53d0679001606c80048a5330dc09a4527883a04d228fc923037a038a288c4a7071a14420fbc4f703ee31e2134c2e71c6107c60f88268817302e425f4325864a198a28ac2c30621091606f82448a27129c2c940e381c6039c00942458a520912284c4071b29053e14082d4829b05340a7865a84a3149c16582508a0f05bc009450589ee0dea0fbc6d10c961b3c32981f684cb10241d741e784ca25da0d3c2d1034d04b60f3812d07490ca62ae83288a030b742e48de91b5d137616e84dd08e21722116c1bb05f608b227fc36b09360d8a070c0c701c11106077829684cb18ac36985d282a3074c15140678382110201ac22705fa048c1d381bd05b206fc2a08b5f006a008c0338d4e82930b9c0a482c5020609940a8887089f713d42a843658bae0d92186cc570d76188c6f5830d1395110617d8cd485ab0bac16a424d849a1102224c2d90891065e17a819688d70b9423541538376054a0d7c597035d13c61728aea85c70b8c17387ba89df0b6c2a485c289d71eec05a878089cb126c1e544c5898a1eea26fc0b50f7113465b980a2899300e41a144c58bd21e02212cbb307c507ae21283d08173130425d4095812a02e40f54447888e12ea237c46f1bed13061a4849907a112f61b4836308e6331225bc3950fad12ce21f84c0895b15c413a4425872a15d21f5c56f002908be1ca822e874b05941d2411182220faa117c56f045d04f601c8e4680f71fa43e787e300f61efa083c425020e04f201ec4110079124e1f3896689231264702448b894212641b4447789f21eea235c2e705c2209a231c49b07a111860b28d8c88971f2c225445788ae) (ReplayFast.packedGroup 6 0x984233412d868a01a41968367025a15fc2cb8b4f02a70e743518d1e825b0d14034832d06ce126409684b50a3904b61a28069065a0d9c5458b4f073a347c3398c9702530f842c78b42817f02fc1dc8128825720bc41a81b710c1003617d800c803708bc0ba4019866e16ac2a3801b07560db403c801881b30014211877701b21fac3f68da10d9a04b43f183e507de054a06cc12b000a04b43f187e108420c3c3f684230eee175427a81e701b21f3a095c00508420c3c3f4818307e21f840958cb7008504ae04b800508420c3c3f4812b03070f5c3f1412b8fd2001421187770fda0bcc210830f1b161b3432087e107de010c64480d501d61efc164812a825b001421187770fda068400284230eee060c22a87ed025a03bc210830f09ea079c3e786411bea24c43df4183800a1fb421187770c561b4c6d0412d800a108c0964125824e0494051417b85b207a20b7c2d902dd04161738544814f1044082405380a607b2050c0a7014105ce239834082cb029c721415f83b600120acc23502f5054e20381a68293101c0a4409585420252039c0db00e505361dc83b7162d04e624c8138828f2c3c1dd8bd28287104c5b58383079e0db41f5413f87820f1c3eb412d8fda13ec3bb412389ea11da089c4df0efd041e27c8184820b14e44cc40df839202ba059c1a90cea09d2057c36b0085029e2068004814b00d40c1409b837e0c3a043c369008701ac02187de80d70514002403585ca142433186650c4600d2033c30b0cc6169c0a6840703961994320862302e630ea021cc770fed00ee6248088806b107417284f1132100a620f82f30c461b246f585cf12b603bc2ac8297061d003653c806680170f9c51d400788420be2002c6fb0016203c014877d000a1f640068235000e101c1688813007601aa003c00d000a001c014800b1022029c401877d0fb20bac40788130076107c2e786cd0d9e1b4c32085f50c5637ac01a82cd0f4a1fbc3fd403581de1014021400d800a1f6401a80290efa002c40787c705920034409803b0a360bdc10a8e06801b1f1c16487a50f8e1f643be880f102600ec1a7851b001a0bdc7034005810e0ed401a800700521df4005880f0df6204c00287c7061a204416b8a8708620032002c007010e204c01a82f504ba0ed4014877d0df60e3c1138315060a00344088641021a00f41d885ab07ba200c2ac856f0ae21014477891b002a1b4c059862b1bd600143d284d702be0fb46414087806a001c014877d0016203c187881301361f1c128881105ae1df440980870ab62a1c178800c8137203c4098087062a204405383d71005021e66087d8800f001c01ac029028d001e0058029000e1f6401a87b7001a026c3be880f0f8e204c2d98791094e0a242ee8b7f0c3237d44018087037614040a187fa810f1e4404387c6813700d43db80070fb200a43be83131025021e0ac87a4806b00a43be84311025001e014877d0016203c12e8007010e204416b88130076107c66081f7125213dc48d830f0f221b3436785510c82194c04d87c7007a200c2028035059a1e940e7812c806b101407789290d9a19040fb8791025e035401a409b85d60b24112827d03e21102043c00b0b621772035c3d31841001e014877d001617743db82f7001a097440788130076330469988ef061e1f1c36686cf0da600f400386410bea18ac40187a51bd6101416680ef008704bc06a833d0f2200d670887f28053010c0148034808700d409f87e70586002c0e282730ab209544094035827e1f9c161800b051d00a6082881308361f1c09f87e70586002c0e2880f01be34b41068dc48017010c09f800b0fb202bc02187e70586204c014809b188500a63f382c3102601ac3c882d9006a1edc014881102ca363404381e280d71f9c13f8c4280530bfc2d5854114f229a40838029061e01ac091879080d706ec1098206806b1f9c409841b0a29008e1618c8d10e21484266831d122e035461684488017044c3f380430046204c17380af006a1f1c16181f903de029436a85fb08661e440a9806b001507e6409841b06221eda0f7c2130a661e42011c8110226204c05780430fce0b9c01187c70cd20292089c13f008502be3d28043027e204c65487e680871fec3be86fb1026051c02187b7015e2044217829e8087051c409877d03de0bdc006804303f2001c40887a505a219ac18a86bb02261f62021c14703de0034409877d00863864408821703fa134c3d24043828e204c3ec87c7059207bc00682f70efa010c1de831b0f4a0b5c27a8811080e0d92021c7c7059207bc00682f70bae044c40886bb03fa010c3d240af880e07ec057429f869e1e92032c06515550a3e0e287e7102600ec12ac41b1b8901de03b8120848710fc234422395062d220acc1590a2508665eb850d17c5085e2078870841b0c3c2ac8e1283db123c6b4416f8a6a05bc4a141cf843207dc3c840df8fce200c0e780df0f8d075e1cf8320839f071440982a7100505d626d8174815f13dc6de8551186a02bc36641c9897613fc25f41c3838630042878bf88387142c2868bf6836b20744198431108d04a60948bf2832f103426e418589ea21ea02fc05f061505ce20c837a81972f842878bda80eb3494335405f844e198c14f8664801b085c3db800d019601d43c8805f0fb209ec14187c7101e07e43fd405f85ae)))) (q (q (ReplayFast.packedGroup 6 0x120c2ccf9000905b6132800482d309b4002400b801600120b3c293000904ce099800482ab0554002414d846e00120a4cd0d0009051e6728004828b321400241418842001209dc409000904d621180048207175400240d788560012059c4290009024e21380048113102c002406f89de1fb2032cc990951014e0308aaa809306440cd818d160900d625f80b3097100ce0128033031a066451f401d812602346424017872e0a72003c007006a001c6fc85dc800f00140a28005084209b4003821d09d200745f04007821a00140e4808906a6001c2b884210856019411b826d0242012425d821f0572005c23740498086043400281c901120d4c11b8007035e0d6406181410182108421580650ae215bc1f4818b02d6260403781a30246014c5548c1d185e0124321406f818601bc06b844b024630ba037c1e100dd02262d080c3000a05040918c250182302c55485910225006e683801a80bf2fbc0b98be6807712fc0598c6e806b05146fc85de805300a403587e08053054c3bc8801083e0b0c01487c1006a1ffc0af87fd06521f4c18983110f6100d60a987790de200ec01a8262807700a43e081530ef2200401d87d302921e7c1618103080e09fc46c878b0c32008a01dc8010586054c3bc82e50052017c3e0402980d61f8401d80290ff20cfc4004029800a00ec0a9877900d61f8422986630052200201dc06b1002054c01d87ff0fc21ff400285d50ef202240d6813b0ff21564705408982a61de420f87e1057e0c443d8828504f21e2c3e98e25048e1e7a01dc80100d61f840a9877900760abc3cf403b8fc2054c3bc82f30596071c01d8b3680e30b94294406f8a3a02cc0d540518586014403782ab0f9901be161800502821e0403787ab05b227fc038406f800a0504157878080a30b1400283091b460144332852d0f9a27fc0a082d90f020abc3d54051800a202416283090cca059c187806f038e05043c0841901120142037c2a50f5501b6002814100ce1f7419386650c820b04327828105c2200403787cd007a20242028e4501aa33b404b8b730f02198c31184c5083a010c03680bb01de02b40e0845080df0a0412282251012141c021405d8706104c1c0865106da017414e40678f4e01ac3ce82c300ce1e843d581530ee6107c194833f0f361e6403783110f2d01be0a983130ee5019e3d38067061e01ac3ce87ab00de00f43cc83251c2d01be033830f000a1ea40a08773026a1eaa033c06700d61e72033c7a700de1ea46ea81530ee60b941eb806680df051c3cc87a7029a1e6c03783d70f41054e0a08004829b1e9c3d582411b51051e3d38d2d0f5504b60a681468253102c6b94053945a014c52440ed839a1e7a029ca5914c2298c52d8a3d00a600c40d840b3896a010a038c665167501b61618a9d08d501962b6844c80ab2c641dc8bd4809f11e427183af0991013602683bb076e29ea026caa1077229f2025c24d01d900ae31f868a804b010c00fc04d003e0a340158a35009e012c0128b490932007c2bf802b146a0d645a28643169e11c43a98e05079202ca025c18b005628d402780251692007c032802b146a0d645a2804b169e347c1ce8238809700945458b48804b04b400fc02b146a2d0c0368b49033e0154579804b003e01c42fe85030af22cca00fc02b146a2d0c0368b49003e00945338b45025213cc1cd89a10a1e2d2a094c19f0f661a2a067c61707bd01b65a1802b146a0154579806d16a22bf41ef86830a0605b4599406d968600ac51a826b005628d4027805515e6033c21c802b146a012c03640cf805606a2036c359168a00940a98071169e180464b81ca809b00ac0268a3480ab01545a280cf005628d4012806d009b013459940cf80aa2d143008c97030a0f8202ac043005628d402a8b4906b2013e0278b4680ab00ac51a81e500aa1a840d0816880ab04a40db802b0086015419b84a505d225ac254845d08b62d3c5a58369027e0dcc1bb80cf056e088a0dbc489166506860158a35004206fa0b4c603166600ac0b48a34825300ac51a8b4502520684012845f086d0686015824a82531294015804306ce12141ab8b5080ab00ac25281291666113c02a845b04462d2c6b18b52825300ac51a8b4f08ba2d0c0cf8b3300ab00ac51a8489038a12a2015c04300560d6c5a3835f1692121c02a8b430b220f7c3418cc3039d00ae021802b02520d740d04129968e06dc5a38b4500aa04745798a8d0cfa325c09441cf80aa0d1c02d8b32830b0e7c0df412982520e7c1ed402b968a01540158a67030a2d1c0e7878d151a2bcc1c58d431501073e5a28185036e2d1a0c2c04306ba2d2408f8ab506462d0a015cb4500aa00ac0c2839f025106160c283d883670f840c2c61d066101962bf818480ab0ed402a8043150a2d1c1ae8065044506160c281a1825a2d220c2c043030a0d745428b46830b0a340c283b51686163c3a98b4e830b2d240968b49146a2d0c0d9819f0f2504b62c88b428253047c55a404f8086013c5998193168501a6243858b0341013e0278af316861afc599404f8232013c55a802100e2180464b8069169e0e840944069830a01a4245812d168a0d1404384730b2e147425d41cb87be0ed43a941c980160a720e2c6a10c060e1c0dfc1191569069e2c881a6836f125459941a7890e06861ef8af7068d04b6096818596a2) (ReplayFast.packedGroup 6 0x67c1ca83e70346005c1e8811f00d6010c6fc80a90ae2028c00d81a1005629fc71485c90bbd00ae24089031b1202740a1402780b21ae200fc11d0076000c004800f034605cc5cd803b000600240078b99023a00ec00180090086068400d80170146003c0cf83e707a2068c08f8487076a2c045618059151a01a433e8b9f04b604f402e8d41011a09742bd82ba801f010c00f800f092a016c0a5811d0076000c004819f072a0f9c0d18173002e0f4408f806b076a028c1a3801b034219ec33e8c9707b600ac0138b1c80570ed424a805b068e19f464b83df02e601a4015813d0a1e300a015c57f067204a4046809d120600ac1c58a988057321c2a985bd14fe08842bd8a93071a2f02013c08502e62b5c06383a1063e2fec016813d00ba009c5ac401f801e125402d811d0076000c004819f07ce068c0b98017023e01ac1da804301460d1c00d867d0d02096c64b863f07be163c2c8801f04be1a346a0818d159e2b9455d813d03aa017200fc009033e0f9c0d18173165e04f402e809d04422c42007c043001e000c08e803b0012068c0b98017023e0ed4051801b003e2c9c59485910912065422d806507bd007e042814b033e0f9c0d18173076a015c12f801f15c2031c6a080cf0c26163c18f8c1f005a04f402e8b6f004f0274481401f8b2215e401583de801f047401d80030012068c196805f0036143c5f84009807201841ad80828007010c004803b023a047c1da835d00fa006c001800f003e2b642878ad6801f000c004801b06ba2fa42878bea8007002400d812500fa0d741a4803b023a047c1da8003001e00c44f88b23018e2e8c0a5825f00ae350406786130afe163c2c48c151822304c05983bf007e0c7c013802d14e22d9404884d116f900fe08f8085014604447024031876a16441ef86830a06143c59285791749003e56e850f15bd000e004801b00fa0d7408f81ad007604741da801f000616441ef867f0d4207cc2878ac880070ed408e803b06ba01f400d801f024a018408f815300d624dc5718465001e2b940018abb122a00c43398677192e17c41ef857f0b122b3c5748ae70166145c1df8c95007e13b42a984b30442087c635822d05f6011c108403f846a2dcc0b180a3039a02445324003823e0ed408e803b06ba01f400d801f15c6003c5728ab1024a11fc5be800309a1003e197858f001d000e5718465126e0d241da8ac704be015c00183df0afe163c2c48ae915ca2b9c0598c87077e0dc405040038d0a1a0c640861100060cca00fc39f03ae00bc1ed86851902183419a845908da1194596801f16f10026021800906c1007e6ad823502f1002608e804300fa067c1fb83e707a200ec08f806b0282006c06b837d0b32002c05c8a8b1bfa177c0cb82210012007c3e0823302b203b4535403b8102010a010c19d0f0d003e30e83de801703146ee80c5011e2dcc00e801b0282002c24c84831c0a00ec69481eb02ca038a005c153018a023c5b9801d003605041e883cb1a9a03bc08e810b072a003c08281510016177c0b285bd07f60084180821f018603041d38981012a05ac01f8493005100860a88213097e12f406f8021055207fc129816f07c63622010c165074e08441248cb51285003e00d81410796002c2ef81650b7a0e541fd83f907ce0f44085811d1a9a054c062808f16e6007407380eb0316003c02184af02d602ac26580210351041603380710eea1e043bf877705020412010c23504920af410281190716008208ccbbb149a2e3c31a8bd2804329dc54a8a9714520084273400f860206a412482bd001e05ac02140eb897e12f406f8903054600cc12982a9041206d43ca8ca90f05039e0b285bd0566011c1d2817b0026037c04e816081c70204085836302820f0c0d782591b12049c65340c5811e050408c83d1093207aa047cb73003a006c0a08043021a0bf4113819f03420f441f383f707f6031408f80e706c611cc0398343028602e42ef8aa302ca07440d4808f01863552062c2fd021a377470884ba803b00a400e8ddb008500760a683910276050408f811901d603946828043088a0cdc00c8385015d006e01481c500361114021401b828200a404480d7036e06c403581c10b56138426a84db018a0074033807101de02e4260816b1c22006c0f583950696049c071807b1952205c0338ca900d900760628029038213840db81b100d60074077806700e3107427d80710fd9031602181c10b5600a40958de3010e02bc0d5817506960cec062813e825700a40e084db09c216ac0e28141036e06c4035811f023a01f4040822102ee04ac0ba8395046206fa095c34907a2156413b83a30256082c056891b038e2182095c12b038f100c10c41c1805201ac0a0808901ae06c42ef41bf824e06c40a0810100260f341a581c1037e366c05741278112049c62e41c5828200a404480d7036201ac69741b782a606dc3c041c18282306434441bf828200d401d84e4836f01ac0a98c770eed06c60a0813302a601ac26681b705a221c435d86c70d9217ec0d887771b421fb20dbc81918ee1faa0d8cda716761e020d6c391033106ae04380af0b5605040d5833b069605d406284b6835713046f1401d806a00ec2314005803a001200bc0170009017602e8004825304a40024197832e00120d1ca47000906860e48004833f0a74002419996d2)) (q (ReplayFast.packedGroup 6 0x240c5b180170002312c00f82010945005e035818b043e007a005c043001e12040c5890300222d8c022800106be002c0068024801700240358043001e12040c58903002600e45b184ab0016126424b803f01362fcc1c48c0880270044021800f0316240c022848102a601ac4bf8017003e004c180802581860094245827501fe04241f140138086062c007848112fe005c00f8b63008a030c0098025044e122c1384013802e062c0218009001e12044bf801f010e240c00881bd16c608d419b80450112054c00980c302020094187848b0956019429883d70fa9005e007818b090225fc0048017003e021a00bc00f0002062c5b18903001a00440de8235008a1204044804300120d7c009810104160c3c25e8ab70afe04640178467178a064c5ca401380260c3c11d812c802700d409c83d08023010c19b800f0316240c5b180450902054c0048011018206ec0098087004e00c405e8c59006605fc01d8205004a122c26080168077048408b804a806706ec044838302f60ffc0ff824d1c01009e02181530182003c0c5890300260024043866f0886006c2708497091612ac1878c711882099a009c0890086054c007818b00f2374464a83830cde007a007c00f0026007a002c0051879004e00780130012062c01d8027093200cc1af80428067054c0358221043e000c187811f0066077c0ee814506de30f408e80cd04ea02fc12980468067054c0358221043e047c24983811ba20274021811d019a034c051402782a601ac1108033043e00542218473032e05241c08dd10086009c21e8c40807701ac11084c300670db41d484d900c60612017ca4d076e294a007c15b0012010c07d8013031600bc25e8033004211cc0c58139011201ac10f82210bbe16ac62d805f00d2002c0068375061e00ec0b88093045601041878049001e0ee40c78a5c80930eec187404180d60c3c0c5821f0bbe08840dd8041009a07fc1d38961076e2552020c09b07162caa01dc06b031608842ef8c5b00d20274270808902a6316401382ad012606e2017c0130012008423980430956036c21e818b02720cec07d815300d600cc3a0821f04420ea401c82010e46344402b80d1084a0e62009c009010e000c1878013023a06440cd819503122ce2009c08700060c3c02c808700060c3c08e8013009206341dc8ba880272dbc1dc8afa801300bc0c580410012010c009803b146501060c58043002600ec017814507020fc41b78041094202bc0b483a30632013c08f84e103ba35242ef859f1c6a094c11480a28083010c009818b00760102027c319044101060578003053500ee24d8359028a0e041b6843d01f1004e01d802f002601ac0c58221074500ee0358013005e062c11083530065004e02180890076004c24d8443186210f400a8197030e0522009c03b013a027c01780430316013c030801300d6047c001815300a601041d1802703be0aa424981f4809f02bc01dc18b001200bc0218359146500e60448015088603c2017c18b008600e40174037811200da01cc08909360d6423a8015006f0db4618807f028900be021818b007201841ad803700061abc21d8177005a00ba01cc06b0002010c044818b015e0ce419d8b6312061464527897f04060b640e984131ae62dac20b8015093e0d241a6830f194e043c08d82df043e0f146268e2d01de00e4099803b00de1dda01dc2c30616198c33286230d9225cc4748504807300fc0e1402d83b23902012c015075205da010c3630085007e02180810042002401c801f005a00940928042805b04ec0598ca50195009600f811d00060c3c096811f00aa024c012850f0a1a00b41dc8b151626127423c84c7002a01cc01d8373099100b608f8bcf17a211e4263849d16ba01cc1fb8373009d008600f8043005e007c001811d062e09d40104025979a0ee4588401f810600941da8355023a04b400f80b700a9009608e835f00fa02041da8355025a00942588242804b02140968499027212ec2bf8029073e02240a4816907e20dfc03f8025005a06ca042cbc907722c32041c003061d01f6021835d023e000c187811d043500be057811f005e2b2c5678195158100be057811f000600bc042807c805f02bc0018083179600bc1cf81b3010b0c5c5ec4083864606545c6407d97722ef44208aca80d301ac2ef8d2f0b7a24b2032c0c30226041c5158a9b154e18d4548405f832e111c62d405b88fa051c5be866f12fe0e0c53a4059823a064202bc09306f1011e1d687cf0f1209ec3df403f807e0a2c13f87da807f1fa414187ce80770e4c28b816c806b050406b402b8112127c2564027844203a410f401f8876022c01a4017825a0c3a007cb0907722eb2001c03b0006047400481a30056005c051801b0062009c00f800f02e6047c1da8ba9158a2ce42c88655193e0f7a018c9031b120274094402b804e007c0078003023a00ec00481a302e600e408f8d7f0c5a2ce45d58b0317522b140cd815c804f010c1da811f023a000c01d8009034605cc007801f006200ac0cf8395002e0f4403580a300360684042803f160a009c2168435091a2ebc352857b0afe2ec41ef823f074205f2013c0c700b2009c546867b0cfa325c1ef83db05020a0c38f80dd063d00fe2c8848707be1a0c661834700b2143c5834031955a2b1c02c81a68057047401d80030012) (q (ReplayFast.packedGroup 5 0x57c14a88170f5601c407789310fba053c01e830e8007002c0a9880900120004181800f00061eac1348819002e205c6e5806d0cca001c08686411bea0012001c78100020c0c00788090012101400e85ab02ce316c27082dd102e000c06487bb047a149c0778011012e0a64140828702421f7412787cc803b1e04000801b90321c2c05240098012002e63b800080130034000830302a6003c1878781101203243dd823d12ee149c3ee80ef1262115c1eb8133102d001649887cc8003054c0358005061e00243f481830016002403580430026177c19b80fb014e020400087888017006c0358005061e1fb402180090fd21ddc69f80ad12b6002c17d800f0da618ac4b980ef07ae1f8c19b802b04de0842009c00d02d10026006816902a601ac08187eb0fda1ddc27a8005061e01ac3f686e70aa230d46dd80f50d9a1af40588098800b006c03587ed09ea00141d9806b0012177c00d806b02a61ddc3f6804308621ebc27a801d00021e24712879d06261efc1638da10d9a19046fa80130fc5001607781150009007600683950ade060200dc06b0fda003403587cf05da1b9c20d84f5003604cc0a987eb0eee174427d8c350d9a03cc05880750261006e0a9806b08361f3c17684f50ba21b4c31586cd0c821ddc20084551bd60c3c07780090bbe00743f1807b080a0b6c00d8155002214ec04b80011c921e24230879c803f014440c4017801a04ca003c01f1baa054c003830f05c60c2c33186230d92005a00fc00d0266019c160830302a6003c18586630c4631dc2624017898a048c6e6401385220022008c08900b9003e00782f305ca1fb2007c77705ce1e02006c06b001a04d43c08c7701b100360088135001a0ac420a84eb026e036409180e10f75003600682e501b1003606c8029002600441618141061e0fcc00b801f102e053c3ee800d0f9a114c3328641001d007e0a0830f07ca0fbc29f862710321f34028832b0fb9005e0a08011061e0fd41f98809080a005c62687dd07ae25dc16a827f102e18943ca815f0c821af40118818802f202422b83d702ce205a009c0110586050418783f307e20f943d580711b960abc61d80ef01ee19940148819015a1f74320804307aa20242028c051bea04bc04b87cd01aa03f41bf82db02ae01dc4814011841e198c1a880d8801f0f54021400b816a1eba004c14102d100162a88776800300240c5800f0086054c0008361004200dc23a88f3087a001400b802d198a082a000c043001e0004004818b090201145b1890305b200440de80130072002c0438003023e01e4092811b166a005c00f800d093a15dc12b820b00b60fc40b4401f8316) (ReplayFast.packedGroup 2 0xa40a9800b00020c0c00287cd0f0210740078007002e205c14380bb0026000440b84530cce17dc00180090086003404483370926006407281988013000c26684db09aa14443ca804301020cdc27f80a70029001e40c81a504f2007c3ee40058f02000400d80010f020c0c00180c90f76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21089 : (runProg 6 (evenMask 217) (s21089,get4 s21089 0) p21089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h44 h56 h64 h72 h76 h80 h83 h92 h103 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u56 (R u40 (R u39 Z2033 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2036 39) 40) 56)
  have u48 := (R u56 (R u40 (R u39 Z2038 39) 40) 56)
  have u8 := (R u56 (R u40 (R u39 Z2040 39) 40) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s21089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4875 u8 8) u38 38) u72 72) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1183,Z6584,Z1183,Z1183⟩,⟨(R u109 Z2328 109),(R Z7723 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3355⟩,⟨⟨(R u76 Z187 76),Z5592,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1420,(R Z7083 u24 24),Z1420,Z1420⟩,(R u113 Z2558 113),Z3651⟩,⟨⟨(R u76 Z542 76),(R Z6052 u83 83),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1604 u127 127),(R (R Z7321 u83 83) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2836 u103 103) u120 120),(R (R (R Z4032 u8 8) u48 48) u72 72)⟩,⟨⟨Z955,Z6386,Z955,Z955⟩,⟨(R Z1973 u104 104),Z7559,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3054,(R (R (R Z4783 u8 8) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5202,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6696,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u109 Z2409 109),Z7789,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3458⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5670 u36 36),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1485 93),Z7143,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2615 113),Z3799⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z6148,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7352 u64 64) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2946,(R Z4274 u36 36)⟩,⟨⟨Z1027,(R Z6434 u83 83),Z1027,Z1027⟩,⟨(R u44 Z2152 44),(R (R (R Z7587 u64 64) u83 83) u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R (R Z3103 u92 92) u108 108),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5357,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1327,(R (R Z6807 u83 83) u92 92),Z1327,Z1327⟩,(R u113 Z2509 113),Z3517⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5773 u36 36) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1502 29),(R (R Z7215 u24 24) u83 83),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2680 u120 120),Z3876⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z6232 u64 64),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1762,(R (R Z7500 u64 64) u83 83),Z1762,Z1762⟩,Z2985,Z4490⟩,⟨⟨(R u93 Z1082 93),(R Z6480 u24 24),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2230,(R (R Z7639 u24 24) u92 92),Z2230,Z2230⟩,Z3205,(R (R (R Z4829 u8 8) u38 38) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5416 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1369,(R Z6880 u64 64),Z1369,Z1369⟩,(R u49 Z2526 49),Z3613⟩,⟨⟨(R Z483 u12 12),(R Z5982 u24 24),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1554 29),Z7259,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2780,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z907,Z6286,Z907,Z907⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7521 u64 64) u92 92),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3018,(R (R Z4587 u36 36) u127 127)⟩,⟨⟨Z1140,(R Z6520 u92 92),Z1140,Z1140⟩,⟨(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u48 48),(R (R Z7681 u24 24) u64 64),(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u48 48),(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u48 48)⟩,(R (R Z3314 u120 120) u127 127),(R (R (R Z4850 u8 8) u38 38) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4888 u8 8) u72 72) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1196 u83 83),(R Z6600 u64 64),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u109 Z2356 109),(R Z7728 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3373⟩,⟨⟨(R u1 Z200 1),(R Z5598 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1428,Z7089,Z1428,Z1428⟩,(R u49 Z2579 49),Z3730⟩,⟨⟨(R u76 Z546 76),Z6068,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7330 u83 83),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u56 Z2841 56),(R (R Z4043 u8 8) u72 72)⟩,⟨⟨Z962,(R (R Z6402 u24 24) u83 83),Z962,Z962⟩,⟨(R u40 (R u39 Z1983 39) 40),(R Z7565 u64 64),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,(R u44 Z3062 44),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5276 u36 36) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),(R Z6736 u24 24),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u80 Z2477 80),Z7846,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3464⟩,⟨⟨(R Z298 u78 78),Z5705,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1489 93),(R Z7169 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2652 u36 36),Z3843⟩,⟨⟨(R u14 Z689 14),Z6178,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7365,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2962,Z4292⟩,⟨⟨(R (R Z1036 u83 83) u92 92),(R (R Z6448 u64 64) u83 83),(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,⟨Z2182,(R Z7599 u83 83),Z2182,Z2182⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5373 u36 36) u38 38),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1342,(R (R Z6817 u64 64) u83 83),Z1342,Z1342⟩,(R u113 Z2513 113),Z3538⟩,⟨⟨(R u65 Z434 65),(R (R Z5787 u36 36) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z7222 u83 83),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2719 113),Z3880⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6244 u83 83),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,(R Z7506 u24 24),Z1799,Z1799⟩,Z2990,(R Z4512 u127 127)⟩,⟨⟨Z1101,(R Z6488 u24 24),Z1101,Z1101⟩,⟨Z2235,(R Z7643 u24 24),Z2235,Z2235⟩,Z3209,(R (R Z4835 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5454 u36 36),Z141,Z141⟩,⟨Z1382,Z6950,Z1382,Z1382⟩,(R u49 Z2530 49),Z3619⟩,⟨⟨(R u76 Z500 76),Z5990,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1564 29),(R Z7282 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2784 u120 120),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z922,(R Z6352 u83 83),Z922,Z922⟩,⟨(R (R Z1869 u104 104) u108 108),Z7528,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3033,Z4650⟩,⟨⟨Z1145,(R Z6528 u92 92),Z1145,Z1145⟩,⟨(R u109 Z2315 109),(R Z7691 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320,(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4896 u8 8) u48 48) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1200 u83 83),Z6664,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u109 Z2361 109),Z7756,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3422⟩,⟨⟨(R u65 Z227 65),(R Z5614 u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1437 u12 12),(R Z7103 u83 83),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u49 Z2589 49),Z3756⟩,⟨⟨Z554,Z6092,Z554,Z554⟩,⟨(R u80 Z1640 80),(R Z7337 u24 24),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R (R Z4048 u8 8) u72 72) u127 127)⟩,⟨⟨Z993,(R Z6410 u83 83),Z993,Z993⟩,⟨(R u109 Z2110 109),(R (R Z7572 u24 24) u83 83),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u44 Z3072 44),(R (R (R Z4794 u8 8) u48 48) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5325,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1299 93),Z6770,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u49 Z2493 49),Z3493⟩,⟨⟨(R u39 Z315 39),(R (R Z5716 u36 36) u127 127),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1493 93),Z7182,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2668,Z3856⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z6186 u24 24),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7390,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2969,(R Z4336 u38 38)⟩,⟨⟨(R (R Z1040 u83 83) u92 92),(R Z6456 u24 24),(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨(R Z2186 u108 108),(R Z7620 u83 83),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3158,(R (R (R Z4817 u8 8) u38 38) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5379 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1353,(R Z6826 u24 24),Z1353,Z1353⟩,(R u113 Z2517 113),Z3566⟩,⟨⟨(R u65 Z452 65),Z5960,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z7233 u24 24),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,Z2743,Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6252 u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1813 u103 103),(R Z7510 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2995,(R (R Z4556 u36 36) u38 38)⟩,⟨⟨(R Z1119 u24 24),(R Z6496 u92 92),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2239 u108 108),(R Z7656 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3235 u64 64),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5474 u38 38),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1408 u83 83) u92 92),Z6995,(R (R Z1408 u83 83) u92 92),(R (R Z1408 u83 83) u92 92)⟩,(R u113 Z2550 113),Z3635⟩,⟨⟨Z525,Z6008,Z525,Z525⟩,⟨(R u29 Z1568 29),(R Z7307 u83 83),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u56 Z2792 56),(R (R (R Z4013 u8 8) u38 38) u72 72)⟩,⟨⟨Z927,(R Z6360 u92 92),Z927,Z927⟩,⟨(R u109 Z1917 109),Z7534,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3045,(R Z4730 u127 127)⟩,⟨⟨Z1160,Z6548,Z1160,Z1160⟩,⟨(R u109 Z2319 109),(R Z7700 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3328,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1238,Z6676,Z1238,Z1238⟩,⟨(R u45 Z2395 45),Z7761,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3451⟩,⟨⟨(R u14 Z255 14),(R Z5665 u36 36),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1474 29),(R Z7122 u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2603 113),Z3774⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z6124 u24 24),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u80 Z1652 80),(R (R Z7342 u24 24) u64 64),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u113 Z2927 113),(R Z4251 u127 127)⟩,⟨⟨Z1003,(R Z6426 u83 83),Z1003,Z1003⟩,⟨Z2133,(R (R Z7579 u83 83) u92 92),Z2133,Z2133⟩,Z3083,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5342 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1317,Z6800,Z1317,Z1317⟩,(R u49 Z2505 49),Z3500⟩,⟨⟨Z343,(R (R (R Z5760 u36 36) u38 38) u127 127),Z343,Z343⟩,⟨(R u93 Z1497 93),Z7206,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2675 u120 120),Z3868⟩,⟨⟨(R Z750 u13 13),Z6214,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1750,(R Z7492 u83 83),Z1750,Z1750⟩,Z2978,(R Z4430 u36 36)⟩,⟨⟨Z1065,(R Z6472 u24 24),Z1065,Z1065⟩,⟨(R u44 Z2198 44),(R (R Z7633 u24 24) u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3183,(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5384 u38 38),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1357 u92 92),(R (R Z6838 u64 64) u92 92),(R Z1357 u92 92),(R Z1357 u92 92)⟩,Z2522,Z3585⟩,⟨⟨(R u14 Z466 14),Z5974,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1531 93),(R Z7243 u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2770,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z894,Z6272,Z894,Z894⟩,⟨Z1847,(R Z7516 u92 92),Z1847,Z1847⟩,Z2999,(R Z4567 u36 36)⟩,⟨⟨Z1134,(R Z6512 u92 92),Z1134,Z1134⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z7676 u24 24),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,Z3306,(R (R (R Z4844 u8 8) u48 48) u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5541 u127 127),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1414,Z7054,Z1414,Z1414⟩,(R u113 Z2554 113),Z3642⟩,⟨⟨(R Z533 u12 12),Z6020,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1582 93),Z7311,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z4023 u8 8) u72 72)⟩,⟨⟨Z933,Z6368,Z933,Z933⟩,⟨Z1968,Z7552,Z1968,Z1968⟩,Z3049,(R (R (R Z4775 u8 8) u38 38) u72 72)⟩,⟨⟨(R Z1171 u24 24),Z6564,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2323 109),(R Z7719 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337,(R (R (R Z4869 u8 8) u38 38) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4884 u8 8) u48 48) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1184,Z6588,Z1184,Z1184⟩,⟨(R u45 Z2335 45),(R Z7724 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3357⟩,⟨⟨(R Z190 u72 72),Z5595,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1422,(R Z7084 u92 92),Z1422,Z1422⟩,Z2575,Z3725⟩,⟨⟨(R u76 Z543 76),(R Z6054 u24 24),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1606,(R Z7323 u83 83),Z1606,Z1606⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z957,Z6392,Z957,Z957⟩,⟨(R Z1974 u104 104),(R Z7560 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3056,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5207 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,Z6704,Z1254,Z1254⟩,⟨(R u109 Z2412 109),Z7835,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3460⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5671 u36 36) u127 127),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1486 93),Z7160,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2626 u83 83),Z3823⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6150,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7356,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2953,(R Z4278 u38 38)⟩,⟨⟨Z1028,(R Z6436 u83 83),Z1028,Z1028⟩,⟨Z2156,(R Z7591 u83 83),Z2156,Z2156⟩,(R (R Z3104 u92 92) u108 108),(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5362 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1329,(R Z6809 u83 83),Z1329,Z1329⟩,(R u113 Z2510 113),Z3527⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5776 u36 36),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7216 u83 83) u92 92),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2681,Z3877⟩,⟨⟨(R u80 Z813 80),Z6238,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1763,(R (R Z7501 u24 24) u92 92),Z1763,Z1763⟩,Z2987,Z4492⟩,⟨⟨(R u93 Z1083 93),(R Z6482 u24 24),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2231,(R (R Z7640 u24 24) u92 92),Z2231,Z2231⟩,Z3206,(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5417 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1370,(R Z6882 u64 64),Z1370,Z1370⟩,(R u49 Z2527 49),Z3614⟩,⟨⟨(R u76 Z488 76),(R Z5984 u24 24),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1555 29),Z7278,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2781 u120 120),(R (R Z3999 u8 8) u72 72)⟩,⟨⟨Z908,Z6288,Z908,Z908⟩,⟨(R (R Z1866 u104 104) u108 108),Z7522,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3023,(R (R Z4588 u36 36) u127 127)⟩,⟨⟨Z1142,(R Z6522 u92 92),Z1142,Z1142⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7682 u24 24),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3317,(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4889 u8 8) u48 48) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1197 u83 83),Z6654,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R u109 Z2357 109),(R (R Z7729 u64 64) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3375⟩,⟨⟨(R u1 Z206 1),(R (R Z5608 u36 36) u38 38),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1431,Z7091,Z1431,Z1431⟩,(R u49 Z2586 49),Z3732⟩,⟨⟨(R u76 Z547 76),Z6080,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7332 u24 24) u92 92),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u56 (R u40 Z2843 40) 56),(R (R (R Z4045 u8 8) u72 72) u127 127)⟩,⟨⟨Z989,(R (R Z6404 u24 24) u83 83),Z989,Z989⟩,⟨(R u40 (R u39 Z1984 39) 40),(R (R (R Z7567 u24 24) u83 83) u92 92),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,(R u44 Z3066 44),(R (R (R Z4790 u8 8) u38 38) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5301,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),Z6744,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7847 u64 64),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3465⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z5708 u36 36) u38 38),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1490 93),Z7174,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2662,Z3848⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z6180,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7368,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2964,Z4306⟩,⟨⟨(R (R Z1037 u83 83) u92 92),(R (R Z6450 u24 24) u92 92),(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨(R Z2183 u108 108),(R Z7602 u83 83),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u109 (R u93 Z3141 93) 109),(R (R (R Z4812 u8 8) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5375 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1343,(R (R Z6818 u24 24) u92 92),Z1343,Z1343⟩,(R u113 Z2514 113),Z3540⟩,⟨⟨(R u65 Z441 65),(R (R Z5788 u36 36) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1507 29),(R (R Z7227 u24 24) u92 92),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2731,Z3881⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6246 u24 24),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,(R Z7507 u24 24),Z1800,Z1800⟩,Z2991,(R Z4513 u36 36)⟩,⟨⟨Z1105,(R (R Z6490 u24 24) u64 64),Z1105,Z1105⟩,⟨(R Z2236 u108 108),(R Z7646 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3232 u64 64),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5467 u36 36),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1383,(R (R Z6971 u24 24) u92 92),Z1383,Z1383⟩,(R u49 Z2531 49),Z3620⟩,⟨⟨(R u76 Z501 76),Z5992,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1565 29),Z7285,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2785,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z923,(R Z6354 u24 24),Z923,Z923⟩,⟨(R (R Z1870 u104 104) u108 108),Z7529,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3034,Z4652⟩,⟨⟨Z1146,(R (R Z6530 u64 64) u92 92),Z1146,Z1146⟩,⟨(R u109 Z2316 109),(R Z7692 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3323,(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z4897 u8 8) u48 48) u72 72) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1228,Z6668,Z1228,Z1228⟩,⟨(R u109 Z2363 109),Z7757,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3424⟩,⟨⟨(R u65 Z233 65),(R Z5615 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1439 u12 12),(R (R Z7107 u24 24) u92 92),(R Z1439 u12 12),(R Z1439 u12 12)⟩,(R u49 Z2590 49),Z3763⟩,⟨⟨Z555,Z6114,Z555,Z555⟩,⟨(R u80 Z1642 80),(R Z7338 u24 24),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2893,Z4211⟩,⟨⟨Z997,(R Z6412 u83 83),Z997,Z997⟩,⟨(R u109 Z2115 109),(R (R Z7575 u24 24) u83 83),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3074 u64 64),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5329,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1304,(R Z6793 u83 83),Z1304,Z1304⟩,(R u49 Z2494 49),Z3495⟩,⟨⟨Z317,Z5740,Z317,Z317⟩,⟨(R u93 Z1494 93),(R Z7202 u83 83),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2669,Z3860⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z6190 u92 92),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7489 u24 24) u83 83),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2970,(R Z4350 u48 48)⟩,⟨⟨(R Z1041 u92 92),(R Z6458 u24 24),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z2188 u108 108),(R Z7625 u83 83),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3180 u64 64),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5380 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1354 u92 92),(R Z6827 u24 24),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2518 113),Z3575⟩,⟨⟨Z455,Z5962,Z455,Z455⟩,⟨(R u93 Z1527 93),(R Z7235 u24 24),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u56 Z2749 56),Z3885⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6256,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z7511 u24 24) u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2996,(R Z4561 u36 36)⟩,⟨⟨Z1122,(R Z6498 u92 92),Z1122,Z1122⟩,⟨(R Z2240 u108 108),(R Z7658 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3237,(R (R (R Z4840 u8 8) u38 38) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z5526,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R Z1409 u92 92),Z7029,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2551 113),Z3637⟩,⟨⟨Z529,Z6010,Z529,Z529⟩,⟨(R u29 Z1569 29),(R Z7308 u24 24),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u56 Z2794 56),(R (R (R Z4014 u8 8) u38 38) u72 72)⟩,⟨⟨Z930,Z6362,Z930,Z930⟩,⟨Z1956,Z7535,Z1956,Z1956⟩,(R Z3046 u127 127),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z1165,Z6550,Z1165,Z1165⟩,⟨(R u109 Z2320 109),(R Z7703 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3331,(R (R (R (R Z4863 u8 8) u36 36) u48 48) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5196,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6678,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7762 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3452⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5666 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u29 Z1477 29),(R Z7124 u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2604 113),Z3793⟩,⟨⟨(R u76 Z593 76),(R Z6126 u92 92),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1654 u92 92),(R Z7344 u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u113 Z2933 113),Z4254⟩,⟨⟨Z1004,(R Z6428 u83 83),Z1004,Z1004⟩,⟨Z2136,(R (R Z7582 u83 83) u92 92),Z2136,Z2136⟩,Z3089,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5346,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1321,Z6801,Z1321,Z1321⟩,(R u113 Z2506 113),Z3503⟩,⟨⟨(R Z347 u72 72),(R Z5768 u36 36),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1498 93),Z7209,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2676 u120 120),Z3873⟩,⟨⟨(R u80 Z755 80),Z6220,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1751,(R Z7495 u83 83),Z1751,Z1751⟩,Z2979,Z4462⟩,⟨⟨(R u93 Z1070 93),(R Z6474 u24 24),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z2199 44),(R (R Z7634 u24 24) u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3195,(R (R (R Z4825 u8 8) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5387 u38 38),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1359 u92 92),(R Z6847 u64 64),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u49 Z2523 49),Z3589⟩,⟨⟨(R u14 Z476 14),Z5976,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1533 93),(R (R Z7247 u64 64) u92 92),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2777,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z897,Z6274,Z897,Z897⟩,⟨Z1848,(R Z7517 u92 92),Z1848,Z1848⟩,Z3005,(R Z4568 u36 36)⟩,⟨⟨Z1135,(R Z6514 u92 92),Z1135,Z1135⟩,⟨(R (R u44 (R (R Z2264 u12 12) u36 36) 44) u48 48),(R (R Z7677 u24 24) u64 64),(R (R u44 (R (R Z2264 u12 12) u36 36) 44) u48 48),(R (R u44 (R (R Z2264 u12 12) u36 36) 44) u48 48)⟩,Z3309,(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5585 u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1415,Z7059,Z1415,Z1415⟩,(R u113 Z2555 113),Z3644⟩,⟨⟨(R Z536 u12 12),Z6022,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1590 93),Z7314,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u39 Z2807 39),(R (R (R Z4029 u8 8) u48 48) u72 72)⟩,⟨⟨Z934,Z6378,Z934,Z934⟩,⟨Z1969,Z7553,Z1969,Z1969⟩,(R Z3050 u127 127),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R Z1172 u24 24),(R Z6568 u64 64),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2324 109),(R Z7720 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3339,(R (R (R (R Z4871 u8 8) u38 38) u48 48) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4886 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1194,Z6592,Z1194,Z1194⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7725 u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3359⟩,⟨⟨Z194,Z5596,Z194,Z194⟩,⟨Z1424,Z7085,Z1424,Z1424⟩,(R u49 Z2577 49),Z3726⟩,⟨⟨(R u76 Z544 76),(R Z6056 u24 24),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z7326 u83 83),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z4039 u8 8) u72 72)⟩,⟨⟨Z959,Z6396,Z959,Z959⟩,⟨Z1975,Z7562,Z1975,Z1975⟩,(R u44 Z3060 44),(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5256,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),(R Z6708 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2421 109),(R Z7839 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3462⟩,⟨⟨(R Z296 u72 72),Z5695,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1487 93),Z7165,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2628,Z3829⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6152,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7357,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2958,(R Z4280 u38 38)⟩,⟨⟨Z1031,(R Z6440 u83 83),Z1031,Z1031⟩,⟨Z2171,(R Z7592 u83 83),Z2171,Z2171⟩,Z3105,(R (R (R Z4808 u8 8) u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5363 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1330,(R Z6812 u83 83),Z1330,Z1330⟩,(R u113 Z2511 113),Z3531⟩,⟨⟨(R Z352 u103 103),(R Z5777 u36 36),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1504 29),(R Z7218 u83 83),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2682 49),Z3878⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z6240,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1765,(R Z7502 u24 24),Z1765,Z1765⟩,Z2988,Z4502⟩,⟨⟨(R u93 Z1088 93),(R Z6484 u24 24),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2232,(R (R Z7641 u24 24) u92 92),Z2232,Z2232⟩,Z3207,(R (R Z4832 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5434 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1376,Z6911,Z1376,Z1376⟩,(R u49 Z2528 49),Z3615⟩,⟨⟨(R u76 Z489 76),(R Z5986 u92 92),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1556 29),Z7280,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2782 u120 120),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z920,(R Z6292 u64 64),Z920,Z920⟩,⟨(R Z1867 u104 104),Z7525,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3028,(R Z4593 u38 38)⟩,⟨⟨Z1143,(R Z6524 u92 92),Z1143,Z1143⟩,⟨(R u109 Z2313 109),(R (R Z7687 u24 24) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318,(R (R Z4853 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4893 u8 8) u72 72) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1198,Z6656,Z1198,Z1198⟩,⟨(R u109 Z2358 109),(R (R Z7731 u64 64) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3413⟩,⟨⟨(R u65 Z221 65),(R Z5610 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1434 u12 12),Z7092,(R Z1434 u12 12),(R Z1434 u12 12)⟩,(R u49 Z2587 49),Z3735⟩,⟨⟨(R u76 Z548 76),Z6082,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7333 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u56 (R u40 Z2846 40) 56),(R (R (R Z4046 u8 8) u72 72) u127 127)⟩,⟨⟨Z991,(R (R Z6406 u83 83) u92 92),Z991,Z991⟩,⟨(R u40 (R u39 Z1987 39) 40),(R (R Z7568 u24 24) u83 83),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,Z3067,(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5312 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),(R Z6747 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u49 Z2490 49),(R Z7848 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3488⟩,⟨⟨Z300,(R Z5710 u36 36),Z300,Z300⟩,⟨(R u93 Z1491 93),(R Z7175 u83 83),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2663,Z3850⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z6182 u83 83),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1712,Z7383,Z1712,Z1712⟩,Z2965,Z4318⟩,⟨⟨(R Z1038 u83 83),(R (R Z6452 u24 24) u92 92),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R Z2184 u108 108),(R Z7603 u83 83),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5376 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1350,(R Z6820 u24 24),Z1350,Z1350⟩,(R u113 Z2515 113),Z3542⟩,⟨⟨(R u65 Z446 65),Z5935,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z7229 u24 24),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,Z2734,Z3882⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6248 u24 24),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1801,(R Z7508 u24 24),Z1801,Z1801⟩,Z2993,(R Z4515 u36 36)⟩,⟨⟨Z1114,(R (R Z6492 u24 24) u64 64),Z1114,Z1114⟩,⟨(R Z2237 u108 108),(R Z7654 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3233 u64 64),(R (R (R Z4837 u8 8) u72 72) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R (R Z5468 u36 36) u48 48),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1402,(R (R Z6981 u24 24) u64 64),Z1402,Z1402⟩,(R u49 Z2532 49),Z3632⟩,⟨⟨(R Z510 u78 78),Z5996,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1566 29),(R Z7286 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2786 u120 120),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z924,(R Z6356 u24 24),Z924,Z924⟩,⟨(R u109 Z1905 109),(R Z7530 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3035,Z4684⟩,⟨⟨Z1147,(R (R Z6532 u64 64) u92 92),Z1147,Z1147⟩,⟨(R u109 Z2317 109),(R (R Z7696 u64 64) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3324,(R (R (R Z4858 u8 8) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4901 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1229,(R Z6672 u64 64),Z1229,Z1229⟩,⟨Z2382,(R Z7758 u64 64),Z2382,Z2382⟩,Z3427⟩,⟨⟨Z244,(R (R Z5616 u36 36) u127 127),Z244,Z244⟩,⟨(R u29 Z1468 29),(R Z7109 u24 24),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2591 49),Z3765⟩,⟨⟨Z557,(R Z6118 u83 83),Z557,Z557⟩,⟨(R u80 Z1646 80),(R Z7339 u24 24),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u49 Z2895 49),Z4246⟩,⟨⟨Z998,(R Z6414 u83 83),Z998,Z998⟩,⟨(R u109 Z2121 109),(R (R Z7576 u24 24) u83 83),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3079,(R (R (R Z4798 u8 8) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5337,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,(R Z6794 u24 24),Z1307,Z1307⟩,(R u49 Z2496 49),Z3496⟩,⟨⟨(R u39 Z320 39),(R (R Z5754 u36 36) u38 38),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1495 93),(R Z7203 u24 24),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2670,Z3861⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z6192 u92 92),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1736 u36 36),(R (R Z7490 u83 83) u92 92),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2972,(R Z4366 u127 127)⟩,⟨⟨Z1042,(R Z6460 u24 24),Z1042,Z1042⟩,⟨Z2189,(R (R Z7626 u64 64) u83 83),Z2189,Z2189⟩,(R Z3181 u64 64),(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5381 u36 36) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1355 u92 92),(R Z6833 u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2519 113),Z3581⟩,⟨⟨Z459,Z5964,Z459,Z459⟩,⟨(R u93 Z1528 93),(R (R Z7237 u24 24) u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2768,Z3886⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6258,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,(R Z7512 u92 92),Z1815,Z1815⟩,Z2997,(R Z4564 u36 36)⟩,⟨⟨Z1124,(R Z6500 u92 92),Z1124,Z1124⟩,⟨Z2241,(R (R Z7659 u24 24) u64 64),Z2241,Z2241⟩,Z3302,(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z5529,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R (R Z1410 u83 83) u92 92),Z7039,(R (R Z1410 u83 83) u92 92),(R (R Z1410 u83 83) u92 92)⟩,(R u113 Z2552 113),Z3639⟩,⟨⟨Z530,Z6012,Z530,Z530⟩,⟨(R u93 Z1580 93),(R Z7309 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u56 (R u39 Z2795 39) 56),(R (R (R Z4015 u8 8) u38 38) u72 72)⟩,⟨⟨Z931,Z6364,Z931,Z931⟩,⟨Z1957,Z7536,Z1957,Z1957⟩,(R Z3047 u127 127),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z1167,Z6552,Z1167,Z1167⟩,⟨(R u109 Z2321 109),(R (R Z7704 u64 64) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3333,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5197,Z35,Z35⟩,⟨(R (R Z1251 u72 72) u120 120),Z6680,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7765 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3454⟩,⟨⟨Z283,(R (R Z5667 u36 36) u48 48),Z283,Z283⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z7125 u92 92),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2612 113),Z3794⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6132,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7347 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2934 113),Z4266⟩,⟨⟨Z1005,(R Z6430 u83 83),Z1005,Z1005⟩,⟨(R u44 Z2150 44),(R (R Z7583 u83 83) u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R (R Z3101 u92 92) u108 108),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5353 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,(R Z6805 u64 64),Z1322,Z1322⟩,(R u113 Z2507 113),Z3505⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5769 u36 36) u48 48),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1499 93),Z7213,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R Z2677 u120 120),Z3874⟩,⟨⟨Z776,Z6224,Z776,Z776⟩,⟨Z1756,(R Z7496 u83 83),Z1756,Z1756⟩,Z2983,(R Z4474 u36 36)⟩,⟨⟨(R u93 Z1076 93),(R Z6476 u24 24),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2209,(R (R Z7637 u24 24) u92 92),Z2209,Z2209⟩,Z3197,(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5405,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1360,Z6854,Z1360,Z1360⟩,(R u49 Z2524 49),Z3591⟩,⟨⟨(R u14 Z477 14),(R Z5978 u83 83),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1535 93),Z7251,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2778,(R (R Z3991 u8 8) u72 72)⟩,⟨⟨Z904,Z6280,Z904,Z904⟩,⟨Z1854,(R Z7519 u92 92),Z1854,Z1854⟩,Z3006,(R Z4582 u36 36)⟩,⟨⟨Z1136,(R Z6516 u92 92),Z1136,Z1136⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z7679 u24 24),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,(R (R Z3311 u120 120) u127 127),(R (R (R Z4848 u8 8) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5587,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1417,Z7066,Z1417,Z1417⟩,(R u113 Z2556 113),Z3647⟩,⟨⟨(R u76 Z539 76),Z6024,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1591 93),Z7318,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z4030 u8 8) u48 48) u72 72)⟩,⟨⟨Z941,Z6380,Z941,Z941⟩,⟨(R Z1971 u104 104),Z7555,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3051 u127 127),(R (R (R Z4779 u8 8) u48 48) u72 72)⟩,⟨⟨(R Z1173 u24 24),Z6580,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2325 109),(R Z7721 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3351,(R (R (R Z4873 u8 8) u38 38) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4887 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1195 u83 83),Z6596,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7726 u64 64) u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3372⟩,⟨⟨(R u1 Z195 1),(R Z5597 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1426,Z7086,Z1426,Z1426⟩,(R u49 Z2578 49),Z3729⟩,⟨⟨(R u76 Z545 76),(R Z6058 u92 92),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7327 u83 83),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z960,(R Z6400 u64 64),Z960,Z960⟩,⟨(R Z1976 u104 104),(R Z7563 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3061,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5257 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1281 93),(R Z6712 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u80 Z2471 80),Z7844,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3463⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5697 u127 127),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1488 93),Z7168,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u56 Z2646 56),Z3830⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6172,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7364,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2959,Z4288⟩,⟨⟨Z1034,(R Z6444 u83 83),Z1034,Z1034⟩,⟨Z2180,(R (R Z7596 u64 64) u83 83),Z2180,Z2180⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨Z87,(R Z5372 u127 127),Z87,Z87⟩,⟨Z1341,(R Z6813 u83 83),Z1341,Z1341⟩,(R u113 Z2512 113),Z3536⟩,⟨⟨(R u1 Z408 1),(R (R Z5778 u36 36) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),(R Z7221 u83 83),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2708 113),Z3879⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z6242 u83 83),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R Z1789 u36 36),(R Z7503 u24 24),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2989,Z4504⟩,⟨⟨Z1095,(R Z6486 u24 24),Z1095,Z1095⟩,⟨Z2233,(R (R (R Z7642 u24 24) u64 64) u92 92),Z2233,Z2233⟩,Z3208,(R (R (R Z4833 u8 8) u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5451,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1380,(R Z6947 u24 24),Z1380,Z1380⟩,(R u49 Z2529 49),Z3617⟩,⟨⟨(R u76 Z499 76),(R Z5988 u92 92),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1557 29),Z7281,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2783 u120 120),(R (R Z4005 u8 8) u72 72)⟩,⟨⟨Z921,(R Z6350 u83 83),Z921,Z921⟩,⟨(R Z1868 u108 108),Z7527,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3029,(R Z4596 u38 38)⟩,⟨⟨Z1144,(R Z6526 u92 92),Z1144,Z1144⟩,⟨(R u109 Z2314 109),(R Z7688 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3319,(R (R (R Z4854 u8 8) u48 48) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4895 u8 8) u48 48) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1199 u83 83),Z6660,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u109 Z2360 109),(R (R Z7732 u64 64) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3417⟩,⟨⟨(R u65 Z226 65),(R Z5611 u36 36),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1436 u12 12),Z7093,(R Z1436 u12 12),(R Z1436 u12 12)⟩,(R u49 Z2588 49),Z3741⟩,⟨⟨Z550,Z6088,Z550,Z550⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z7334 u24 24),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u56 (R u40 Z2852 40) 56),(R (R (R Z4047 u8 8) u72 72) u127 127)⟩,⟨⟨Z992,(R (R Z6408 u83 83) u92 92),Z992,Z992⟩,⟨(R u39 Z1996 39),(R (R Z7569 u24 24) u83 83),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u44 Z3068 44),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5324,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),(R Z6766 u83 83),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2492 49),(R Z7850 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3489⟩,⟨⟨Z314,(R Z5715 u36 36),Z314,Z314⟩,⟨(R u93 Z1492 93),(R Z7176 u24 24),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2664,Z3854⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z6184 u83 83),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7385,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2967,(R Z4334 u38 38)⟩,⟨⟨(R (R Z1039 u83 83) u92 92),(R Z6454 u24 24),(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨(R Z2185 u108 108),(R Z7619 u83 83),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5377 u36 36) u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1352,(R Z6823 u24 24),Z1352,Z1352⟩,(R u113 Z2516 113),Z3564⟩,⟨⟨(R u65 Z447 65),Z5956,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1509 29),(R Z7232 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u56 Z2736 56),Z3883⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6250 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1812 u103 103),(R Z7509 u24 24),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2994,(R (R Z4553 u36 36) u38 38)⟩,⟨⟨(R Z1117 u24 24),(R Z6494 u92 92),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2238 u108 108),(R Z7655 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3234 u64 64),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z5472 u36 36) u127 127),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1407 u83 83) u92 92),(R (R Z6991 u64 64) u92 92),(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,(R u113 Z2549 113),Z3633⟩,⟨⟨Z512,Z6006,Z512,Z512⟩,⟨(R u29 Z1567 29),(R Z7291 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2787,(R (R (R Z4011 u8 8) u36 36) u72 72)⟩,⟨⟨Z926,(R Z6358 u92 92),Z926,Z926⟩,⟨(R u109 Z1906 109),Z7533,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3041,(R Z4728 u127 127)⟩,⟨⟨Z1148,Z6536,Z1148,Z1148⟩,⟨(R u109 Z2318 109),(R Z7699 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3326,(R (R (R (R Z4859 u8 8) u36 36) u38 38) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4902 u8 8) u72 72) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1232,Z6674,Z1232,Z1232⟩,⟨(R u45 Z2394 45),Z7760,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3430⟩,⟨⟨Z247,(R (R Z5663 u36 36) u38 38),Z247,Z247⟩,⟨(R u29 Z1470 29),(R Z7116 u24 24),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2602 113),Z3767⟩,⟨⟨Z564,(R Z6122 u24 24),Z564,Z564⟩,⟨(R u80 Z1648 80),(R Z7341 u24 24),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u113 Z2921 113),(R Z4250 u127 127)⟩,⟨⟨Z999,(R Z6416 u83 83),Z999,Z999⟩,⟨(R u109 Z2122 109),(R (R (R Z7577 u24 24) u64 64) u83 83),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3080,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5340,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1316,(R Z6795 u92 92),Z1316,Z1316⟩,(R u49 Z2497 49),Z3498⟩,⟨⟨Z340,(R (R Z5755 u36 36) u38 38),Z340,Z340⟩,⟨(R u93 Z1496 93),(R Z7204 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2674,Z3866⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z6212,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1749,(R Z7491 u83 83),Z1749,Z1749⟩,Z2973,Z4422⟩,⟨⟨(R u29 Z1044 29),(R Z6470 u24 24),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z2197 44),(R (R Z7631 u64 64) u83 83),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R Z3182 u64 64),(R (R (R Z4821 u8 8) u48 48) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5383 u38 38),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1356 u92 92),(R Z6834 u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2521 113),Z3582⟩,⟨⟨(R u14 Z465 14),Z5968,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1530 93),(R Z7242 u92 92),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2769,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z883,Z6260,Z883,Z883⟩,⟨(R Z1817 u103 103),(R Z7513 u92 92),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2998,(R Z4565 u36 36)⟩,⟨⟨Z1133,(R Z6510 u92 92),Z1133,Z1133⟩,⟨(R u44 Z2245 44),(R Z7675 u24 24),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3303,(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5531 u127 127),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1411 u83 83) u92 92),(R Z7041 u24 24),(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,(R u113 Z2553 113),Z3641⟩,⟨⟨Z531,Z6016,Z531,Z531⟩,⟨(R u93 Z1581 93),Z7310,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u56 Z2796 56),(R (R (R Z4016 u8 8) u38 38) u72 72)⟩,⟨⟨Z932,Z6366,Z932,Z932⟩,⟨Z1967,Z7537,Z1967,Z1967⟩,(R Z3048 u127 127),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R Z1170 u24 24),Z6556,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2322 109),(R Z7718 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3335,(R (R (R (R Z4867 u8 8) u36 36) u72 72) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5198 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6682,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u45 Z2398 45),Z7784,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3456⟩,⟨⟨Z292,(R Z5669 u36 36),Z292,Z292⟩,⟨(R u93 Z1484 93),(R (R Z7127 u64 64) u92 92),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2613 113),Z3797⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z6136,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7351 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2942,Z4269⟩,⟨⟨Z1009,(R Z6432 u83 83),Z1009,Z1009⟩,⟨(R u44 Z2151 44),(R (R Z7585 u83 83) u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R Z3102 u92 92) u108 108),(R (R (R Z4804 u8 8) u38 38) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5354 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,(R (R Z6806 u24 24) u83 83),Z1323,Z1323⟩,(R u113 Z2508 113),Z3506⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5772 u36 36),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1501 29),(R Z7214 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2679 u120 120),Z3875⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z6228,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1761,(R Z7499 u83 83),Z1761,Z1761⟩,Z2984,(R Z4476 u36 36)⟩,⟨⟨(R u93 Z1077 93),(R Z6478 u24 24),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2229,(R (R Z7638 u24 24) u92 92),Z2229,Z2229⟩,Z3199,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5407 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1368,Z6876,Z1368,Z1368⟩,(R u49 Z2525 49),Z3596⟩,⟨⟨(R u14 Z478 14),(R Z5980 u83 83),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1553,Z7252,Z1553,Z1553⟩,Z2779,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z906,Z6284,Z906,Z906⟩,⟨Z1860,(R Z7520 u92 92),Z1860,Z1860⟩,Z3009,(R (R Z4585 u36 36) u127 127)⟩,⟨⟨Z1137,(R Z6518 u92 92),Z1137,Z1137⟩,⟨(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u48 48),(R Z7680 u24 24),(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u48 48),(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u48 48)⟩,(R (R Z3312 u120 120) u127 127),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z183,(R Z5588 u36 36),Z183,Z183⟩,⟨Z1418,(R Z7082 u83 83),Z1418,Z1418⟩,(R u113 Z2557 113),Z3649⟩,⟨⟨(R u76 Z541 76),(R Z6028 u64 64),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1593 93),(R (R Z7320 u24 24) u83 83),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2835 u120 120) u127 127),(R (R (R Z4031 u8 8) u48 48) u72 72)⟩,⟨⟨Z945,Z6382,Z945,Z945⟩,⟨(R Z1972 u104 104),(R Z7556 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3052,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z1182,Z6582,Z1182,Z1182⟩,⟨(R u109 Z2326 109),(R (R Z7722 u64 64) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352,(R (R (R Z4874 u8 8) u38 38) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21089 ok21089)
