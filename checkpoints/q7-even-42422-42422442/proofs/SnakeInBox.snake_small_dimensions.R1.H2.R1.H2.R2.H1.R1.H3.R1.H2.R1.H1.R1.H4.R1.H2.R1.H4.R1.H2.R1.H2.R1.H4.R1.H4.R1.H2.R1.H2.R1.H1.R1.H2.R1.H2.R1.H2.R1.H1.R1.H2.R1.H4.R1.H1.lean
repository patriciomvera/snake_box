import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s34262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 972878684850651272) (lf 7084252365015470014480) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292335) (lf 123157382692916) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 17180983304) (lf 6510338127) (lf 6510338127))) (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 7181033515) (lf 8264843990133075312664) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745221) (lf 864786791201767470) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 127553281785876) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723237347941498886) (lf 878301993364799516) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308936883) (lf 7895918118056491204636) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412361) (lf 936833943771676680) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976937) (lf 135254426697816) (lf 7449976937) (lf 7449976937))) (node (node (lf 12147990677) (lf 95662612267043) (lf 12147990677) (lf 12147990677)) (node (lf 31339772813337) (lf 6420241643651337650206) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881991) (lf 16509747227) (lf 122610110881991) (lf 122610110881991)) (node (lf 3219847) (lf 1153040265822011472) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (node (lf 8117414155484147122316) (lf 105562780467216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 15033172044) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 1153030365385375752) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 900799099506311300) (lf 774708755769425936) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403915789) (lf 109961363914776) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 864790089602433076) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 9076626829067826954262) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973581) (lf 819744752982736926) (lf 1140973581) (lf 1140973581)) (node (lf 99517816152213) (lf 7379472334386467536924) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027391120) (lf 972862741059141644) (lf 14027391120) (lf 14027391120)) (node (lf 958579) (lf 7305793459875714990136) (lf 958579) (lf 958579))) (node (node (lf 87421443301511) (lf 100060658950198) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717040857240) (lf 8264925058224903012382) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348761) (lf 1107976778201088038) (lf 53332287348761) (lf 53332287348761)) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3473751) (lf 13221568645) (lf 13221568645)) (node (lf 352291) (lf 783705505100316688) (lf 352291) (lf 352291)) (node (lf 125907571875973) (lf 8264952087519248678956) (lf 125907571875973) (lf 125907571875973)) (node (lf 827427) (lf 118756651761676) (lf 827427) (lf 827427))) (node (node (lf 24740957888523) (lf 878287699444989976) (lf 24740957888523) (lf 24740957888523)) (node (lf 7449468943) (lf 783709903281045528) (lf 7449468943) (lf 7449468943)) (node (lf 8560262142083443753096) (lf 864791189248278582) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638233288) (lf 127555697705016) (lf 15638233288) (lf 15638233288))) (node (node (lf 114358941237388) (lf 12080144436) (lf 114358941237388) (lf 114358941237388)) (node (lf 1499191) (lf 810733700068573212) (lf 1499191) (lf 1499191)) (node (lf 14161584277) (lf 1044920335231418382) (lf 14161584277) (lf 14161584277)) (node (lf 7986913337) (lf 9076770962947600744504) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026202252887867526) (lf 963880284506996808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 8265006123018195828766) (lf 1466523) (lf 1466523)) (node (lf 14564270233) (lf 1107994370387132486) (lf 14564270233) (lf 14564270233)) (lf 3473693))) (node (node (node (lf 2617434119) (lf 3162467) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 8265006115321614434320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1008900880974053420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 127552879132686) (lf 1990819) (lf 1990819))) (node (node (lf 6346382602072256233604) (lf 83568118489112) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154485265) (lf 8265006119719660945432) (lf 3154485265) (lf 3154485265)) (node (lf 100344827939107644646129676) (lf 963875879145553984) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 129755660517446) (lf 7315693645) (lf 7315693645))) (node (node (lf 29139004465157) (lf 810742494416699427) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107859607) (lf 8265042150715703230492) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854576788) (lf 891797948437413910) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1711431637323710524) (lf 1153040265016705092) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10330573028832560988168) (lf 5829855753602429288464) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559197) (lf 11543363628) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 76974940848136) (lf 1728715) (lf 1728715)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 1302683) (lf 86871082516496) (lf 1302683) (lf 1302683)) (node (lf 1564847) (lf 123157516910646) (lf 1564847) (lf 1564847)) (node (lf 6375989279) (lf 8560117987306438590472) (lf 6375989279) (lf 6375989279))) (node (node (lf 9740205143286557491204) (lf 3416479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 6715326495137909162008) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 900815588220796974) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 101165136543766) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 107212853313564) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 1098963530357309448) (lf 5436465169) (lf 5436465169)) (node (lf 909393) (lf 135255500439656) (lf 909393) (lf 909393))) (node (node (lf 30238650343447) (lf 107214061289518) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 7379472335485979164702) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 882795697320525860) (lf 135804116164807) (lf 135804116164807)) (node (lf 3350935) (lf 8781713142954398154832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 117657408552976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 6641611587432091074604) (lf 1614019) (lf 1614019)) (node (lf 141302345490649) (lf 1153035862943596552) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1138699) (lf 819744752043212816) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 123155503644696) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 900818886621462580) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 127554355527716) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957263) (lf 86866519416862) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 8264916049926136627228) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718232147) (lf 1107970729880502284) (lf 7718232147) (lf 7718232147)) (node (lf 134706416615604) (lf 1153029269094957112) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118207768879239) (lf 105558217064483) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 810734799445983262) (lf 499763) (lf 499763)) (node (lf 6510288969) (lf 891820488761327684) (lf 6510288969) (lf 6510288969)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3440987) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 7084360451406527102992) (lf 1400995) (lf 1400995)) (node (lf 47834058006599) (lf 819749695416352812) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 17181016076) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 13087473688) (lf 42334217707533) (lf 42334217707533)) (node (lf 96218744414351) (lf 7379508360984463310872) (lf 96218744414351) (lf 96218744414351)) (node (lf 7181295691) (lf 8265042165009354391606) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 135252279214136) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570207763) (lf 13422362659) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 7379517370382741323804) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832836757) (lf 9932333076) (lf 14832836757) (lf 14832836757)) (node (lf 7852597337) (lf 1153055657374416952) (lf 7852597337) (lf 7852597337))) (node (node (lf 13745439023113) (lf 5235114051) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 86866653708318) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 1071971070926241872) (lf 761939) (lf 761939)) (lf 3408159))) (node (node (node (lf 10134560903) (lf 3359083) (lf 10134560903) (lf 10134560903)) (node (lf 10846928735012479320070) (lf 1008885487811264528) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964805) (lf 6715425586424339398702) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 17181032462) (lf 7047258149) (lf 7047258149))) (node (node (lf 774704907278172292) (lf 963877532842246168) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 385041) (lf 963853888912998424) (lf 385041) (lf 385041)) (node (lf 61028197523471) (lf 963880277192065096) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307833233580) (lf 17181491270) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10268876947) (lf 864785690951942188) (lf 10268876947) (lf 10268876947)) (node (lf 135801968418983) (lf 963856087936253980) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 140747891458070) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248936159) (lf 7969930297422576746566) (lf 17248936159) (lf 17248936159))) (node (node (lf 101715094462601) (lf 6641512492847125954576) (lf 101715094462601) (lf 101715094462601)) (node (lf 864795044384964764) (lf 100067235512366) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1810525) (lf 81372987424776) (lf 1810525) (lf 1810525)) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 10478020865789331144716) (lf 6715326490739862650896) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 141300197744825) (lf 117660629778496) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827031) (lf 7969876220142187741192) (lf 1827031) (lf 1827031))) (node (node (lf 110510650499207) (lf 3539325) (lf 110510650499207) (lf 110510650499207)) (node (lf 8633859947400709554314) (lf 711652309242986520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877768) (lf 963865983540887598) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 118757322850326) (lf 7047274535) (lf 7047274535))) (node (node (lf 6420178585566483398790) (lf 963877533110681628) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864341) (lf 10469605404) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448785) (lf 698140415009931276) (lf 5436448785) (lf 5436448785)) (node (lf 1657385143260479568) (lf 17181802604) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 47830836371475) (lf 864790088998453300) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362543129) (lf 8264916051025648255006) (lf 4362543129) (lf 4362543129)) (node (lf 8191327264458147414166) (lf 1071946881670430756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 1153049062452035672) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 2483134469) (lf 2483134469)) (node (lf 122606218043535) (lf 7084324422609508073488) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 783720898263105580) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 8707908112678497615880) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9597722763) (lf 107212048007184) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 7084324427007554584600) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311039013001) (lf 98961281613876) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 114360350015526) (lf 1908841) (lf 1908841))) (node (node (lf 5435957257) (lf 963857187447791646) (lf 5435957257) (lf 5435957257)) (node (lf 134702859460757) (lf 7379481341585722294300) (lf 134702859460757) (lf 134702859460757)) (node (lf 1990867) (lf 10403037198) (lf 1990867) (lf 1990867)) (node (lf 16577880279) (lf 1153030368606601272) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782145171) (lf 963875879145463872) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564861) (lf 7379517371482252951582) (lf 1564861) (lf 1564861)) (node (lf 15101272279) (lf 1071964473856475204) (lf 15101272279) (lf 15101272279)) (lf 3326229))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 10773348927598900822020) (lf 8264952072126085890064) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217785703672605851654) (lf 864785691555921964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1153035863212032012) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017446539126980612) (lf 810737553325326360) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 7084369463003828371480) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710733) (lf 8265105215404137693238) (lf 59928551710733) (lf 59928551710733)) (node (lf 1071986469458493610) (lf 118760409858116) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013723795) (lf 622659) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482309) (lf 891797948303196180) (lf 16443482309) (lf 16443482309)) (node (lf 1693418338862825528) (lf 8707755023276515573828) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48929945346057) (lf 123151745384515) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074925) (lf 1008893184392675358) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955020955674) (lf 1071975468972752984) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 6346382606463792283672) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 7896017207143898185774) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 7969876223440722624526) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 10940022812) (lf 43432789811215) (lf 43432789811215)) (node (lf 532497) (lf 6346391615862070296604) (lf 532497) (lf 532497)) (node (lf 100949364644900102929465358) (lf 123151745400908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 130855843250256) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 94563235029036) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 95668115193886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 13154607172) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753998954686) (lf 8560262136579375169606) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 119307280490633) (lf 684626313297985552) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 11677581358) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 108860778528776) (lf 761933) (lf 761933)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 846763051944411276) (lf 94567664025616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151800) (lf 117661166649416) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332555800657) (lf 7674737322161552801800) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 110511187370117) (lf 878287698908119056) (lf 110511187370117) (lf 110511187370117)) (node (lf 4094009381) (lf 95667712540696) (lf 4094009381) (lf 4094009381)) (node (lf 119311039013063) (lf 819754093328646196) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798631) (lf 135249997512726) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206245908614) (lf 774708756708950046) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593222676) (lf 6420241642551826022428) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223377) (lf 828747552983023628) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 17181868148) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546404981246148614) (lf 963869287243235380) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 7379481342685233922078) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 936839992360697894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3342675) (lf 4630814725) (lf 4630814725)) (node (lf 999903581552459918) (lf 6641611572038928285712) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940559313576148996) (lf 7084360466799689891884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214564942032) (lf 78074720927756) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624500363) (lf 963849490866397200) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 7895981166252251250712) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 1008905279020580916) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638249700) (lf 107764488110136) (lf 15638249700) (lf 15638249700))) (node (node (lf 114908697043081) (lf 13087637548) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759956) (lf 6715425576528734748700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564352197) (lf 882790748645785614) (lf 14564352197) (lf 14564352197)) (node (lf 16577650871) (lf 9076734934150581715000) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145159) (lf 109962102161480) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 7379562407478526738462) (lf 1564851) (lf 1564851)) (node (lf 123709622509721) (lf 936857584546742342) (lf 123709622509721) (lf 123709622509721)) (lf 3424537))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 810742502000967812) (lf 819734302253563920) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023044231) (lf 7896107278036934131756) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 101164599672846) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720901) (lf 864780748853870616) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 7379562404179991855128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 8265042170506912530496) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 17181474884) (lf 7315742797) (lf 7315742797))) (node (node (lf 15944596496403) (lf 15033720928) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957911) (lf 7896071240443822080028) (lf 101717107957911) (lf 101717107957911)) (node (lf 990910679371776148) (lf 10403102742) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 208914994790492) (lf 8707800059272789360708) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 48932092846101) (lf 123151745400899) (lf 48932092846101) (lf 48932092846101)) (node (lf 499757) (lf 100067101294636) (lf 499757) (lf 499757)) (node (lf 1810587) (lf 1108013062084804712) (lf 1810587) (lf 1810587)) (lf 3326245))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981061849222) (lf 7379400274593406222360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 819750794927980590) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 82473304375316) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863536651) (lf 878296495806578716) (lf 43433863536651) (lf 43433863536651)) (node (lf 3691405331) (lf 7084261378811794538524) (lf 3691405331) (lf 3691405331)) (node (lf 44535523156041) (lf 747682759421771784) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449731119) (lf 127557845188696) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268876933) (lf 810743601377476654) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 10603823134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511405016791359471638) (lf 14496784472) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248813248) (lf 8707908146763358076998) (lf 17248813248) (lf 17248813248))) (node (node (lf 972861642219094152) (lf 85771570872336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575607) (lf 109963242962996) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 129751499767816) (lf 15101304989) (lf 15101304989)) (lf 3391803))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 90117) (lf 90117)) (node (lf 237595) (lf 7379400270195359711248) (lf 237595) (lf 237595)) (node (lf 12819292319) (lf 105565330604086) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 7231952413996934955016) (lf 6510338079) (lf 6510338079))) (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 86871619387416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 7896071250339426730030) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 129752305074196) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 864776894858919964) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 8264852999531353325596) (lf 12282388627) (lf 12282388627)) (node (lf 5436465225) (lf 972862740790706184) (lf 5436465225) (lf 5436465225)) (node (lf 909421) (lf 17181638744) (lf 909421) (lf 909421))) (node (node (lf 12147925125) (lf 95668450983982) (lf 12147925125) (lf 12147925125)) (node (lf 3825655861) (lf 6641602572536254922782) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 16510050422) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 8707908152260916215888) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1302559) (lf 109960827043856) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 14362001486) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 7969930263337716285448) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 900803497552822404) (lf 774698305241579536) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119232770189) (lf 10201169944) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 864790089736650804) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1153022669743390742) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 819741998096760862) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447589) (lf 774704902915325980) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034097808) (lf 1044920335097200652) (lf 15034097808) (lf 15034097808)) (node (lf 958565) (lf 7674728341350577111096) (lf 958565) (lf 958565))) (node (node (lf 100615985504407) (lf 1008906383028650038) (lf 100615985504407) (lf 100615985504407)) (node (lf 105565532897432) (lf 6715425577628246376478) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973401673) (lf 140748629696550) (lf 5973401673) (lf 5973401673)) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3211609) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 783705505234534416) (lf 417827) (lf 417827)) (node (lf 15369543813) (lf 7084369473998944649260) (lf 15369543813) (lf 15369543813)) (node (lf 843843) (lf 127552744914956) (lf 843843) (lf 843843))) (node (node (lf 42333143932939) (lf 734173610880778264) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049810471) (lf 7895990173451506008088) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 129754720993336) (lf 1925227) (lf 1925227))) (node (node (lf 114358941237384) (lf 12214255651) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772698647) (lf 7896017197248293535772) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443400341) (lf 1071941932995690510) (lf 16443400341) (lf 16443400341)) (node (lf 7986815065) (lf 1153040264211398712) (lf 7986815065) (lf 7986815065))) (node (node (lf 7896026205551489900678) (lf 1008916274136809539) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1400987) (lf 900806791993557022) (lf 1400987) (lf 1400987)) (node (lf 123709622395033) (lf 140750777180230) (lf 123709622395033) (lf 123709622395033)) (lf 3490077))) (node (node (node (lf 4764917767) (lf 3195235) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 900799095412162576) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 963864884029276204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 129751902421006) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 702640716170477700) (lf 83568118751256) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 385069) (lf 8265042148516679974936) (lf 385069) (lf 385069)) (node (lf 61028331806791) (lf 1008911876090347584) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315497005) (lf 130855172161606) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836929063844724740) (lf 819749701120606252) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 85767142080540) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 936833944711200790) (lf 1761367) (lf 1761367)) (node (lf 17249001711) (lf 8707908145663846449220) (lf 17249001711) (lf 17249001711))) (node (node (lf 84122774184073) (lf 83572547584016) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 117659287601196) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 6789032397843495747592) (lf 1728667) (lf 1728667)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 1269907) (lf 6346391609265000529936) (lf 1269907) (lf 1269907)) (node (lf 1564831) (lf 109964048269376) (lf 1564831) (lf 1564831)) (node (lf 15101321431) (lf 1153022668803866632) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205143287027277830) (lf 3441021) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745452171) (lf 7084261376612771282968) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 7896107279136445759534) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 107762206408726) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938927759) (lf 85767142006812) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987412501) (lf 100066027552796) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 1107970729612066824) (lf 5436448841) (lf 5436448841)) (node (lf 893033) (lf 17181769832) (lf 893033) (lf 893033))) (node (node (lf 47830836387863) (lf 1008901980485607470) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 774706002426953758) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211661586583) (lf 891802896575283236) (lf 118211661586583) (lf 118211661586583)) (node (lf 3416479) (lf 1153051260938453072) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 123154966773776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 6715398563727063498796) (lf 1630403) (lf 1630403)) (node (lf 141302345490641) (lf 8560262102494514708488) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1006739467) (lf 864780748316999696) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 6420241640352802766872) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 900818886755680308) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 129753378816036) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140957193) (lf 89620801503262) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025317) (lf 6641611578635998052380) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151123) (lf 140747891376140) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 7674737348549831868472) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 105558217089088) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 810734799580200990) (lf 516147) (lf 516147)) (node (lf 6510288921) (lf 936856485035114564) (lf 6510288921) (lf 6510288921)) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 7379508356586416799760) (lf 1466531) (lf 1466531)) (node (lf 56630687948871) (lf 7896026213243641315372) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990885) (lf 7231952416195958210572) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888517) (lf 774708756306296856) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384971431) (lf 810731500911099928) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302214667) (lf 100060793241654) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 17181376568) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 819740899189112860) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443449541) (lf 738675560972320788) (lf 16443449541) (lf 16443449541)) (node (lf 7852597305) (lf 7674737355146901635140) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759301653) (lf 13086867532) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575917) (lf 963857187447865374) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 1107999867945271376) (lf 778323) (lf 778323)) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 1008885487811280912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 7379508373079091216430) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 6125057700878335901710) (lf 7852630117) (lf 7852630117))) (node (node (lf 774704907479523460) (lf 1008889885857701912) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362444817) (lf 1008889885857792024) (lf 4362444817) (lf 4362444817)) (node (lf 100949364644900102929465414) (lf 1008916274136858696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906717868) (lf 118761215164496) (lf 15906717868) (lf 15906717868))) (node (node (lf 99516339626131) (lf 94568939356204) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 1008892084881047580) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 11007123492) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577847519) (lf 8560226107782356140102) (lf 16577847519) (lf 16577847519))) (node (node (lf 119307280507017) (lf 6715299469142098378768) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 105564793733166) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 82472499068936) (lf 6510321741) (lf 6510321741)) (lf 3359023)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038606868) (lf 7084261372214724771856) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 141300197728441) (lf 123158187999296) (lf 141300197728441) (lf 141300197728441)) (node (lf 14967038111) (lf 8560172030501967134728) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187370119) (lf 3383707) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 963865983540903982) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927751) (lf 127553416003606) (lf 7449927751) (lf 7449927751))) (node (node (lf 711647915559436422) (lf 1008892084880957468) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987297813) (lf 10469621788) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 10403020812) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 135255903092846) (lf 1990771) (lf 1990771))) (node (node (lf 47832446984211) (lf 98966985867316) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 6641611579735509680158) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 1098968479434702884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 8781713156148537688168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 4630618117) (lf 4630618117)) (node (lf 855771350710796430) (lf 7379472327789397770256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940561512800755778) (lf 783720898397323308) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 141302345441489) (lf 8781695088973470040072) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624254603) (lf 79170071978000) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 7379472332187444281368) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107132035209) (lf 963869282075770932) (lf 128107132035209) (lf 128107132035209)) (node (lf 860261) (lf 118758396592166) (lf 860261) (lf 860261))) (node (node (lf 79724190736521) (lf 1008895937332641822) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 783712102170083356) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 738675560569667598) (lf 1728659) (lf 1728659)) (node (lf 16577880247) (lf 7969930289725995352120) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615985488007) (lf 1008911876090257472) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 819741998700740638) (lf 1548467) (lf 1548467)) (node (lf 14564384969) (lf 1098986071620747332) (lf 14564384969) (lf 14564384969)) (lf 3162391))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 7084369458605781860368) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 864785691690139692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1153051256375050252) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 810731500307120152) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 7379517368183718068248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162629) (lf 900825483691229248) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 127556503011396) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 1597516) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 7379562406379015110684) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832672917) (lf 936833944576983060) (lf 14832672917) (lf 14832672917)) (node (lf 1693418338862694456) (lf 1153030369411907652) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48932092846103) (lf 123158389325900) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074909) (lf 8265105202209998159902) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1098997066737025112) (lf 1827037) (lf 1827037)) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 819750800901554310) (lf 6420169582758764707864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 7084369475098456277038) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 8560172033800502018062) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863553039) (lf 10469531676) (lf 43433863553039) (lf 43433863553039)) (node (lf 1369129474180087824) (lf 6420178592157042720796) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 100949364644900102929432590) (lf 1008923970718318670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960527) (lf 134154378182736) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516339658901) (lf 963864889196724268) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 98966650126366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 13288824902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753462083774) (lf 8707836089169320017990) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 119309428007061) (lf 684626313432203280) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309039) (lf 117659421818926) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 114358336749576) (lf 6241755165) (lf 6241755165)) (lf 3424567)))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 990878240020267148) (lf 95667175669776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922748) (lf 123158724870216) (lf 140750441922748) (lf 140750441922748)) (node (lf 12986944728738600517712) (lf 7969885227341442498568) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187435657) (lf 711647910458277904) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020201997) (lf 98966247473176) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035271) (lf 7896026217641687826484) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 17181098006) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 774706001822973982) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 6641602571436743295004) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085524113) (lf 882790748511567884) (lf 123709085524113) (lf 123709085524113)) (node (lf 16309182643) (lf 17181884534) (lf 16309182643) (lf 16309182643))) (node (node (lf 87421443301523) (lf 1008905279020490804) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845495992472) (lf 783713201681711134) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777753) (lf 972868789379727398) (lf 1777753) (lf 1777753)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 6715398548333900709904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940561512599404548) (lf 810742496027377708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214564909264) (lf 90169349013516) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7453250302387237781643) (lf 1008885487811190800) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228243495) (lf 6641611576436974796824) (lf 4228243495) (lf 4228243495)) (node (lf 8560226109437932765320) (lf 8265105214304626065460) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542600) (lf 108863999754296) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79724123619464) (lf 11678277678) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 7084360458003596869660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449555) (lf 891797947900542990) (lf 16443449555) (lf 16443449555)) (node (lf 1112522164304265398) (lf 1153035866164822072) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6715326495144419672198) (lf 109956397858883) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564843) (lf 864777994974527518) (lf 1564843) (lf 1564843)) (node (lf 119311441666201) (lf 972886381565771846) (lf 119311441666201) (lf 119311441666201)) (lf 3375389))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682631049378) (lf 7379562399781945344016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575462789314) (lf 8265042159511796252716) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 107761669537806) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 864774695835664408) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 864774696439644184) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947140) (lf 105558351380544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893005) (lf 114362497499206) (lf 893005) (lf 893005))) (node (node (lf 29139004465171) (lf 15033983072) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 8265006121918684200988) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854691476) (lf 738675561106538518) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 208914994790460) (lf 1153035866970128452) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48932092846089) (lf 123158389325902) (lf 48932092846089) (lf 48932092846089)) (node (lf 499741) (lf 105564659515436) (lf 499741) (lf 499741)) (node (lf 1827027) (lf 140753058881640) (lf 1827027) (lf 1827027)) (lf 3162407))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 702645109854011416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 7896026214343152943150) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 101165002326036) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794823) (lf 783715955829489692) (lf 43432789794823) (lf 43432789794823)) (node (lf 7717969971) (lf 7379409283991684235292) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412365) (lf 828747552714588168) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 129756868477016) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147957909) (lf 819750800632234030) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 10603839518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 15570526312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162371) (lf 8781695123058330501190) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667668) (lf 6346382602065745772560) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575599) (lf 12080218164) (lf 12953575599) (lf 12953575599)) (node (lf 1810589) (lf 130851011411976) (lf 1810589) (lf 1810589)) (lf 3473723))))) (node (node (node (node (node (lf 155655) (lf 3506497) (lf 155655) (lf 155655)) (node (lf 253979) (lf 702640711807500304) (lf 253979) (lf 253979)) (node (lf 1564855) (lf 12214435894) (lf 1564855) (lf 1564855)) (node (lf 6376054863) (lf 7305739390291907379208) (lf 6376054863) (lf 6376054863))) (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 6346391613663047041048) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 135249863294996) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387275) (lf 900827138327379996) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308953267) (lf 94568469331996) (lf 16308953267) (lf 16308953267)) (node (lf 6510223439) (lf 1044920334828765192) (lf 6510223439) (lf 6510223439)) (node (lf 7449944145) (lf 129757942218856) (lf 7449944145) (lf 7449944145))) (node (node (lf 6641530511650192507012) (lf 95662612439086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 6715389548831227346974) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441649815) (lf 2097307) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 8781695128555888640080) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 10551816850382935736334) (lf 9664299024) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 614467) (lf 15033172046) (lf 614467) (lf 614467)) (node (lf 1585320401323098192) (lf 8560226073697495678984) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 900803498022609030) (lf 810737552788455440) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739125925) (lf 10201186328) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013061) (lf 7896071253637961613364) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 101166076067876) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140973577) (lf 864777994370547742) (lf 1140973577) (lf 1140973577)) (node (lf 103916265447573) (lf 774704903049543708) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329702032) (lf 1071941932861472780) (lf 123159329702032) (lf 123159329702032)) (node (lf 958517) (lf 8560172056890246201400) (lf 958517) (lf 958517))) (node (node (lf 118208171548823) (lf 1008906378532118582) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532881048) (lf 7084360459103108497438) (lf 105565532881048) (lf 105565532881048)) (node (lf 48934106505241) (lf 882806692436803640) (lf 48934106505241) (lf 48934106505241)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 7895990169053459496976) (lf 1351843) (lf 1351843)) (node (lf 1026930679425286276) (lf 7379517379178834346028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106994141370981130044981282) (lf 129751768203276) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 711652308504789016) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 6715425574329711493144) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 900819986133090358) (lf 5302231115) (lf 5302231115)) (node (lf 13355938164705535279146) (lf 130854232637496) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 114358941221000) (lf 12885426211) (lf 114358941221000) (lf 114358941221000)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832836805) (lf 1107970730014720014) (lf 14832836805) (lf 14832836805)) (node (lf 7986815033) (lf 9003074058645175894072) (lf 7986815033) (lf 7986815033))) (node (node (lf 7896026205551422750854) (lf 1008916280780783688) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855787295240175770) (lf 900806792127774750) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1008925627905540248) (lf 972891879123910736) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522845))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (node (lf 30239724199943) (lf 8265042144118633463824) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 1008900880974069804) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 130851414065166) (lf 1876069) (lf 1876069))) (node (node (lf 774698310208405636) (lf 107212584894488) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362461201) (lf 83568118824984) (lf 4362461201) (lf 4362461201)) (node (lf 44535523106831) (lf 8265105220901695832128) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906717924) (lf 134153707094086) (lf 15906717924) (lf 15906717924))) (node (node (lf 86321931657363) (lf 864785690750451747) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669463) (lf 963856087936237596) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 1044920335768289302) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249001695) (lf 1153049061109858372) (lf 17249001695) (lf 17249001695))) (node (node (lf 101715094462613) (lf 6346364587667236257808) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058205) (lf 123156845821996) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 1152998479547695112) (lf 1663131) (lf 1663131)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 1269899) (lf 6420178585559972954128) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 12885524544) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 7305793433487435923464) (lf 1843423) (lf 1843423))) (node (node (lf 9740205143287027277828) (lf 3473789) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15772016811) (lf 7379409281792660979736) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 8265042160611307880494) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 108861718052886) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 107212853329948) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 105563585773596) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 698136016963354636) (lf 6510223437) (lf 6510223437)) (node (lf 893009) (lf 134156257230956) (lf 893009) (lf 893009))) (node (node (lf 47832447000599) (lf 819754099167117364) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543157) (lf 774706002561171486) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 972867689868099620) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 1153055658985029712) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 4630585349) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 6420241635954756255760) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 7084333445201925619756) (lf 1663171) (lf 1663171)) (node (lf 123709890961617) (lf 8707836055084459556872) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2885787659) (lf 864770297789153296) (lf 2885787659) (lf 2885787659)) (node (lf 846771849111306380) (lf 6641602569237720039448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 7896107282434980642868) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 135250937036836) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 86866653634590) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025301) (lf 6715398554930970476572) (lf 134702591025301) (lf 134702591025301)) (node (lf 12470512451469747699730) (lf 698139315632504846) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 7969885253729721565240) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 105558351282211) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 7896017198347805163550) (lf 516123) (lf 516123)) (node (lf 5973286937) (lf 972885282054144068) (lf 5973286937) (lf 5973286937)) (lf 3195157))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 810727102864588816) (lf 1351717) (lf 1351717)) (node (lf 47834057990151) (lf 8264961094718503436332) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 7674674273965792755724) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 774702703288090648) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384971407) (lf 810731501045317656) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 963870381587398710) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 108864805060676) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 622627) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 819740899323330588) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564237461) (lf 747682760227078164) (lf 14564237461) (lf 14564237461)) (node (lf 7852466233) (lf 7969885260326791331908) (lf 7852466233) (lf 7852466233))) (node (node (lf 48929945346069) (lf 117653516156995) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575901) (lf 1008893184392658974) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 140751448268880) (lf 778315) (lf 778315)) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3408241) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 5829873772398985314328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 810743595539005486) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 8781388847497343172622) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 711654507528044572) (lf 1171471) (lf 1171471)) (node (lf 532525) (lf 8265105198911463276568) (lf 532525) (lf 532525)) (node (lf 100948774286038799349235726) (lf 8265105225299742343240) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307833233580) (lf 127557308317776) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10537312403) (lf 94563100811308) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 8265105201110486532124) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 11141341222) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753999085790) (lf 8707800060372300988486) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 119309428007063) (lf 7084234350616960499728) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592311) (lf 109962840309806) (lf 4362592311) (lf 4362592311)) (node (lf 794717) (lf 101164197019656) (lf 794717) (lf 794717)) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 10478164998020038606860) (lf 7379409277394614468624) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115624304824) (lf 13422395464) (lf 106115624304824) (lf 106115624304824)) (node (lf 1826975) (lf 8707745983091911983112) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432581) (lf 734170311808974864) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251173) (lf 8264852997332330070040) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147973) (lf 7084369478396991160372) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 129752439291926) (lf 7449927719) (lf 7449927719))) (node (node (lf 783705509597364358) (lf 10940039198) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 117658213859356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750363153) (lf 738675560435449868) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 17181818990) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371463) (lf 98961147322420) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107974297) (lf 6715398556030482104350) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 882796796832153638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 1153051262549065832) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 999886538786652302) (lf 774698305845559312) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953832472922519257092) (lf 7895990184446622285868) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714764496) (lf 1153049057083326472) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476787339) (lf 79170072240144) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 774702703892070424) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 1008905279020564532) (lf 128107668906121) (lf 128107668906121)) (node (lf 860233) (lf 130853024677926) (lf 860233) (lf 860233))) (node (node (lf 114908697059469) (lf 1008893184392585246) (lf 114908697059469) (lf 114908697059469)) (node (lf 6936804533563976614036) (lf 783712102304301084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 747682759824424974) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 8560226100085774745656) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532423) (lf 109956263641155) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 819741998834958366) (lf 1548459) (lf 1548459)) (node (lf 14564384921) (lf 1107993270875504708) (lf 14564384921) (lf 14564384921)) (lf 3375385))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 7379517363785671557136) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 7896071249239915102252) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 81373390077966) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 819744752580083736) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 819738700165857304) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388872717) (lf 900825483825446976) (lf 44535388872717) (lf 44535388872717)) (node (lf 893035) (lf 129755526299716) (lf 893035) (lf 893035))) (node (node (lf 7748434236364146507923) (lf 1597518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 864776895462899740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443285653) (lf 1044920335634071572) (lf 16443285653) (lf 16443285653)) (node (lf 1693418338057388088) (lf 7969930296323065118788) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 31337759285257) (lf 117653516173379) (lf 31337759285257) (lf 31337759285257)) (node (lf 499765) (lf 95669054717996) (lf 499765) (lf 499765)) (node (lf 1810643) (lf 1108004265991782488) (lf 1810643) (lf 1810643)) (lf 3227941))) (node (node (node (lf 11208417415) (lf 3277175) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531652258) (lf 6641530511643681980440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745223) (lf 7379517380278345973806) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 8560262105793049591822) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750411) (lf 13087506460) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 6641539521041959993372) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 698134917183275016) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960495) (lf 135253889826896) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537345173) (lf 963864884029186092) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925142) (lf 105563719991326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 13959913552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135255903944894) (lf 9076770970644182138950) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 119309428007049) (lf 7895891089861657165840) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 123156980039726) (lf 4228309023) (lf 4228309023)) (node (lf 761885) (lf 118756383326216) (lf 761885) (lf 761885)) (lf 3522871)))) (node (node (node (node (lf 1597579) (lf 3293511) (lf 1597579) (lf 1597579)) (node (lf 990895282651873428) (lf 98965710602256) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441922744) (lf 639052) (lf 140750441922744) (lf 140750441922744)) (node (lf 12986944728738600517712) (lf 8560181037701221892104) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 684626317392527492) (lf 10939924496) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234853) (lf 100065759117336) (lf 7315234853) (lf 7315234853)) (node (lf 114912455614601) (lf 8264961099116549947444) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 7305739397988488773654) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 810737553727979550) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 6715389547731715719196) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034097864) (lf 891797947766325260) (lf 15034097864) (lf 15034097864)) (node (lf 1108019665060905138) (lf 8707836070477622345764) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 100615582834835) (lf 1008913530995081268) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565532897460) (lf 783713201815928862) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348809) (lf 1044926383417786406) (lf 53332287348809) (lf 53332287348809)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 7084333429808762830864) (lf 303139) (lf 303139)) (node (lf 15369576645) (lf 810742496161595436) (lf 15369576645) (lf 15369576645)) (node (lf 1153045214430691536) (lf 101164465455116) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1155085) (lf 1008913528579162128) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 6715398552731947221016) (lf 3154436111) (lf 3154436111)) (node (lf 8560262138234951729288) (lf 7379562420672666271798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 114361557975096) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 936828446616682632) (lf 12080021539) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857884217955877012) (lf 7379508363183486566428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564352149) (lf 936833944174329870) (lf 14564352149) (lf 14564352149)) (node (lf 7986913385) (lf 8560262128882793775160) (lf 7986913385) (lf 7986913385))) (node (node (lf 7895918115861830975622) (lf 109964249645128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 864777995108745246) (lf 1564827) (lf 1564827)) (node (lf 15101272265) (lf 1044943975603830854) (lf 15101272265) (lf 15101272265)) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 1026915284114751620) (lf 864770298393133072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 963880284776317062) (lf 94563235102764) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 114358739402766) (lf 1925283) (lf 1925283))) (node (node (lf 95118293082253) (lf 900803493190197272) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 864774696573861912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 963875879145537600) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 892973) (lf 118760544075846) (lf 892973) (lf 892973))) (node (node (lf 15944596496389) (lf 783720896249823267) (lf 15944596496389) (lf 15944596496389)) (node (lf 105015777091751) (lf 900805692481929244) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070428668052) (lf 747682760361295894) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 208914994659388) (lf 8560262135479863541828) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10330428896601853558792) (lf 1008923970718318659) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559221) (lf 109962706092076) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 1099009161364930670) (lf 1827019) (lf 1827019)) (lf 3211559))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 702645109988229144) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 7379562416274619760686) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 114359142055956) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 783712101566103580) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282405043) (lf 711654508132024348) (lf 12282405043) (lf 12282405043)) (node (lf 5436465229) (lf 882790748243132424) (lf 5436465229) (lf 5436465229)) (node (lf 16040911023) (lf 130856380121176) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626117) (lf 864786796906020910) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 117658348077086) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 15838961772) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3187075) (lf 8560262142076933308496) (lf 3187075) (lf 3187075))) (node (node (lf 7969822186296669536392) (lf 6420169578360718196752) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 12080234548) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 134149546344456) (lf 1826911) (lf 1826911)) (lf 3350935))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 702640711941718032) (lf 1286299) (lf 1286299)) (node (lf 12819226783) (lf 117659958689846) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 7674674271766769500168) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740205138888510980100) (lf 3391869) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 6641539518842936737816) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 900815588086579246) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 17181081620) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 85767007789084) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 95667980976156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412305) (lf 1071941932593037320) (lf 53331750412305) (lf 53331750412305)) (node (lf 909417) (lf 134155988795496) (lf 909417) (lf 909417))) (node (node (lf 1237015) (lf 95668451000366) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 7084324430306089467934) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 747687708499165220) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326211) (lf 9076843033735778336848) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 10551960965571011592206) (lf 9664315408) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 123710025179345) (lf 8707800026287440527368) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 900803498022609028) (lf 819734300642795536) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739125901) (lf 117657945423896) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 8265006135112823734324) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 114360215797796) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 86866519154718) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859493557) (lf 7895981168451274506268) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728595) (lf 1098963530625744908) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 8707746009480191049784) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615582834823) (lf 900825483422752832) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 7379508364282998194206) (lf 516157) (lf 516157)) (node (lf 5973401625) (lf 891813891691561016) (lf 5973401625) (lf 5973401625)) (lf 3293453))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 6715425569931664982032) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 819749695282135084) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 135249326424076) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 10939990040) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943849737030778894) (lf 7084360455804573614104) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7181279307) (lf 900819986267308086) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 134152767569976) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 7084369465202851627036) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443482329) (lf 140747891392526) (lf 16443482329) (lf 16443482329)) (node (lf 7986683961) (lf 1153051259327840312) (lf 7986683961) (lf 7986683961))) (node (node (lf 1253401) (lf 10939383884) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 8265042151815214858270) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 1044949473161969744) (lf 778333) (lf 778333)) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 56628540203047) (lf 79170072313872) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 135249460641806) (lf 7047258181) (lf 7047258181))) (node (node (lf 774704907479523466) (lf 963853888912908312) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 532527) (lf 963853888912982040) (lf 532527) (lf 532527)) (node (lf 61028331806735) (lf 109956397891656) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307833233580) (lf 135253218738246) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516071190675) (lf 864785697394393132) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 1008892084881031196) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 1071941933532561430) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249001663) (lf 1153051260133146692) (lf 17249001663) (lf 17249001663))) (node (node (lf 119307280507029) (lf 6420151563962208682000) (lf 119307280507029) (lf 119307280507029)) (node (lf 12684992669) (lf 98967723868206) (lf 12684992669) (lf 12684992669)) (node (lf 999920077649821850) (lf 78074452492296) (lf 999920077649821850) (lf 999920077649821850)) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 1286173) (lf 6641539514444890226704) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702584) (lf 12885540928) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321375) (lf 7674728314962298044424) (lf 15101321375) (lf 15101321375))) (node (node (lf 84122371432583) (lf 3506557) (lf 84122371432583) (lf 84122371432583)) (node (lf 15771984011) (lf 711652309108768792) (lf 15771984011) (lf 15771984011)) (node (lf 99135754527527676485877828) (lf 95662746730542) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 114359276273686) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 963856087936163868) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 698139315498287116) (lf 53331750395921) (lf 53331750395921)) (node (lf 860241) (lf 135255768875116) (lf 860241) (lf 860241))) (node (node (lf 30238650327059) (lf 864790095440904244) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825639449) (lf 7895981169550786134046) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 1044925283906158628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 8707908156658962727000) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 105014031999119) (lf 6641602564839673528336) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 7379481350381815316524) (lf 1728707) (lf 1728707)) (node (lf 141302345474265) (lf 1153040260990173192) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 80396297311661228071944203) (lf 79169938022416) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1062952877763674276) (lf 6715389545532692463640) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668971721) (lf 8265042163909842763828) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 17181212708) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957261) (lf 107212987547678) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 7084333436405832597532) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761491) (lf 698140415144149006) (lf 1761491) (lf 1761491)) (node (lf 13798700558169410289718) (lf 9076689898154307928120) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532435) (lf 105558351306816) (lf 118208171532435) (lf 118208171532435)) (node (lf 11584834534455200006170) (lf 8264952079822667284510) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12691792317210438467608) (lf 1044942876092203076) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 810727102998806544) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 7379562415175108132908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876131) (lf 8707691942095406694412) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 783715955561054232) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746023) (lf 7896017195049270280216) (lf 131404458746023) (lf 131404458746023)) (node (lf 128656485138570) (lf 963870381587415094) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040943787) (lf 114362363281476) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 1335372) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 7896026204447548293148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449493) (lf 882790749048438804) (lf 16443449493) (lf 16443449493)) (node (lf 7047159865) (lf 8560181070686570725444) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759301641) (lf 123156241842252) (lf 31337759301641) (lf 31337759301641)) (node (lf 532541) (lf 963857187447881758) (lf 532541) (lf 532541)) (node (lf 680011) (lf 1044953871208480856) (lf 680011) (lf 680011)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3457393) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 85772107743256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 810743595673223214) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 7674674275065304383502) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 878288799225069596) (lf 25840603766799) (lf 25840603766799)) (node (lf 368657) (lf 86871887822876) (lf 368657) (lf 368657)) (node (lf 100949364581849158054887438) (lf 117653516173388) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906668716) (lf 129756331606096) (lf 15906668716) (lf 15906668716))) (node (node (lf 12147925139) (lf 107213927055404) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 94568603549726) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 13153894427) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753999085758) (lf 1153035867104346182) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 101715094446217) (lf 7379382255796850196496) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 11677564974) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 107761266884616) (lf 6510321693) (lf 6510321693)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 103914386137229) (lf 711647911062257680) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 13422411848) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 1153029265873731592) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499205) (lf 702640711203520528) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 94568200896536) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 7379517383576880857140) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 130851950936086) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206245908618) (lf 13087522846) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593337364) (lf 123155772080156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 747682759690207244) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 135256305746036) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 98966985883700) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719513) (lf 7084333437505344225310) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061472918) (lf 891803996086911014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 1153052362329145452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459926) (lf 774698305979777040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 6715425585324827770924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942040) (lf 1153051256106614792) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624270987) (lf 107212048023568) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 774702704026288152) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262142083443769540) (lf 963869282075787316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 135251071254566) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697059465) (lf 11544059948) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759972) (lf 7895990175650529263644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 828747553117241358) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 8707800052675719594040) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 109964249628744) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 8264961087021922041886) (lf 1548443) (lf 1548443)) (node (lf 123709622509769) (lf 140750642962500) (lf 123709622509769) (lf 123709622509769)) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 819734302119346192) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 900814488574951468) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 91268994875406) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 819738699561877528) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071952929991475342) (lf 8264961083723387158552) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162573) (lf 7896107289032050409536) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742797) (lf 135253084520516) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 864776895597117468) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854691524) (lf 1071941933398343700) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1693417238545760312) (lf 8560226106682844512324) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48929945329673) (lf 117660831105102) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094009373) (lf 98967589650476) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 1071984265065775208) (lf 1810635) (lf 1810635)) (lf 3309861))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 1035923583015338118) (lf 6715317487938654404632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 819750794793762862) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 1153055654555844622) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794827) (lf 774704902311346204) (lf 43432789794827) (lf 43432789794827)) (node (lf 3691421747) (lf 6715326497336932417564) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 10402988040) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 17181573200) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516071190661) (lf 1008900880973979692) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 109961766567966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 14496235547) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248821441) (lf 1153040265150922822) (lf 17248821441) (lf 17248821441))) (node (node (lf 828746454143238280) (lf 5829873768000938803216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 105565196386356) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 127552476479496) (lf 1843421) (lf 1843421)) (lf 3359035)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 990895282651873420) (lf 100065222246416) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441906360) (lf 14362001484) (lf 140750441906360) (lf 140750441906360)) (node (lf 1585320401457348696) (lf 8707754990291166740488) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379382255801213173892) (lf 13087408144) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315234829) (lf 105563317338136) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906183) (lf 7379562419573154644020) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 7969822184643240591382) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 810734798842003486) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025331) (lf 7084324429206577840156) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329702032) (lf 936833944040112140) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007157) (lf 1153035864956862502) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879251) (lf 864791194952532022) (lf 118207768879251) (lf 118207768879251)) (node (lf 864792845495992472) (lf 7895990176750040891422) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288983) (lf 1071947981182058534) (lf 6510288983) (lf 6510288983)) (lf 3457291))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 7379481334988652527632) (lf 319523) (lf 319523)) (node (lf 13490495621) (lf 7896017206044386557996) (lf 13490495621) (lf 13490495621)) (node (lf 843877) (lf 114358605185036) (lf 843877) (lf 843877))) (node (node (lf 15944059559947) (lf 702645109250031640) (lf 15944059559947) (lf 15944059559947)) (node (lf 7449468967) (lf 783709903146827800) (lf 7449468967) (lf 7449468967)) (node (lf 8560262142083443769480) (lf 864791189114060854) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638249672) (lf 118759604551736) (lf 15638249672) (lf 15638249672))) (node (node (lf 936828446616682632) (lf 12080930868) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424645268) (lf 810733699934355484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443400389) (lf 972862741193359374) (lf 16443400389) (lf 16443400389)) (node (lf 7986913369) (lf 8781623057767711047736) (lf 7986913369) (lf 7986913369))) (node (node (lf 7896026205551489900690) (lf 963880277192015939) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 7896071241543333707806) (lf 1466539) (lf 1466539)) (node (lf 15101272217) (lf 1071965573368102982) (lf 15101272217) (lf 15101272217)) (lf 3440925))) (node (node (node (lf 4764852231) (lf 3539297) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682161262724) (lf 864770298527350800) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035937878814244998) (lf 963864884029259820) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 118756785979406) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049477) (lf 83567984533528) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362461229) (lf 7896071238244798824472) (lf 4362461229) (lf 4362461229)) (node (lf 100344827939109294114947084) (lf 1008911876090331200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 127556637229126) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004497941) (lf 783720904101576748) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505339063) (lf 7896107269240841109532) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269451923604) (lf 882790749182656534) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 208914457788476) (lf 8707836088069808390212) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10330573028832560988180) (lf 5756068777307456864272) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559213) (lf 11543347244) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 1108016360619688046) (lf 1826971) (lf 1826971)) (lf 3227943))) (node (node (node (lf 13745036271623) (lf 3539321) (lf 13745036271623) (lf 13745036271623)) (node (lf 3154485291) (lf 7895909108658213191704) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 864786791067549742) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 118757188632596) (lf 16443613413) (lf 16443613413))) (node (node (lf 81604190059559036492267526) (lf 878297595318222876) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 711654508266242076) (lf 12148170899) (lf 12148170899)) (node (lf 44535523155985) (lf 891797947497889800) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407344877742) (lf 134154915053656) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537312389) (lf 864786790463569966) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558581) (lf 123155906297886) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 15973179502) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 9076770976141740277840) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850667656) (lf 6641530507245635469328) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581247) (lf 117659824472116) (lf 1581247) (lf 1581247)) (node (lf 6510338135) (lf 135249057988616) (lf 6510338135) (lf 6510338135)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p34262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43de1a590f6a1ff1a5c2b884528f3702241bcc8510f350dde1bb83b906f1420e11e9082a1ef08fc87b487387fe3fd23efc7df0f5721cc3d550fd8b0a118287dc00d001206ea87cc009037943de348806104d9116e215845aa1eb12d4052433f80e6117a19dc33f07660cea879c5f721e3182c31a501380f2404a877c1a50c26164a876c1750bf6156a2c1c58308b543ae25390e98cf61ada73dc4050ee1070e0e18e7b03ae3afa0e1c1d503b639fa0dfc1c3002a06fa78ccf191d5e0c4c74346ef8bee16f431a46eb8dde192437550e78a82179a872c0b101c1438e38b8728a1c31c5c342872886bf17dc86f435b86be0d6c1e250df8c1a18d286ec40106e1436e0a581bca1b3209c44488308543142428c851119e1093e11e80310542093a86bc1810671435605880e4910f0ebc443888482a708240a985e6a19b05b4866427b8d5a09ea869c7770c7543461fd9022a19f0f7c31ec3ff083518ee31e85d30c751fce43e87f2a19b17ec7cd421f840e087a865c60f0c69432605880e2a18f083410380e2a18b02c408950c384920a1c01150ab80b242aa1a2c34504d943061fd8414a17f1a6c228c42308a142f6211806508a542ee17e83c4a1730edc1e182aca16f091c3548662a16b1f6c3cb50b38d5201ac13b50b1810e1f4e3e990af91061e62856c5390bcd42ae21184512153021c40bc81711021e5a853c0150036044a852c28505a5428e30b8778a14312ac35b509f8d3a1ae284ec389072232f2443c8930fed1e2e443878b10aa187a84dc3ef081d42661e6840ea12f222c43dc7530f1b1e3443d50958bda1d6221bc421086d424e4408816a12308f4127508f80d2027a29dc53b0bcd27d64fa89eb032e2782846c69d0d6d422e1968558a113360c6bc87431af5421e210866708fa10da3eac7a50fa9421637f82850789420e1868669006a0942840d081025e048472e50819c7204a471f507f881608da83ec4c50bd6137283dc1a50c2608ea075c61508161dca073c0e7001603aa7dbc4031f6d41e630887390ee141de10283f5031208a283ac20507ee03f4115507387b21b8c3af507190b621744024237841208da837c60d0eee41b61ff8772a0d7181c102818b044e107e2bb900f0f951076122803f0d0e0cac12f40a7883e0ec420e40a5814e0024052478180d202923bfc0070f021dfa834c6cd099d118e03b84628f7321f43dc4463885616343558462a0cf10243ba50658cfa1aea831c669049d41861239060a08f10ac823506186c209e282fc49b0d7d154629f85510bcd417612386a304ed3e1e33c86b89eff0c141e24f3985fa0dca799cf7f1e663cd43a18f389eff3dfc7be87471f0d3dfe3a787451efd416e2499042a0b310a4122804d0045415e29785e6a0ab125482447ad91061eb2829cd430bcd4146344804d0889204e4288812a09f220c3e9504d8e2e1cea825c49b20931a8482150478b0a126423047d9829a0f123c4c7890fb11ec63c487b08177083405d5045816e044a22ec42b08b9410e215845ea0831a9c81fc6af05a940e621590388f271f3c310879310bd40a6301860918c91f1e81487c6a07b1e3c3e6503b84f61aa43568774a0731abc22f50378d5a09e281ac24704f540ce0a881baa063052c0dd47c38bf21f0a817c3e7043940b62938558a05718042f784ed0c4220be41790299126214a813c17f02da008a812c16902f2008a811c28505b108762fd821ca04310ac231501fa022188280ec42b0d5e118a80dc2470d5e09ea80cc3e108351e9643987a4a01b081c8065017912620ba408c16310221ebe43587aea02b220c40650138d5e09e241dc893107520d63de88548f1f1e3c41a50119f5a2152807c78d107d40361f0821ea017204c42887d6a0130f7c7f84843901a220c421500784120834089411985e20462802c72507aa1d72801c7ef10fa222a800c28505a93ffe34f86b69dff19e439486530d6d1b0636087490e963afa360cec10e9a3be235fc6bf0c8e1b02763cec71dfe1d3c7834ffd8f22223a7fdc0bd0da63fc2437c78f10dd3f561eb8fd49ff33eb47f34ff787be10527f3c3d31fcd3fd61cc8fa485bb0efc16e4ff38492092c1e24ff1850a0aca7f7c2f114a93fb639f873d1df13fae0fc831d03fd3fa603380a10016044a3cac7950fe20d427e6c3ed1f993f9e2fa87250eb93f961f68fbc9fc73f1420747e790021ef644487bc8efb1df43f382829fc30f8c1564239821e08e20a9c153046d3f7e216842f0bcd3f761f1825305593f6e17889ee9fb306047cd4fd7881e3f143af4fd58bea1b743af4a0385e2280a7e9c2fd1f953f461f88fcf8e4a3f362078fc50eb93f2e14283e307893f2610185f504253f1e17682f114653f167d6880095930e441c68ac89f870f947e0c1731f353efe1f783ed18e93ef617b83509f7717d43ae4fb982f608027dbc209034608da7dac6790d6d28fe3e887db91021f6a08cc2e7147d045e08b80130231201e3c9880690c31df443086448fd7224c3f54fb38296008a7d8c20904713ebe297855a9f5b22244434fab8ffe3ea644987c69f4f02f41594fa587ba10527d1c3e3055d1f0e1f3821e8f231e443e14fa18a0a3e7e3008620843b081c0ba821c9f3b19643288209046e06940d1873a9f37081c10e4f99840617bc1e682128c4b081430183f10451188e31285c70c45) (ReplayFast.packedGroup 6 0x187c3cf8854a3b7017c8ad82c10f55476617e8334a3af0a3433151d58582290a8e9c6510dc947461fe841aa39f1a7489451cd8cee427a8e5c405078947263de8f98a38f0ed410f435986b207028e2c7f90f75470e3539020a38317dc2ac4e6d80ba39b28dfc40b237b18547d851bb868207028dcc16f02a940ee019903aa36f063422951b5954230640c58b76a36719ec22251b185fa0cda8d7c3e11f3546b617f8154a35701ac05051a98c7e10da886d10d08a5469e30a8234a327183c11a517f828e00bc055877ea2af01b422e487180da21c2280ca270a0228aa8a1cd8b0bcd44de26a8436a2271ffc20750ff8d1e1142843c05d22fd41f6348826aa0c719dc35b503b89aa421a198c3310aad1f963f290be9fcb1a042224ec781a6008a736d1a30d360af43f248939f5a3f52444c60f1f61220e3bb80a6843717e410d47df89ca138c736410182021f7c13547e5903e1f9413548818d5209da43ec7af000d21d6357846090e31a84230486b839a450a2cbc6a50b2d21a6349911290cf091c81d46c18d823b1a432c05322fd217602b91148c830184320485b80ca44da428c42321fd213e0329156909b08f4831484b89f641f2109c203042508961028224845708141154251847a094210ac203042908461018210886710842194435884210d221dc4210875211e1bf8fe4845b08141164229840a08a2113c205044d09be11f826e84d308fc13444538846114a135c23f04d508e62038238889f108c22748098902464a3fac8090fe91f3e40487ce8f8b20243e247e990ba1fa2415c85d10b51ff642e882a8f0f1ff43c3479d8ffa1e723c2c8510f092076428881c8f4f21443d340af90e202ba414c8711051208e43888228fdf21f43f7479f91121e7a3c1c8890f05209e44488268d8b224c36247f991261fe23f8c8930fe1211643588748f47220c3d1477b91021dea362c8690d89191643386449073219432245d1909e17423fdc84b0ba11fe642285d08fd321342e8479f908e1742296c8390a590ebe3fd83ae8f071fe41d742838fd20a0a057c79f015d001e3c180068ef71dec00347858f0a001a3c3c787000d469632c86e6a3471a6c03284e508a14536103914ca3431a9c22d515b80be456a879c5b121e543d60fa90f4a23b019488e436d88ee0db219fc42b067d42ce12390b2849f19bc12750bf80ca42fa83dc20920f541a62169068a0eb182483a519f87f63fda830c07520c1411e03b90468f87081c3e1415584160552148c249052109de123827684eb091c13a44cf885a133a10cc2070431086e103821a8443081c1104261848a098212fc24504bd096e122825a84bb091412e4273848e09ca230c42b08c10c1e125830684b3091412c4235841208d211dc209047508ce10482329f770f6c7dd44458852111281bc075206d1636355858ca23701d488d5079880a41e280dc0792035414621490509cd7017c0328e6aa33b14bc2c7519b8336008a3c0c10300450ade0f4878085630ac41da82b6a333125c821519780da40828cac4810871464e01b8438a32301b48c7c6a720853f4e3409140859f10047e9427980d6091c85986a905960b3c13c47e58ffa1f9213cc279231b0d5c1e2518b813a46260058114a06f091c1b79036a30f091c1b186ad04e9160e3558582a20f0c240b144398842199c21c50e78846441a80ec0792039154e2a990e6a30b108421c426d847e09b2889c23f22b60b148895183823e021a13dc075048e0dbc13d5013848e404a8c0c02903ae0222883c56908a5212611f9106907f174441f887d1091404e1b09012a2ff1a4488a517d8166179a8bdc073204145e60958086a2ef1b242f351758d8e1b928b9c80d011145a60f79168a2e342d4041516f8d42119482150fd80ee43f229ec53d0bcd163621580770b1a11828b6c6a108bf10ac036845e8f5322043d4516b8036046a0f8c1f122d300f4051516788ca1ada8b2c60d0c71458e23286bea2c31a8c35b47f791261fdc1d750a18cf6428288ac23f222944be34f912ea2bf12d435f515d8cee02328adc69309d211428acc6590dfd455e1a1911ca2ab07c401e809ea2a710ac35084a308bd45461239012a29f078c0514561807a02722aec55d0baa158240dc4510f5704043d5881aa29b17ec10d514b8d72452632486fea25f44bc39d51478d3e3e1a8a2c6a3095a43a28a1c037028e10e40cc880b0f6722043d946418c8218fc1a1826ca28310a40238444863b0c9418e83c4868b08fc1a250fd8d4210ac24f90fca27f14cc2f3513d8caa195c011513b86b20f1289cc2b9022944de211834b21fe4474884d109103944d62158677008e125422246978b0e07021b6c0590d2d0da61b4836d0789218e44188630c8944ce350849521d144c625586bea25f192c35c512d8cee1ae21a2c6990689023636386e8811710241e2400181160004046512b884200b421c51298d8e1bfa893c69f0d71449633b911ea15f1ef43e4480da15e2032891c02d2209448633c911f8d461ae288ec23f0d3609b288dc6a320c144661238278a22f102c30a8770a22b0af41355113903a4424135469788461a5c2b38452a223102c887c615046d443680a8818a2171cec352906ea21321443f15107857e09aa882c4210ce210e22cbc6fb0cc516562ca85db0b2d40e603c9038a20716d4880c52f0b25)) (q (ReplayFast.packedGroup 6 0x3f5a3f9c7f310054e4e36685e6a723092412382d2a71f17ec05b85e6a71b17bc967538b835e06d401153898a5e16629c3c52f0b6615629c2c28b05b14e0e2f59332a703100c30981b7046d4dfe26084b90d4240829bec403034608ca9bdc613034a08d29bcc4ed26ef1e3c42053758c26069411b5373880606cc11953718a0e18049b7c5ef26ca20d4310536d8f8e188a9b5c5e10bba164a9b4c22b26cf1f1c30f535b8b6a4d6a9b2c3d7018a08529b1cf571c4a11b47b54e0588ce11fc70253618d92133a99bc5f125564cda16dc0730b310b5e16d83bb05ad4d7e0ba914ca6930f949a450738bd64b648395319a6321d7a9a6c73926994d761c68387192d08b6076822ca6b705d42ac535988121dca9abc5f91f854d561768bdca6a7182c2dc863484eb1ab413a5351817a08629a7c5ed20094c3617a83c4883317e41f08f9b07fe1ddc306930d08314d360d58374a56f16fc95b534b8c1a18da9a4c17304314ba60ab92e8a68f0fec7fa53458be21d7a9a1c32d0e514d0613883a0a67f1c640a6533da12e3eea99dc6f120dd45963bb9164a61703f49855003a0060c5295ac5f725694ce617b838306294cde37185f10ec14cd62f89072a667131426f53318c1a1dd2997c27121b94cb63c28838a6571b6c3af51e187f24782994c725062d4c9e1f380dd043205940b8808f21864bda992c50d0c354c8606d9320a6470a1420482d8a6430354011531f817a4aa298ec2fd06714c6e3c784f0a6331fa444748478e5a211a98bc6db098a4c563af93138ffa136a988c4c509b54c3e36d84daa61b07cc31b431785ee0f5418b530b87ea181c0cb872d045a0d44984c7f30f954c1e3428444a60b1aa413a52b78c1a4ada981c5f91f354be61f392f8a6031c942f8875ca5ff14cc0aa52fd84e24bee08482d2a5f317e495352f781ba086415982ad02e24bc297ac60901fa08b2979c2ad25e31a0c12f4317862e1fbc445875ca5df0f6c2fa86d30ebd4bb61ef92bea5d714bc2c852e98e3e0ce2973c0dd04314b9630585b90c6d4b8e26284f0a5c305ec19c52df80e2008a96ec5210c754b6e033811aa5b3223c415861aa5af183c7db52bb880e4aea96ac59f0c454b4e355845aa5a30f7c96252cf82be084a966cfad20094b2e19e92c9877e0aba963c3bb055d4b161ff877708354b0e21881570ab14b0683785f7256a0ffc306877122b3442c3529158a57f0fec20d4f758b463dd295ec18d06a14ad630592b4a577042c44452b98b7e4ade2fb8636a56b16c431b52b38d4609d2958c8290f814abe355845e8ffb1ff4447425b8d0e096a956c88b0f1a1d5a955c88d255320a426f52a781ba087a952c68125470ab4950c2890dc94a7e0258fe4829f01240a7529d8cfe1ca494dc6590dc93e961fc83931f494a663c784eca52f19f412d52958bf24032911c5f9043d436e03b845c90e3015c23b869b0112205c22944cb8cea488a1d7c1e321b50d2601f825c868f0a6425181ab01450a662518870852b014c09280828327075491087d3000102be11e84230f321e5c82787db2126424488e845108a60a6414a8349068e064c1d7877f099602ba7d9c06f1f654a4e34d826aa2d7488c09590b0829b053418341c580de45ac0e2414f829e0612948c02b025642c4934488191020b440db811aa51f04ac000528d8c1a1dc2945c073231d4a2634e9064a2e700b40ed917322094a1e80a9285805a10e22a4c0710a914a0e3cb87db10c94a063299158a4ff00a42419184a4fb1a24026825ca4f719cc189808324f31f4c12852518092494293bc67523cd49d63098fb0a4e7050c07352718cfa427a937c689009a47ea936c277059e4462935c83d0ae549a63349222a4cf02cc83452658d9e0a42931c02d0111460e013805323054986024833324351606195825e8aff16042bf85e6a4bf076c000525d8926450292dc67521220a4c86a52598cf6129c8a05257809a47f292ac4df10521fea929c673244548d633d923490931a5442452518cfa493e194825ea49b01e482a5249861e4922925c675086d48de3509236a49319cc12851378cea44da923c67d0d7149163498027025a138c855524385fa0dd2920c69504d548fe3d787e0a47b021c85a826aa47712bc35e5239895e1afa91bc49b067d1aee24d86baa46b125422252338d5e09da918c07123f948be013811f2457014c915522d8cfa447a915d15b102e0212914c77b0f420342847c1eb211d489e26a8c14a44b019c09980b12271488e018829b2121488601b921f861a094290ec061068609b290dc68704bd486617e840106e9485e2e98592a42b0f8c7f85213833e0552908c2bd17d9483e03481e90145483601f806b23f9482e33e825ca41317dc2ac92078bb618d2902c0390cea46141868789902a1e24128520380d20272900c48123ff19d4848900b230947f6351867d23f7446413b825f059e09728fcc68904bd47de35190e8a3eb010425480a084b300fc12c51f3808202828f8c06d094602828f7c06d22a547b602084ad014147ae1be83770686301a8f4c0670139479e01c9184a3cb1de42088774a3771f6c89c911d003646ea3f2c69b00ca0afc27187e4a3c700dc21a51398d3601943ed913904d5220616886a920691e060a5878121b5152616888808a7b152429e50e780c6439a8f0c3970829477e1fc8416a3bb) (q (ReplayFast.packedGroup 6 0x11cc013820b040e08343d18d8f048a416425d8daf16ba315c4db80230092094c6aa8ca902be021440684348f47377c02c8473004e08341049245010e45ac6eb87990c7e1e8c9e68d41274a046c1688d9c9bbf016423980270416083426a8daf20b2363c8b5863f09fa42aa6a6c3c11af64edc33b8d4d0d5e1ae26a6d3e90d4210ac10585d90bc608346a6824520b2008c0249417093e15626a6d3b727d23534363867707860edc6ef4d4d9a9a501c680916f8e12341a6a6d407250a4fa49db8d4d1a2e015c8b794152816021c3cb87db10924734692541b810e42d4424516f9a9a501c68f847f282a346a6a6d3e922de3532a0cc7091b5545c602b91711091505e83193b69a9b501c94293e9276e50548e680270856082c1069417048a008c0248d4d00ae021c3cc8797202a1f6c4248dc91b62355c26a91e29a9b505c106820b085609140118049004e36646ca8d4d09aa50643cc901523c5506600093d103ae357487e8d9aa82f009ca0b8d991b2a361c265900b226d505e0138057010e1e643cb904f0fb621246c884cb1b61505682a93e9888e501c1e083c304160edc1068d231a0a371c6ce80270256015c3848dd727d236bc82c82ad1b1e0a6c50c813f278645ac31f93a4a7d3015c095802709aa11fc04387990f2e40543ed84370c7e217413593e91a81504e09d8a1aa80f0f046bd93c9a76e0f0c1db8677280e0ab435c820d0416416489e804924724f22a08c69f0ee9503e68b8d9f1b2e342c69a540da0e23e829d4c2d52751502e013802d1a35224e4498854a8131a4c85554078dd64eda3eac7d501a122069db91cd11015016a02847708da36b2a02cda9090636eaa01c02b004e34529fcc677211922069db888127e20f046918d051b5e009c9fc8d8f099619d43eb8379280645ac8c180571a824ecc6ce540388ca11b48c78dbca7f31b1c34186e691030f044408d7a86db0164854836ca51f1d8c6ed48818d3a4edc1db83c3055a1a0c35c43c1a76e0f0c10583b7041a22041e0928f27da416415693f0a7db11948c793ed091a121423c93f4a7db33fc2358cfca51f4edc1e086c711020f0c10583b7041a377434090591bbf0ab43764ddd9bba12142458daa9bbb340423e8cfc9b4b4f446a943c1910211949db83c3076e4fb41568da5091a121423c83c11a42345468d8d1d00564a7c81f8d0f0a96377c6868d2700a649ec0e381c9251d0f061db83c10e0e36446e88db105364a7c6ab854b1bba0cf41898bd6a7db22046d2820d0416416424293438e0e36c281fc3c3077a0834104811b207e0cfa8edc79901052206105820d110233dc9f5934320b24fb4013812b27f2476c9fd8059010e1e6480a8707280310e46d853ff8e0e35fa8edd3f919ee22049f593ff07860ef410682090932476c82186af05aa046c09d53ff8e0e37429fec05300aa34fc8238d2ea7f71c1c6df53f9a6864edc9fbc68322e94fd66d693d31b514fb6106820b20b2348468d870727da34929f7d0a91ad14fb601693d327da4fbc68e5343a7d633dc44093b707860edc15687072686348468a8d2500564f4c68e93ed27de4fce68d93f18d0202329f7c059010e1e649f2d01508714d0e38393eb19ee22049a193e500b24a446b55343a6864f4c6bf5343a68636329f6c11d200e377a9f5c70f1ae94fa615c93a8a7c34f846af53e78e0e37229f2c5e50bbe17642f1914325221c1c02b80531b7e365c2a48d3aa6874a44383805700a637446cd93b31a7d4a3e9f08d10a50b04c40958d1ea3b7401c24c8a231bbf04940958d0c9b8705148034da58e0e341a685c0ab0242342627491da99f7017c40d48819102166c9db83c304160edc106874f0e921d0c67d9059055a1baa67dc5d90bc636946d98dc31b6922062cd93b708621d3c3a48743110217642f18cfb1a12342c6e1c67f0e2e4d0c2ac48818e8600b4947928510161f6c849870727ca4f9c4408dc300b235a42d380889103220435386ab1bbd4f9e02b826b05d2021a9f2d28f0e0e1d0c346868f0d2222046e1cdbf1b821d8c6e1528fa50e1e626a2cd470ec635126b4c05908a522062cd85df0bc608348108d691b42164c6ef8d291102460c6a24d6988c635a43b18d25251e359a6b4cd69251e34aa85bc6c7216d4a3e0e8928ea7c7194437453e1841608242c281bca7bf1a042528444a7bb44b49db53db80b24f660ed8088a27b082c106913ca47719dc91d53d78cf612ac8b053c1a782093a9eac12f09aa28d29dbd3b71af94f4e24c918ea7a301540e48082a79f010401e8558a79b02ac09080d0a79735cc2358d7aa79317642f18558a76f4edc68953c780b20834104811b05a2345c34d93a4a78b1c2c6bd53c388ca122c9458dbca7831f5c1bc928ea77f4efc6dc84891b754efe23984771b894ef634e90eaa77710dc9dcc80d010d4ede14f83b707860acc9dac6db17bd4ece106820905a2046a3f6d04f0fd94ec61b090faa75f180c9b453ad8236414a9d5d3ab05820af46cf53ab8bca177c2ec85e31a6a0afc82953a9841a082408d53a79b2a0af469c53a1841608349d053a5841a082408d90070572047491e53a3a16a021a9d0c25d048a1934011539f87e2103a9cec20b041a25ac4b78022a737082c10689371272008a9ccc137200d4e5e0c58226a4df1abc03c926ea72b033c10a4fd78d0219fc2ab48038bda) (ReplayFast.packedGroup 6 0x261e2728bf09307082450485e50786177c1de85d90bc60b645138a1b01fa34f482993ab09c601e469d487d90fa058a4abc6a7225122060e8856910e110d61e08d13024204ac698806719ed0f069db83c1086a227c440494f807219d462b84ca9193253c464846b090236ea4a7cda91b5e11d46d648c9919236f248bc64d0c9e008a44fc681008212a42224881886a0f041e183b7110209141568937113e0a6c9cc82471a2e0ef49c88d0d057a24ea44fc20711e2091468a80cf129d22061db83c30782245c01f82ad004a227c440843512ae344c6b8829b24d21f5c40991951af212c45ee93cb231e4ffa4abc03f1ad5245e106820b0046245c9db494ba79635c248bc65b0c9a1b92464c4691b9d227e6bd8881a79210d2382c4b30d7d10d69db8705130610d48e68dc6886b0f0421a8247130e260c6d58d1f0e0a082c10686b10a9234f40908881007e008c2158db908d610ac1058209122e227c4a5809b096e23242d981bd12ae062c6b14881930610d438283c1048e261c9db86c70bb20f0c1db85e3055a22049cd803d0dd219fc2af4c57a01610da4e3c47108fa36a24c1c70f276e10d41e08247130e1c148e68549130604bc1e1820b076e08346d784d5138e10ac011803f055a363c14d8bde938f35044c38daf041608346de846709ca272c6738a67012e008a4c1c705276e1c3c8e68d228fbf1c1c69247058fbe1c146e487071b8d1c161e08435048e261c105820d0e0a00fc01189531ae213546894705878210d43ef8705048e261c9db83c3076e0ab44c189c70d5e353462b93d5012e410a62bd4191b61271e5f08ddf138e13549ea809718ae119c23e8dbc938f36a42718db09307082c1068bd700451c1614989830e0a22024c1c03f27411c164c18d230e0a34924c1c29b0e123642440cd1f05363a9a3efc4350d464f7221ac4351b8610d43ef83b70786220415683c1138e33d440d898299eb125c94549c7878235d444083b707860ab482c8d131ae235ec23e90a8903717942ef85d90bc6347414d9142886b0edc1e18881055a35d41e093b7077a0b4c40d84352756473c27c829b11f649a43eb8813130640ec9d3498380824e6a47dcd41057a367227ccd87057a34ca21ac81b077a0f0c16983b711020ab4103843512be23ec0678982886b35d440d812f077a0f0c16987df0782082c106843509f2008a4c3c20b041a10a4020802290370ef41e182d30fbe35d41e08d1d1a2e343409482bd0856082c10684f91276008a27cca1b012e2fc45f684f917dd1f7e6ba83c3077a45bc16987df1a2e343427282bd17e11f7e1de83c322de0b4c67a83b711020ab46ba83c10fbe489c8d484d5130e206c14d8c57012e4f5240dc12f1b0e39ac699869b09ca02ac15e881a930f082c1068023273a261c4e35227877a0f0c169820b041a010489e80230cba24ec37f93aa930f0a6c2728d328fbf082c10684672352010489e80230cba1bfc9d5895f130e0a6c3ef51a99b1234e46ca829b09ca0af4619516f876e0f0c44082ad1aea0f046898dc320b245bc854847108ce36ba854c12f040e42a48d492271ae146a604b89f9144a033c50c516f808242a66b5829b273541669db83b707862204156915c9b870f0c1de93a89a9b1c3c6914cf5876e0f0c44082ad276e2f5e326865b0dd122066ba83c11a2608341058245007e008c82c8d7109aa254a21ac42b1ae50f061e183bd041a0824a038d4d086a34046dc9285110237241e082d51b32046c15f813f1a7a13a452147a3861e2f5a1e0d407078235343d186a311020f0c1de82771b860b6260ac69b215510d621a8c15215213f467a4ddf9bbe3472854c20b041a500c82c940a99eb30546a68cf51a3a11cca039285276e0f043d1867721561a4c8ba8d2499eb0f04a038d4d0f4610d426a8cf5276e1c248e68db099eb30540139407250a10d41e08d4d0f464edc1e1820b076e083482c82ad22ba1c242858d911b7e0164855863f22d5305621a83c1280e35343d193b70786082c1db820d19ea135467e9059055a45748b74435a76e0f04a038d4d0f4610d48e6916e886b4edc1e094071a9a1e8c33b843508ca11cc384908d1b7d10d6a039285078235343d18435182a34726efc4e31a49305602c820b041a305468a90592816346c0438799202a10dc384863f1a4a42ac27293c71a1930569db83c3076e0934156870922ba349221ac435182a0edc1e1824d055a2f7a60ad407078235343d193b70bca0f0c1db85df0bb2178c60a82ad22864914a0a4c15886a501c6a68ddf041a082c82c8245040e2f7c60a8b1112a612e4011804904a635445fd815f0b822a8a6efd407004e4a1402c90a9280e4a141e08d4d0f464edc02c820d041641640138ddf224a4eb485f8451235236529d6c4e309ca47342f283c30bbe0ef42ec85e3041a082416a93ac9bbf01649dc44359bbe1e6414d8293004e501c9db83c11a9a1e8c9f49245086a50568ae8d90886b491414980270416083482c915d086a36c29f4c29b041608346c59059086a36a26efc29b0526501c94283c11a9a1e8c6ef805900ae01546cb8d8b1ac24e8488d80491b4e35440ea80009bbf009ca039285010d1e8e105820d1a4634146e38dbd004e4a1423980591bbe1e8c14d8d8f20b236bc6aac4350f32021a21ad01508691e8e6918d051b8e36f49428ddf00b2)))) (q (q (ReplayFast.packedGroup 6 0x3a9c6c48d4b27be15546c98d8c868b081c10683450872047407144398e1e0d143d48059010e1e6482790151afa1b1c103820d01d20a4c155884d0872362434086e48f5335f4103820d1b72431c09a80e91a760a4c15580531b16021c3e9884c868b35f43638345008a010c004829301b61ea4827884d1ad51ea63d4820b04121e6440c8087011204940e38d730d1e114c2b19007037a34b40e48d2e8f530834104805900ae014c6cb8d3b05a204421a2c0450086011c103820901ce04741a28799010e000402c805700aa071c6d48d511b16365c6b0866703264ec46d343459afa413c9f28d4f1b1219a412886e9062619fc6d940ff80f603fc08e85e50bbe17642f181250e0e414c8638009200d03fe03d834527f635f4103820d00b2021c3cc9015209e1c1c3d480ff109a1f7e14980e88f53011ca00436d85563a9a1a2cd7d004a00ac38380ff840e083407f8d90832304d480340ff855603a203dc3c100f601c407f941f078201ec03880ff1afa50740c8834506da009c3ef436d8782014421a80870f2e1f6c83e82bf0782014421a80870f320f0c1de807105aa01bc004807d1afa08248548117028a4f7c9438db0868b0f0402884351a4636746eb8027283506461e0800927e20644a138dbc832311e40c840ffa83a0f040048d7d068a03fc9f88daf032236f207fc07b1afa1b1c1e0806f00e25074028843506da03fc68e8d971ac2009c04387970fb641f487b82b92786370207fc43507820144a0e807b00e201bc6be86c7068a0db400487a901fe1d8c69547a9804e021c3cc87970fb6424c6ac868f1afa1b1c42890e70f5241f415c93c31baa4a1c9ef8db48f5336843b18da286db36f46918d9d1aca009c34d885b010e37643cb93a727850d166be86c7078201ec0378071283a0d141b687a91b7a36746b2885b278637623d4d41d00f60d141e0806f00a210d43d487e306f22074043940b004e00a468e8d111a1e153434790e71a411ea6a0e807b068a0db46be86c7078201bc03893c30f52365c6b090f71b811ea61e0807b00de01c43878d991ac6216c6e5436d878201c402882b906da36f46cb87a920f90db61e08051086a0db46918d9d004e1a6c91e436d8782014421a870f06d91ea61e08051086a1f8c1bc8087004e344a1b6cd1f1b32009c9d1907c868b46a46e384791b7103fe6918d111a2e34a423c885a80f7507407f807b1b7a35f4341917527f50646232848520a236a203dcd7d01fe1a0ca0e83c100a2002421a819108f21a3c03d8075068a009c04390ab0f321e5c80a90930f520db43838d4286db01d469786f10e1e0db23d4c3c100ea35f434184e509d20db48ba8d6686db1a3c0288d7d0d06214487384390f520db48ba8dd08f5337246e587631b990db60048d7d27be36c46da87631b6d0d1634784791afa343468891830f321e5c80a909308a2439c2728d211a3e4f7ca0584391a3501ee3478479078201440048d7d07860ef4169807b2816009c6868d1710ca21a473687e31a4a347c40e86c727be114c9e18d210ace34a203dc07d078201ec347847900a210d42f285df0bb2178c10480870f2e1f6c84984530ac61ea469a8849223a414c1a081bf1a8a021c3cb87db06da0d1469f81ed1a6d1ea623c83c100a210d404387970fb611e46be908722ea503a0c8c3c100a2002421a8d7d1a4635040139427010e1e5c3ed81911aca01d46ce877b8d3621720c8cd7d1a82348c1e08009284e342c6eb843500a2009c0438797212621449478dd881ff50741e08051086a35f41e183bd041242e4a0193f1010e1e643cb904f2126206c211941305720b4c13882d900ea03fc6c78d231a82359411e916b053602ac3bf863f16de064422940ff884610d41e080512806021c3cb87a9212642e43478453275a34cc68a8d5b015603fc0c8819712861dea9d6c435078201443348d7d25224eb49f9481b9b7a206c4268d8aa7e342e41e0800927e211e4a13cdaf08e6371a9f8cdbd090a36a49f893fa9b5f11e423b846d1b9e4f7c6d754259a66456c6c8542389d242aaa09c07d086a504c85c843500fa04ec1718a18a843124c7f2541f9b3a1c1c6cf53a19a7a358c68f8d992306009c05582bd2741460e8c18d12a83b0f041de8073078601e4169843500fa50749d59412a03f407c3af541d877a0f0403983c300f20b4c4ab8d7ca833366415e8d3ca82f44b433b91d2a7bb01149ee541580ee163a6c9c7491b25501e33b91cd27ff449c3ba413d808604f29f4c1e301394f7634182ab04b94f5680393cb82660f029e4c00900760f0248bc20b041a245a9e3c20b041a196c32e8022a7871a9437f53b9895a1afa9dbc80d230116063438580a74f0ae49d353ad80b200b404393a98f3240548c253a78fb609aa9d0c6430f2d4e7615e81cf06860a5485a8268a7370f0c1db8207041a038c0738045055d4e6609c928580760282922c20b041a091c03c8022a46719d401c90b1a1624242080c2c50d2a139c0804643847e1ea43ed826b04d203fc321818f0ef5489e89e9042a35311cc9e151958012046a8b7c0710235450e6e488491b3142a66df8d671b3e22046e850598bea0f6c3af503ba0ea402e7d5840e9cd712142468dac9bbf305c5f680fd16ed361e62b84e709ca36fa6a6c079246533d62fa875e98af17942ef85d90bc634f482984e31a75) (ReplayFast.packedGroup 6 0x17943c48d9d048e008c9ea885d1a811e262f28e6d27aa35022f2c06b00ce36747368d408bb301ec67b4313a20a0c4c3c443459aea35cc2728d3084a301ec35f84b5095612bc2ec83450d3a094227cc435143510e609c90c686db00e433a9090868b33fc6808d0719fa33e423387e480f735f421c807b068a1a8c3cd43459afa01ec21c846527f235f427c8439068a01ec3ef88510bca0afc1b648519b2e11b42398d9527be36623efd40510a24efa1b6cd7d09f210e41a285e507860ef416a846500fa1f7c1b68fd30a9a0f0421a805110ca04fc03789430fc60de443480270052343a4a1c849228611cc6cb486990d211cc6a893d11ac121a66d28d6290cb082408b8a431b0e315c2748db88fbf48e403d46bba18e10d22f2cdbf08da11cc23b8db11b924f7c6e844399afa01ec33b84390bca1a8435d4439887217962f28d728873219427c807b1afa10ac922913510d21f7c803811d087235c4215820d0416008c122820701d20a4c9198d6a8fbf10ac27c92450fbe015c0298d348fbf0ef421584f9248a0f0c169820d041621a40118245278e219403d8d7d226a1a8437f87de90d3219403d8d7d226a10ac27c924507860ef4028807305a621a49ee87de90d31a8489447df9a161f7c3848dab228600b49d147df840e08346c88db10fbe48ca432c86909f217941e0843510ca01446be807b0cee01f468e8027010e1e5c3ed894300e2365c42491751b7d250e21a83c3077a34ec09f91cd1b7e361c16c91d490d30f0403d807d00e604fc1e084351afa47344c1486580a200646dc924500ee01cc9d045e580f621942f280270052343ca05854d1a42500c9288d190aaa1d3469348658bca00ac6b593dd1af9179602c84f900f635f4103820d10d2250c2f28851218e04d4074811d05260aac0438797212650949198d3922b636c22f2c94300f6176402c83c3077a082416a85e5022e047404387970fb621922f2cd15088e342c8558c571b0e17946cc4d0b8262342a4a1cd7d239a01ea434cd7d00f647344a18059086a021c3cb87db1afa01ec33b8869223e3442434c059086a021c3cb90930fb60f04038806f10d234542298d1709c621246cc8d5d095e15a46cd4d17878201c410483c3077a0b5408b806f088e01f485484af02893456349869b1b3d250e6be807b27f2016421a80870f2e1f6c33b894322c23446223940f27564a4a4a1c059086a021c3cb87db078201c44324869982a42ac3498d9e90cb35fc4248d6c90bb13944aa4851894e3f923cdc67722cd06460c881d50f361f5a27cc07b0bb213e23d4c4e328111766351825089f313e41a28d7d00f619dc8ba80090782011c6ca8d9708da00946cf8dc30d2634d4092942289f30d1400483c1008e01ec6be826300ae13e4a0291cd1b864eac2ec87970fb62124135869b1b7d176600483c1008600940438089024a21a40eb8d3e89f30d146be807b0cee176427c917504c600940048dc30bca34ec69e87e51a85179602b8263024a021c3cb87db212621248a191a31b7d13e600483c10cee12bc27c45d980120f04023867708ca0db427cd23b0ca21ba406d852086db0db4236847f1b710db66d484731b550d1603d86a104a344b46be41938cea064a0c8c675244103fe35086770d7501ee03e8d7d0786081c1de807b01fe11947e98d7b08f212146ee8e6b1b5206440048025008601149f68d4f1b1236c481f82d90cd234e4029812505822c1c1a2808322e21e643cb8d95209e1ecc35788752036094482385630682056c0cc8d5e868b071c0e493e0832310ac6be8207041a491486380e91b2a04d414982ab0d2234e46c4885d005628fc42640ff9af601ec6be8207041a03fc3878191004a00b4015834501d221941b641918e1e03fc03d8d7d09f217642f281910bb235f42158447248a4ecc0238043008a34e46d58d4f1b12014c09293f5010e075c3cc927b209e21446d945e580f603fc27c842b0bca491402393428bcb01ec07f870f09f217646be85e510ca4f9a2f2cd950f52015c69c81250bca021a432c68124b917969d589428bb335f4004805100f201cc8638865023a50840438d95250634e227cc0ff00f635f41e18207077a08342f285d90012014403982d312ae431c074811d05260aac043923309f2250a432c8651b3117662f2870f01fe01ec6be85d9032306446cc80571a2106461e183bd12ae06441694d118d223442432cd3d024a4e8c4324d119afa0f0c1de8957274a0b4a2ecc5e50e1e01ec3d493ab0bb2014c4a18d0d824a021a4a1c7970fb641f4a0f45e58e1e03fc03d85e5128601e409285d8928710ac922804500f24ecc4a14d0b824a34f24a1c11d040e039c149812523fe34ca434c1251a59179603d80ff08564914022804300f235f42f28d4b0e0e355c9d98d2d00a648cc40dc2930dd5179607f842b248a01ec02280790e1e01f410385e50f32405482791051012206c9d988691d4e2134149927290d335f49e98d8d1ba62146426867f0526023240dc07907860ef43d482d91a991ea607685d88bcb1abc03c80870002014c0eb85e52766176638385d88bcb014c9fe8d3c8bb317942ef85d90bc6414c0c88dc88873015c6b64345a7ba362207fc07b00fa35f407f8345004a00b40158029087213dc103820d01d20aac6c48d4b1fa6153425f44399afa081c10680e90556)) (q (ReplayFast.packedGroup 6 0x375e857878890bb10141ca82fd034621741ba86ad1bad485620486fd05aa1ab46b64dd5881618546ea4e3981e238e2908c6f10e5635b2900c1ed046d47fe1f88d8aa3af115c2ca51d582f60bfc8b351bd849636fa8dacd5118413f061f1840726923f0406b80df0ba608e48a18022a353136479151a38ebe3ff43cd519b9f5a1ef42fa879b0ebe02f43699214a2e33eb43de83e30bea261c3cd875f077e02f48b8519785120f128c1c1a1233545fe03380a0a2e31b4c159516d881603b48de516783364bfa876c5b50a5e43b28b0c3f7045545267d6875ea287082c17f8fcaa26f17d41ed9115042537260878dc8a26b1de488b4d63a66a1ff46b14d5d81de0fdc6ae4dd790ba068c6eb8276a22b3ff47dd510da69243de7d880b11b41439603a8276a1af18547db50c79f6202d46d050b982d605f401150a9818e20a46b0507d87220e1c56b5053870e30227ecc3f10722402c4324e7b867649f42ae4e6b87ca435a6efc3911551358e2f886e31ac537769c582369bb31b1c1574dd780e2469a6eac86700e246f26e9c647229137460c681de9b9b02f43cd4db5877e0ed41e18db49b972bb40cb8a949b9304340114cd182ce008a0a9c23702a6070238ecad719a2062c5db430186021c726e1c6dd18c137067888f150e023c2a5b3c5f10bea2d9a6dfc2ff004536f61f18fcb1fe60c043314dbb9f5208aa6b2c7371ac936e61758be49b6f0b546d782d89b6b3fcc8eb83c49b670fc41f68bb69b6301148724daf80e244626d6c3c506360ab26d5c301078936a632586470e75369e1e28ff30512198a6bfc3e31afd36966108789162d368e80590769b4308dc7d8806f0229367e00d81c09b3b0b945fa4c8585d232126cdd3c3222d36662918ef69b2f019c8d34d9585e2304a6c9c6db1e2136462609197096d363e03582729b1b02d41484d8b81e218241154d89a22e4f0c0754d8784a60ac26bfc2af1af70c6c1e24d6d8c2a102c3ba4d6b830208826b3c6fd0cc535963998662938f17ec4e34d638192358627f93329abf055c38f855c9abb181c1154d5b87e208aa6acc1890449355e20183c49a230f946884d53832e181c1144d518db64d126a7c5f526c9352e1428fa29a8b3f542fa8ffd26c9350e36e8f109a830f947cd4d3f92aa4c9a69ec03524f50d5623583549a77015c9ce4d39840e4e3a401c3cf100534de02b93d89a6b11dc9ed4d3380724802698c405269934be297935a9a5b13ec9c14d2b8c0e4e5a694c02927a1349e1e992ce9a4b00c489b4d23807247fa690c03723090d660a883589a3f017488a452d884e14b2141c24105051df6120877c99f30f5c67c479b87b61e6a250c06d0941347601c924a9a3701949494d198906448a68bc03722090ebe03483ae9a2b0f9c9534d118bf63f622c1c42b0b05343e1fe88888473082411c4d0b87c20872130c68304c1341e215924490eb01e443a4cff87fa4dd267ec5eb0a1a188267cc5f3272933de2f783d30b56187c41a938c98af41447e982ac938f3e6c10f80b1204d26e60bf8220930f0f6c2fa87bd1f5a084c9748fba9307183473d47898be61e224aac0dd2691250e301859f032e15dc31285c926cd23ee3bc80ea919317fc2f7861e883f107c114487d87ca0872434c0ab005e21f2432c607031608a242ec1a308060dc2428c2d505b202c496f47df87c64b2419b479b8bea08523c4c0c70429098602282ab04c10d56016866706aa1aee9d4808886ab1a3c01686670b4e44348c2435386aa0eac1a945e5a6f215d227cc05720f9128624e93988873405493b4345895a45b2128c0690296078c0e0410180de046a03dc07b19ee12840808067279504061288d7d068a10e403684f9077a0f0c6be8251068a10e403582d300da04046dd8d3f1b5a366c44f82bd130e3712080cd7d04a212841a2843900d601a4036811d0202227c2ec41018bbe178c1288591077a0f0c16984651afa17947e981011b7250646b1856917e5040602884651afa11bc2438d3b1a3a365c6de80ab27f204046df443988ca4f241e0913d08723f4c82185e58bca36ec6dc847b1b5117962f28dad08de36aa2f2c46908ce37122eccd7109f335e42348d72868b12849e4825109f20f0421c93c9041608342ec802308560d144aa45d9877a091c9c8893b1ada0af469844f98786177c1de85e3041201b4048806b00d2023c169859117da46d42f244a1a792128486383c0894312849e482510bbe178c036806b0126019c03485910d760ef41e182d30412286c4f18a091452062c2f244a184a212841e08435077a01ac1e1806705a6286c27c806d1afa23ec2ec8a228bcb357415e8d2e8bb3232444f941908e2121c6dd44f9894235f49fc83c100ce0ef403583c305a64eac27c44a1a792431a189c67500720c4a128c5d904a201b425093c9244d094603d8cf70f1217946be93c904a21e6c1e08fd30fbe35cc6ba885109ca4f546984851841608344dc89bd00451f7e4e38db908d636aa3cdc2510f121e6c3878db88f37019c69885e50f1209441de806b0786019c169806900a208246ef84231afa11ac2388dab1b32358c7e9823f210e153468f87dd22fe354a128d3c90bca09446be83c3077a227c21c83c100d6019c169879b00ce34c23cdc06b129648446b6478984a235ea2f2c2510416083423285d909624f249f58dbd1b8e) (q (ReplayFast.packedGroup 6 0x35ea8e5c2fd239552c60fc832903fd52be54e8387153d2a862d585a9154152b66f08e3f025637ca6f0c12f02623782a55c3bf076a0cf2a54c2ff02ce0552a4bc1a50b7616429d1c06f00e24e8aa47d48f292d36fe7f98dbf07893ad616082bd1d69527630187f8a92f2faca4e8bdaa91f525ca4754a78c0608aaa52c60307e2528e31087c7045552863019072a93f180c113549d85c22882a4dc59f15714da630183f126d152664158622a91f523c50d549785d60b945ea54958b561d52a49c5ff0ae5367e0098d9ea9231b8c99bc3d9266d523e16f8a18a91b17ec68a5403a8064012a45c209280208eaa44c2b300924bc2a2ec0750b2150861cb80a699eb0f6c3de8fad0f3633d405e945c9b4b17d4a108fd48c7b18f46ca4357878a0d5c169463d8c7a3692a43d33f0789372e0ba82208e3b372c38e463d87c218f2a42c6fd0e75520e3948647209934be2fd8d2e832300b40c847d381121f4c84854818bf6087aa3fc06f037950061b583c49b9750046e5547381be05c410c436b86d651ca9f3c06727ce044a9f5c00b27d551f60f48236a8f7002c0048112a8f300fc04e54779b924f0aa3ac61126b151ce0a88719060d0d461fa8350a8e3080c1028b029bbb184c6ee53df83124f7aa37c6bf1e1526e62fd83e701be26e2a36c6132201099e13382288eb71b743ad546b879e1d7a3adc7250eb551a625891548ec30f543b054679f5a3542a32cf8b253a3e326e1c6db1b851fcea1487f306a50d3e17b83ed28521fcc1a74dd79bae362aa22c3d328894fde9fb82aca8c71ad477642a18542148c72e54618036005408a545f8c921ca2a2ec6d3056137462d38dd0a8b71ce4881542587b65092a2ccffb10011c6e38d8537060d511ea2c9447194d51661c683831985394624e809e9c5338f40978ebc9bcb38a409781311bc938a6728812b1c51515e00d80e2a8ab02d4159545387aa3542a28c38b274a349aa27c4c509fe13c27e4c5f51f9151360788d2aa89717cc6b0524b880a492aa24c6f909e1511e1c38c9ca77f100c9df53df87ea1fc47d4834d044a098c07682d28f7f4f7c3df54459ff22004a21c38d081d1e9e1ed87a6a88314cc2988306a4cb0b34932487b91160e3c43d543f81d6445c7ce93c2a87b056c0b087868f2b1e54442543b84e20b4a854d0a9111950e61428ff1055e50de02294358cfa097aa19c03f04bd50c633c86b90ca61ca2a17c67d05613f26a108fe68f4f1ef47d68fc906223eea141c7a7050550b63518daea8572004a14c3ed081d3fee1ed85f50f7a3eb47fd5427807a0612a12d39d1ffa35426a9c3f51aa54ec639293b0a613191c3944ffb8f363fec3af51f9809a47e21a8c1970c0e0d449848228a8470fec20b5421911e1e44693541f801a005404e541d85660abca0dc0452435506624e8590a82701140218334a8231a0425e4d678df6359a964d40b25920392a07c2d905aa01c4862540b80260024072540986ca35b29f8d3db007e0cd2803d00727e150163758f10a80717242bb5401831a06245e953ff82ae088243fc6590ca21cea3fac7f510fd1ab6356873aa7fb092412382d4a7f718443ba53db866a4f6c12e41b3836606b401153f9a7da4fd603a82d2a7e70fd46c553f185de2f929f6c2d905a61aa488c53eb801204529f3c00b0139499605a9264a57b1cb495e53e58a6e179a9f0c7cb27bf1ee40ef49cf939e274c01153db866a1a1c19c53d988060dca6abc2fd1aad099e3e587b903b90996133826526594f5603781baa7a7184c11d53d18c0a405c41d84f10b9e15da9e5cfc51f754f262698d1ca78f0ff47d853bf8c2606dc11d53b385fa34c29d8d1151a9d4eb61fe8ff4a757174c2ac53a98d3a50429d2c7e7081d107e303841ea0fb41f4609532f80ce01ac1694ddf834e4cba6cecddf182532166ce8c84a72b4b1c20b528f87c6094c94752cf87c6094c9675007a00e10249ca539d87b61e229cac2f1200e0ffc642519b87b63f22803cd9523364e948038247273a0a141f1939527521954354914310a20ab41948218a7534e941c99007023a36bc936d11900d6148c1508df3024a39728cdd39d24da4e941c9919aa4db4e748038209050a4854167926d1b5e01d48d353a788d63862803d3a507260e649d3939d050a0b4c800811d200e01bc08e8b7f18122aa461281890a12148c747519b96fe302458b8c2507ea0f6c6c5919b0f91401e14283e30226401c862801d055a09546de53a7a73a0a14169810d021e08241f191431fe6256c6d2939500454e968cf939ca7470bf41b84da59b4a2c5a6cbc0691b2d4e8628884dea3470f6c2fa91a2a73b0ba45fa5397846e01bc7d8539587c605f406f8218a71f02749bc803d04314e0e15f8f12a6f300ec04e535b80d206ea9a6d09f27fd4d161df82aca68700ec04f411180ce02840058110a40743ec90151b59df63bf43808ef89b4b0f6c1078da51ffa46d2993c32107894ba626184dea317019c8c552df80d207028b8c3db22e14b3e01d82ac8fbf09543ef52c9801a0702953c2d905a61aa4949c06b223136f62048dbc9f97101c7e5528f81be0ab26b5c5fb1ad54a1e2f884d70ebd4a0e13a901b04e601d42ca527b87da0e1420752738ef23b2a92ec3cf0eb9492e39c8774a48b0f1430a90c6a47705ec19d52278dfa419a6dec6fd0df636f2910c6b50ead) (ReplayFast.packedGroup 6 0x21b431189db09d21c44336843aaa973eb47dd867108753b9632d864d09b21b94782494b80320044a9b476591ca525c232842b0032004476f8485090237c476e87652a6e3aea3b2c8e50856525c76f8ee909023b74214894b085a3b9429d87450eca3b9a772c8e50856525c76f874b1dc954864729521085610a4aa58ecd08e23b4aaa5c46708fa3b7aa90d49711c953a621584291db2119c774549788ca195432686b6a74f12149d35481871a4e7a7fecffd23354c5ea748cf88f070904121878293af0fdca9049d38bea4c4c82c49bd90de1c424a9d54d1aea556c77b48e5937a23942de948091cb256c4a9931711ca21543de8fad0f36136482c48e593a626f42fa86230c4217f430185ff0c0210ac217892f13ae16ac472531793a64a1c98b954b12a52396a4b88e4aa970f6c2fa95251aa21b6c2e69312a50f4a1caa584290c5618c46b88fdea62f274c98b554f82ae466a98bc9db07b617d401080190022007498b89cea50f10a476749d3937a553c94389c12ab2274aaadc62f0c523f7aaacd557111e1e443cd84d70cb6193421486e51da9555e1ed8d50aaab0f7420d554f937a555c94389c113a54a1e2de9534933b10a42159286917b22f4803899caa6b10ac27b8429250f12dc4e5c6550c9a1ae24e2c3db0f7a3eb4943879a9383141428689ca937b55544e289c10bea54d442a954f0c4226de4db84fb1379555e26a84d323453ff67fe9058aaab2704a40c429085e17dca4085592aa71c7c0ab9136a90310a42179480938326dc4e083db0cb6193437286db2a4a35f44e295510c5e3c42aa8c60d1fbd2706aa989c10b625542aa9c605137955363198d852a9955464e2954f8c0226f2aa6c6270c5a3f7aaa5c4291db154d67d687bd08523eec6af919aa31b199c242953522551f4e33787d286bb0d748c655498d8e1b2c16c53e38c8e4f8a8b4c06b22d1551e02a9546a36f1f6c84991b704d942c602c802b2161551e01581cf011154be02b9179101a54ba9d5c52f27564baaaa2c3d90dba17b43af55438cfe438a4a7c4d5129d54be336952eaa7f54fc77c8eeb08e23b72746d5431d1a15ac77355438ad2159c74c55418ab24c1c2ad4ce78a1a1414673553faa7e3bb423a8edaaa7f121c2378edeaa7b17dc31a553b8d6a306aa9cc8551f413f8e1ed8fe320b154de0fa80a2a7d301a49f45535901a20fa91ec12b00ae48f287fc05f09ca43faa97c0332a5d09461a0856304a154ce02c802903aa0222927c049249d0cce40b844e84c30ccc13055318cce1214895412da1ee52b2013c027025a021aa97c4d9086d498e2429262aa5b161486d4a3f8d36347c51f836caa570a7484855298c5a15faa93c6851f5d549628686db203d548e1f0821886430c840a6413d807a04f2a90c51901de5472a8fc3d90dba407aa8ec6030bda528aa8dc603203d54661ef8ffaaa2f03c428394a4aa2b0e1ca1455138c1e0ff411b5511805a19b48c247d3853a1f4aa0dc32b2835453e034803d229d45e60139178aa1f00ac043483f80ae021a2bec83f0af942f634d90bc90c31a4c43054dfa5761bfaa40c5f70aad4a161f0948081c30384942441787ba537c20b4f8d9d4e3e341878f3aaa1b01ac13b539587be4e52a85c5ab0c4537761fe8ddca2ef06241fa94b29f5f17dc2d88fae9faf3f5c8bb86e4a15f466c8578228a5c30bf41ca92e0aa13425c92e5507880e18548df823703363722a82c40f20e2188a3b7c4090edd540e350845aaa031afc77654ff8e0e1d52a21c3c9288553f62ff859f0c3d53ee1e98212a9f301c482e435580b20d5281fd28b207d34d60158d34a2cf05a48b34b678bda2d9a9c6c3d327194ff61e1807b0da60edc15940af80ca02ba8ddc06f2375496e01c925a90a34ff4428464380b6190a98cc3cf26314bde1f392f6a3d7061c8f5478180de1e02435c42110d5250e3968942a03f17b480f54eb879a53aaa7bc85511911f7e33c87de88c316142304e119c2211f4715549b8b56526aa7ac5ab150953ce1ec875ca9e30f5c10a54b784a652da8a4c3cf229153be009800901d153b667c8c42a9d74e9410a521382ce484aa74cffd266921961f88864a9cf1ef43cd80bd07c60acc1df89869f4f261c3cd83bf1f4d42661f89098a9cb4cd45184a45948a28328b0c0ef22c1118603b846081c3004c00480e0a9c752d431054c18c061eec3de8fa910aa08ac09486208da353046f381311cb90a3e14786d0a9a3533c70894d11c5553862f085d70ab5537e1dc83b1066d534e12294d2a9bb0f7486054db877e0bf46db4d6b87ca35aa17fc53305fd3d562428f549aaf08246ab54d9a1723e6aa6bc98710a953561e68214a99f533c7ae846d1ee1534e12482aea9a311ac70d54cf88f212147a654cd8da601ea909c5372425532e99a8a0aa99319e433e83369bc7378c0978e06a98f0f3c9cf54c5818e2bc2113c6030f26089aa61cb8719f22be28dcc2fd06e310141b842ff85fe46e2909c2ff24254d9e3019367044d291651d8d531489151e8288546a98304940948df2a97f05ec0fc45478ab20ccc2ab453b8a8e14ea2c6cd6d0816163411b4da787c6369a8d4d1a91e6d33460218cd0a97b1ef467c4f699ed23df423c8e22a97710143ba52cb87c64b2aa5cc37d081d52de0bb804ea96b1f1c11454b38c064d9c1144d7b8192031457e43238646))))) (q (q (q (ReplayFast.packedGroup 6 0x447fa825f0eca0374740401d91de256c00e81130c0610acaaf4113803a10ac089955e885723e4a468018822718bc477895b0c42214c7d483ff003a008446085ab22ee10ac07681130c221dd439c85d9120110ae47c802121a255ba089c2270bb2244200ec3fd11f200641ef841511de256c01095751ada185432f82370d2e044c32d864d0dca0072089c021102223fc46086f90b563bf200ec3fd11f200641ef84150c9a0374a91924f0561006608988f907be196c3268019003a46fc08a86e51162467a089c02111f2007400c811321a223bc4ad95710856148c72e8ef1116e3b6a4e0c3f913813ce61c98f3897af16ac31449cb87f64002162ceb71e260b14733493981ba0ab2497d545111e20aca8548f98bb223e2486c8552a1523e649c88f9125e13dc477895b121a1804a8f49c18726490a4dbc8551f5a55124cec3d90dba546a49cc5fb040e3f7c2fe892f09ee23bc4ad951f1271197e0108d6d0c2a197a4c4d0050b3e4b624b7c5ab0c3d254e1f091e0925f272c32d864d0dd218bc010896f12133e243838f828c5f18bc477c02120dd23a6238848b1c1922de274892f131203bc45b48b187fa08243268011050a0abc6bf825e84f30f7c13c4899872e467a3a5c0ed275d1bb61ee91de8c534a1c9c644d9821618a2010c4d912b6270401044d980421d2c2ec84d9121118be4e0895a8043008444c88e912de3c42010c8990dda23a4010876911de18bc3bc489991d22f5a376c99d11d2008437687630eee22644a988b091df3f7c4b78d7c9163256c2cd85d911f223bca508908913323a432d864d0dce256c010859b0de225bc78788990bb223e244cd5592a8a2234447886f10560bbc388861b113222c439e85cd019e4cda376c8e9133a00842cd89b70bee1bb44ad49b7936e196c32a8fdf0dfe0edc95f49b78c1a256c3b4899d11d200842cd86ec91d31d94474899d87fe081c2fd8fdf0ed24062474c765133a1d2c32d86550dfe10241f382070cb6193429186e511d126763b2874b0ef23bda4a9c65b0caa55da474c2850caa193400c801105660abc09a91fb05a51e969e2807a8ddb176437642799a2609e48cf442f87ae0a7c10a442987c21052010c42d12b6254c0109535136d00860108d791e061da43d28fde804310b432a899d0a3a1934214842d0a46256c2158021003210bcabd813711d246fc308858f0b221ce40dd499d8caa1934775899d0d6e3bb477b87430ec63bd2884d109217955ee291957981361472abbc6ff2aeb042c8df5573879e3542aaec5ef2ab93eae4328fab273d23062ec88c0aae3141428c88b6aadf204483a88ff8bb223faab6c4791c1d55ae9e888530c3555a64148858aacf02f46965565905e186aab1d071081d52f6a5e8854aac313ec310465f9f6e197aaafc5d911dd4b369668854aabb187441a938caab7101430a8237222e0d940534f498e4a3d22aacc5ef0bd62422aa8c7c72a1555361ff83c491d316ac2cf88e8aa9713f426292aaaa571ac43ab5521817a4cce27e93329e1b1c9478654e98a463bbaa71c5231de5533e2068778a3bf0e4c8ef4e5387ba394aa4bc6ff1ad91a5e010801906ca1a5a32fc6550cbe1ceca33c40b26e90d4617b83830e5a0d42214c42b08521ae425e4f67a8ce2152729c2fd07260ce2376c9090cb619340088429003a03a437688f9266a1b8c4478f671ca620ac26a862290070fb436d8802a89f0f3c93d53cd89f641ca943c8350c4524464608911031623ba93ad44f202e1eea3a5c2070e9545563bb934a92df1b6c36e896ea14b3a347484ee58c161642740c6e50561390e30885909ae70ff493a42f385360bcc2654d1387f642924a9c9531ae611d46898429292e3b4a6b9cd13085610a47664d1392a611a4240842b292e3b7a4edc66f2a55273e14e836c8fdb0b4408a42f38fda0bca4a9c42b1dba119432a864d0d7a10a477c846b1da1252ea678477091a120c7a749058c22179a47ac46908ea384a472c4811c3922f67688edd08da37d2436c60307ea538a408c5d912191e962fd87658bb223d2314c4071f6110b62ec865b0c9a18a421685f90dca242436d8eef09b313f4486442d8bb210b426c95508c53176421684d90c521d2c48446298bb210b426c865b0c9a1b9436d86288e9717e4aa8462990223c4226cc65b0c9a0044214801d040e35c448286290a36038c48486e51a2613646be46298bbe1bba216c42b085210b22ecc42b085223943a5842d8eca10b42ec8d7308ce254a216c7a5085a10bc408886d0c5218bc2f3486d8856525ca9f4811885a10bc315880f8c62179a3d2c76508563ba4a74846912a63c0a3b2d287085610a476c8ecd1ae211bcaad8ed08e972394232842b08525484a4b87651d9a3b4c23c84751bde3b444ad862310aa3eb47dd87a503ea1d2c75c47a580320044051476591ca5484a4b846500321d94236846908d63bb477c8df712963b043d280bd02721e6c8aa87bd0f8a3a0442a88910c463eec18888bc8f4b23943b2846b2a42525c23284691df211b46fb894b1d82008400c8011003a390c0198ee50f4a4554847809f1d023a4c0e38147101e215431189ce901f1e9c408954a8f4b2394a4b876508d6390c32d864d0f4a0a4c14f86e71e091e96472876508d65484a4b846d1bee3bb409b8e611c863b940198469279a1e94407954b10aa) (ReplayFast.packedGroup 6 0x25ec08582f111510e061be838d05da24dc49f837187c60cd200bc8f1002e22ac1c08371071a23441f18eaa86e30e04478801711561034450959107c6232c1b882eb112922861e693cb07de233c95d865785e222521c0c8f1002e102c455865d0cae19841c88fc907020f8c17888a52576525ca6f910f132e25e439d83650df23b121c0c8f1002e10344508371a576257a00bc01f002e06f4206897311860df41b88380918717d41e688c311221d74ad0959107e23eaca28899891870f3440387c5273e466c461815f123925ce1248245133e1e6c05e91b91fc225ca8dcc37d066a0f8c1c88eaa933f007c00b81bd081a091c3e2889120b254241be91b9066a0f8c4cf55098f8a224482c86d3049209147d1897392e60fc4a844973879a3aac20788011f5a25cc7d5950985da24624b9cfd512e53aae17688ca8dcf1c7c400950906750cde32e864f048a1b9c450895f25763aac48c43358496091419b9553066956fe3078236ab7b04d415854978cba195c95d9496ab7717b47e8c3cf071a3f42adcc5ed2b5a56de80894fcab6b1b744b1499f8dba267a71dceab1c8a0a7e14f8e3aab670fb41f795a512ce25ea71dc29d1c7556c614d8d32ab5f180c83b55ad8bda49729e5d3cb081d56ae2d3872d0ea522ae10488aaab53180c2f7840f29d61ffc40280bd1f5220ac115862101da13dc09f55a79f5a4d3aad2c3f107da2482ad1c6030b56566e2f6861e931b055c7d74967848e0924203959a9157102c7f94297852e1fda450c8ab05e20bb445048ab91560bbc4b34381870226324cfc96711960e144b1498d931a267c1c588d492fb0f64a92495fab46257c176897cab470b8c1738966a2c3180c8b054cd87fe5332ad0c7251239264e3928992ab3f146c37747a58f4a0f12acec4a909621572a66d4cd0dba24daacdc10b05a5533603d8ff3126e0f841ee83c711e224fc2fa94cd0f8a22443928760a99b17d432e864f048a08543738eaaa7b3092412583df29a653341e250b1848e005c00f824b037a4f640e048bda16222f292aceaf1d960c3492a542b86fe50aaaccc3e72b2f1b94a69542b99ea50aa82dc657002e416a92ac30f226d263e1028609098a495246cc3d328a10e064c7838106fe23624c7c8d1070a263aacac0f31cb9564e2f694fcab231c94468411f823e3802755c29f05363aaa1b8c24704960dc2458c401050a0b6410383e7078a0c0c18288b101ae037c011558f89fa4b8aac6c6dd0db628d2ac5c5050a1a2b92ac4d58527d9561e8038a2a9c1b23d470655858026002407147bf8f7e466a7dec19707061cb41fa8fbca017402c114557b80260024abd558382f63eba19cc2fd072a0ce27bac4491ee91d0e7648ebf0e863b02444c407111149d693a8788ab03062c2d094b2aaff101c0858232aafb052c7cd54c1880e5302abdc60f2306041c11a55778b42187aab8c31d074155be0818010aa6b0f842fc92232a6a3e6aaafcfb1272e271aaacc7350e62198aa9ad5132876343a458c2851161546e142902311630b4c7f888b10559543e306877707fe1dc2a84c1570f7a466a11cc60f0471541e7d48624a9b30f242fa9450a983183c4448011046d4f869f08228a96b0e441e78faaa9433ea483a53ef8e4a0e34a84534b8bf24d2a154c2a505520f126b4c02b026211cc9f748178d3635a440b883ea8ef02640498022806700cc8c247ed80e21fb29ddc02d08fe015c9dd543b8162010c008525f8906497aa09cfb127f70ec410f51e7a02a479a686c0531a194f16039845ca76f421c85a8294a7473bd473381271bfd4e2ea8e83a7203d4df6442888f1f521e441158869a33621a43cd4fc59f8a513a8cec60b23394d0e30194b50c39435609a90d4a66f472c39d532d8d923ece05984ce802300447d953218022541a6eec0111bb94b6600894d89b4f00446d351bd802246f2943c01128ed36fe0088dbe99a3004466850b9802242e20d9c0110365460e00891829acf00446b34dc9802237226dec0111b7936d60088db49f8300447e04d65802235924e3c011138d21460088850a4ff00449c5502580224092813c011204d47f600893209a7f004469f478180221e022cbc0110b2d430e00890c28cc7004433140238022008a8efc47f2791020e02a81cf010521862118860a393410c32884cea33304dc8bf50f980da4662870c04923f942de9db927ea16342c46f884691bdd42c624184771d993f7e021925a9f3f223c3c8938c9f134abc2c84f15a1c21562763c6dd0db630ea692c06b03e120363519292804f349440680269aab015ca874cfb88e642c2673c13926852a6e2838f9e92b70fc41e685ef29820852488c38b1f55240629785b10aad23fe0088401050a0bf41679143041a4ff4a098023274650ea47cc3ff27f523be1df83b50669230600880d91d8d04f6008813d0046034c0c248b7916e2a7c1c68a9a916f0e3c1c88bf69163004434190b6902333ec00190aa8edb00b46aa4765801a43e234bc51319cd197e1f894b28cb715c476e423d847a19d401c932c8cab201c326c3cd2a2918be085937c8bb31464311442da3922152215c3c90716103a010c61309b10076306876c802310b400887790042195432686b9003a3c52089c4050ee500763838f0a803318442c740118032004400e401991de17b44ad401187fe23e400c865b0c9a)) (q (ReplayFast.packedGroup 6 0x347a692cf091c8e02bc232847908d611d46ff8ed71e0200c401d80a12b0a502c2fd83e70ef715347cd40af9c8e19a434d80651b0234946ff802b1ba21f6c3bd84f91cce0ae409a80b1022a01bc74c91b7015e02226e8c02b0cd21e5c3e8808705de4242692cd2510161c2c6dacf0f113e49dc76b4d258fb648948438e6684db09b451fc70f1e1109b67368e6700ce09b4723803b244a04cc3e8925b23da3b5a136c7e51e26253c76b84ad0e1e3c2434e894f21d23b5a018c69b027204dc7238e67053600c468f8a3f0fba3b5c82793b9109a3c22128c251240a3a12128c69b00ca10e43ee881904da094485e499f9dce267c87a8f01134716547468c18933f3a64764884f08721f724ccc131132f35544c9d0b5126d06463a78ec8804f009c0c88e4728763a124c6c5ed0e4a425c802497b846a08cc2e993fa8d7700b435d4005805a001421c8799011125e624191729283003400481c0927b18cc25785c49273082c8fe93fc860b55d418243278c0217fc611430588024e4414282d304e20c1419393fd078a0f1c4589023127225e449e8aef16e617d47f38fc90e4a0e34445888f15064f2c3f7882b07560c5412682b116f647347d08b7f0b7e49543b18742927b10049c8828505a609c4182832727fa0f141e388b1127225ec5fe8b090bea18244a0893d07e22634442888f11223ea43c88807045608a4109840f01f6051c0e5937c931b35445fd497b87e21c941c6939f279620047d68d51162125e62009391050a0b4c1388305064e4ff41e283df116224e45ba8bf7161a17d46078fe7111e3f244158a9f1f42304c2df8c0d0bea1c941028c0f098a13f430486db1fce274c442913708621fe40ab89738a4e4702193c40127220a141698271060a47f410583c507be0f1c06d80d5017a22c449c832712e606cc8d3497395de23664b58b78864f25cc1f889790db60c9c5fd8b11184217d446c8aa302d216fc0ce81fa92f325cc8d18b11161235444488807290125ce6068b0d12d71b6c8d1430588020ecc181830523fa546a4a8cf7f2a3524e61f188fe8c9f0e3400f43398c2224e2193c64f154625344a885ed07e2180c1e795bb05da258c178896b17f62f7c1158625144a0e1c0bd895507c6016c602833916221c7c92e8327226d25ae2f6939f100a20ac7d08c1c92c71f247d48fad10a651ac38686208c9f17b41f8840d0c06258c2d5861f22ee52cc42a885f180a1ef4403842b17f60bf44b5801f079a193c588496b86fa072c7358f991621259e1e687ff10023ea43de8625039a084a4b1c96f0e3e21547d6925c869f0f241a7495f92aa4bda488c3c9122125661048fca887700dc21d48f588ee23d249fc47d274d24ee02b9178927306aca2d493780ae2122499c03d27d124ae2d8919c92430f7ca11491d87f23ce2480c5f71201246625a8d24922b11c487f46798cf2438a478c3bb1b692356039903e91a319f4a1948cf893a4642132c23f04c9054e9cb815286af10041ab434f86fe0d3a463cd9f259122ae13191ea91530f9496c475b8772536a1e8c3d10eb51f7e1c492bc8dcf0e246e84661806245aa2c6c6150b19197633b87de8caf1844aac87708c9f30341f8842b1a222fea15ac77920f1092e887956f237d092687b935e848b14cc2ac401faac6187a00bd4a110a5003e49b800f07be534c369807b0492092caa6400f801e251c173893a801f003c4a38661126d003e49b82b50c9e1b9c12482450bea003c3699059111e1e443cd80bd055a0f8c49f8d270cad003e124820f081a005c007801f048a0ac47d180bd030a24fc3cd87c511223eec38f87791e31193e32e864f2b3223c244ed14910011b9e1248245119623c412283cd113a1b9c9cf8cf510011b9e12282491196259c00b893319ea17d4373489d8722231a15ac937113a0ad41228249119623c215ac3cd048a092444e88cb12ce091c67a88ab056a1f2440083b107c60b4c49f80ed119e2344ad988a891a3259c123824b11a2437448a8959030e527a468c37d273e245244ec2f11139233e1e6942a91970f9c49c48c3832e3a6a455c65d0c9e565a3eac0310faa4242454c921294e268a452c51b0b86432a44aceb51cca0afc72b46e790aa3e84495466187f64f621f5c7bd10aa33f21c0c3d30f110dce196839e86e317bc7d0433583d207d42c94327828e4df200bc0170b620ad400b88f1064e0dc41c0824704960fac19a8373048a198417689628cc30f341f694290dce4f2a1f5c3eb07220e1c46a43eb848e092c19a837387620dca1c0c2b5002e193c007801f0cc222521b8c2b5002e193c007801f0cc22254193837111e10dce39c8372864f0ad400b864f001e007c3308895002e0c9c395860b0bee14bc8ce953d20b6422c4804327856a005c327800f003e198444a88f1002e22941f58381064e360c7f948a586fa0f3420793cb10021c7c3de898d2335228638f898c87030ad400b88f10c9e003c00f86610702225639481851f5d0e061be83cd0496091439c83271156569420793cb10021c7c3de954f06790c9e19283271f5d0cde1e693ca802f005c15ac8f1081a0e0415a889507e20fb44509059111e1e4419b879a91431b74ada92d7123122567f182ed0db625aa15ac3810bea0f341248245112a4f2ca758fe3017a1b4c36d82b507c6264a44ac3f1122a0fbc1f692d7237e) (q (ReplayFast.packedGroup 6 0x13941188ef484a30b448e789db1e1d08be0188eb700060234784854d1e02446c7648251045d0a7e0188eb684a319cc0158d35061e49e2117c5551e2d03fea1d8e46811b000c2aa8f17011a1d24780408d8a9a000a01ad0391d6d000e0018f09006a3ab43838f1304a21a248ba4035806a399c001808d08a23c3c6ff80311d6e3c2407f8ee708f21c3c02c8ef525221c1c7238f13016204d43f640ff80623adc78480ff0d5e0b44894408d9e12094444f82b6806b000c784829f006a37fc25482b6806b0a7c232822f1d5a000c7848e85006a343424a87991e1e413c340884d0526023407f4495800611463858f08853f08bc75680031e1211446ff80530e163c3c7e98e4725220a7c383847900123c4c8c78ee688a3010414f42c1a0723b9a14fc70b1fca3c3a117c0031e123a14117802f1c8e4f74128c70b1e1d08be344804d00063c246c1822f1bfe09440358273a3f61aa407f4251845e37fc0018f091d6e421c3f1881d04a23b9c48a8ef509524142128c0031e1243e435380fe845f1a2402680031e123a14092822f03aa07247648e9904a23adc84387e306f220fc232844484a30d84809807504e6446477382b90d1a1aa423c881109d23c4a117cd83276e3adc117926f1dcd08be8288465024a1a24385922b053d000e742822f1cce000c77383451bfe00a4092924d1d6e00c4756804d20aa01dc74c81c9028e34a43cc87ad220e50d2001ce8500063bd492c84a71c8e094475b93b920a237fc75693d7092a3c02128c4a7006241447564003845e399c02f867b1d0a04a427280030d3a1af42238d8308ca12b42558dff1e0200a460a81d71d6e02143cc8797209e424c228844f0c7e3a3403a911b24ae3b2490f8eac800708bc73381291d0a3c4c1288465095a12ac6848dff1e02000c0eb922a84a308bc27b8e67025213948fb8e671e260b0475b82d70062290c7568143095a4142118c67b24b2129c8468e47245e3c4a117ce85045e01bc033807300e23a646ff8ee71d6e00c47568029028e0724028800911023c0485094350d3a0c247898163247e2122117c22f22623c02117d0551dce094475693b91bfe360c92b8eb71d0a075c01480570cf6220443884771d32158c04487970fb624dc789822f1dea129c846422f80ae02243cb87db223a0d0468d82b9038a08c411791cf009a13dc3ed8d1b0572482ca1a83e3099644e487b945489970f8c0a28103054636fa128ce8500623adc1288ef524b248dc2538e471dce4f5c78084951bfe01048cc44958256075c02c8d3d06db448478b425180623adc12893d71e01094674280311d6e09441b6849523e637fa24ac1310912288a1b6ce85006a119425684951bfe3b9c09887a90a923c4a128c0350cf604741288f0123ee119425684951bfe3b9c0eb80590f521f4c14fcf1322ea3c3a128c11d09ee12ac8a28dff028a3f4c9268f0f1dce19bc14e8cfa815f48e4780405da13e3c4a018c0311dce02bc6ff805d1dae0d1478482b7015e37fc0188ee700ba3b5c1a2825084db233c07f405d80ba09b477a405d80ba399c0578dff00623b9c3848f132516128c51f426d80ba399c0578dff00623b9c91b8251919e3c2407fc7071e2501760578dff00623b9c036805d1dea1c3c8a98f0880bb02bc6ff80ff1c8e017421880311dce01b424e88cf19ce04e478988490fba413c1b6829301ce34bc8ab40ff80ba19d40578dff00623b9c14d84cb024202ac3e887d50fb613544248ef5119e3c4a057c0311dce00ac1368ed704a23c24350829f090611fc7808ef5208e48dc74c8e6701fe04940578e46853f0944784826d1dae19d4015805700623b9c3308e4701fe399c91b8ef5026226649dd92331e26134c149915d1e1d03fe09280fe84a309b476b80311dce1c2c12887071e1e0ae44ab8f1284db015c0188ee704da3c2414f8849210e3c4c733928b09260ade3878ef4853f00ac3ee87db209e374493489db08ca391c7e98f0e84db00c4127d1331dcd03fe15e80311dce093c4ed836d1e1e0a4c1288f0922ba03fc7898ef508fe265a128c057090a13e43ed8dd081ff00c407f8ee6849f0af402b8d830fa21f5c3ed8379109209ac6868f130d1a1194241847f1e023bd4933845b2a521472057c039057a132c05586430fa100c603280af049e00c46ff847308da11dc77a8ed71e02496472393bd1e2621243ee904f0a96494c78b4031849e1194057869b00ca094476b803908ce11a477a8f01006243d4764826d0fba413c4ed836d24923c3c1498f1727c63ed2136c26b1a3e487415c8e671d32019c8c4908e84a34ee4057424f815e1a6c032824d0cd237fc1368ef5006212cc1288ed7113e496478782b11c8e0a7c1278a330fa21f6c174826a84a302bc3348dff04da3bd42598031088e267c12882b71d9119a6057869b00ca00ac3f28ef50cd2391c330812b247a19bc4cb82b91e1e473c78947e5805602bc34d80650fca04c47898d550d3a1e643cb904f0fb6276c1358f0f057244a2334c02b015e496476b86750cd21f444ed909110363c3a334c69b00ca1f6c1358d1f0572399c09a80b1022e44e40379110815f019478486691b0234946ff870f0cc202bc77a4d259e1236041368ef51a4a49a43eb870b102636d26c0cf090d36119423c847108d637fc77a8ed70062349402080a124d2019c3e88e670fb6) (ReplayFast.packedGroup 6 0x9c75680051d6e015c0018ed7005a00ac77380531d3243f403b8f012096346477a8f1700e218fc336826b00723c3a038c0031dae10dc69084d309aa3a1478782611c8d014e0158ee7000a3adc02b80031dae00b41a1921d0c8209a434a843705723c4c8e78f0f09a63bd491b8d3b1ccd00ae0028eb700063b5c0168053103e1e7469b802b1e02018e742854f22463c5a02ac0271d5a001475b805700fa4e8c02a84af2511014e0028eb7223a0d0468d82b9109e3a6485e856300a63c3c8e782c51ada0712029c0032a223b5a01cc2b9000a3adc8e79382804f000c76b80530072009a02aceb71e260b149204027800a3adc02b80031dae014c1be802d00fa34dcaa38089010e3c0474c81c7023a43f477380551dea4e8c01390b10872158c40c90bc80ab12bc290405380063b5c016846508da120c23f8ee71e023bd435090fd1d323ed478b92490fae0de478d80830c660474292402b88da54ca002c0631d5a014c02a802b1bfe000c76b80051d0a049473392371dce11b4189836c80c7014c0158dff1b0604ac0928e471cce0114918405380a600ac6ff80031dae0014742803700c6399c03888150f3a0a52038c055005602346ff406380aa014c0158dff00063b5c0028e85006e48dc773846d00b2018a02acef5005601c402a8ec91bfe001474280031dae11fc0c9922d1d5901c677a81311bfd01560158dff22363a6402a80031dae11fc02980051d0a00dc031c0850f32405468b836c80a700ac6ff80051d0a07540e48ec922363a62015cd83241a3ab401580530e0a399c7238ef50246000c76b84d5015619d414d87d480a71a8c2a48f130e123bd425990630e063c3a015c0031dae360c9068ead0cea01ac82e86a3252610041a080051d0a00ec029802b0a920b24099885123e246ac04e8ee708ca12d40ce8f011d32018c038405389664e62015ce67007601ac77a80530056454c773402b9d32016c0018ed71b06483475686750d464a4c1a0806b000a3a14223846700e23c0425a95370056028a038ce8d10d500ae6c1920d1d5a001474286a303f600ac25a8fb51e2d014e01d80031dae360c9068ead0d464a4c03580051d0a446c76483471dce119c902402b80063b5c2338312800b1a8c12380031b0600142b1802b00a637fc48c806b252600f414c8f0120ba1004746814b03c624cc1d7836700461e047d8828b0bb6174c2ee83c501760cc409e405380563bd40018ed71b0601f4016847f00a63a6402a80a91d5a494487092611d9201c478b81cf274619c40428799202a10dc057c4d309aa3c3c9ee8e46815300140158ef500a63a6402a80031dae11fc01685630152399c2a48f1302621ea480e8ee68153000c76b847f005a1a8c09380870f3240548ef912d1e1d014e00285630d4601d402990211dcd014e6c1807521c23ab488d8ec900063b5c0158ef508fe00b403e824700b2009c9d18087007310e43cc402b800a1a8c0018ed7007237fc01584af09363c047738e8d00b2446c76489791f0e3c5a015c0af007237fc0018ed7000a158c43a8ee708da1a8c8318f0f048e360c746911b00ea3b24870802b03b63ab473393c101fd00e60028563123212cc14c8f01229e3a32002c00524a23ab402980391bfe12cc8b4403980063b5c01c911b1d32015404688150f3a48e4780848303a20222046c0031dae48e48908f011a323c5a029c0031dae00149288ead1dea014ca7c905d1a9a399c028806b1dce13946ff846d089e206480a91df0119014e77a80031dae00149288ead0072446c74c80531bfe45a423284a31dce018c0548e6709ca113c40c9015220a0db2054c5490e123c4a029cef500063b5c00292511d5a19d488d8e990d46360c02a847f00a6399c6d782c906ba198409892331c8e0a4c0588043042e03a2029c0031dae3bd423f911b1d32015403e80ed024e050c9198293053a3c3c51384e722ba3c4a002c0050d7d00ae16086a320c63c3c0018ed708da00b468687990f2e413c84989cf22b63ab49448f12800b00ac6ff8ec9048e000c76b8d8308ca02a4773849f093601e48a88f011dea43841a081db1d5a014c4a781311c8e497ca1d87971d321ecc02a80050331014e0018ed70cea37fc0ed8e6700a61aea054c02b1bfe016423280031dae360c05480710a9243847898ead0d2619d42298d690cc2206477a8e47209e04d47ef40a98056119473380a9005637fc2328ec9095e3c0402c80031dae049492f89790f323c5c80a926124ee3ab2054ce671bfe01640018ed7005a3bd49d184e50666021a015c24700d600f482e82b90056453c0a5893308ca12cc2518023023a041477a8ee70152399c02f84e50f56113a015c06b20ba1a8c94984011b064834756803d048e000c76b8e9906ea0c0c011802b08ca12cc2518ef51dce018c1188e670162253c723423180063b5c272844f103240549e4808da24a3c3a015c9191e02000c76b82c1088e11a42ca8c18800700ac6ff808d1e12000c8a28eb6800708c4001808d1e121534780802b1bfe12b48a78e8d0b2a3a640188ead24a222ac7644231805637fc1a2808d1e1100ae001808d1e1215340158ead24a23c047648555045f1d3478b402b811a3c241278003011a3c242a68f0108ee0164223802b00623adc1178e991d1a074404487990f2e413c84990e7089e1a4c78982511cce)))) (q (q (ReplayFast.packedGroup 6 0x1b4c8044345868a1064227c51b08a5106620c844f093e13f428488ae893f272428888b48833182447189c9116a26bc20c94251215113e24a89ab089e237a24ac20508a3108421384250be21fe4412930e868b0f3c2108425068a171c30488e31392354436d888d1052138426d80bd09ee144445a809b02890d161a285bd0c1a54f428d845106a90ebe2f886db26310db604d81f886ab0f3c1028427084a1fe43ff8885273e1d3492e4347813607f21a2c34506aa0db430485bd068e27521b6c36d075e114e2fb85bd21bd0ebe102851b075e11462f8841d85e222ba1d7c3cf084e10943f4888f24ba401438f8d51139a560c4ca436d840a109c2118425075e107427b851b089e26bc4d588ad0be20db2227cd0b086f10dc2fa84398be2241a21bc205084e10942e887fb0f8a1e3c21b89c9116a4e7448544378846109499d84ea883b17dc8b290f313610ebe30489d5135e0de63bb92b486eb1ddc4d7436d81e24a643fd43678db6274a1aac34511ce16f41a3c42108463b74768849321e50d161a28607040a109c2118425068e1e7c41e85750ae6061c3958205084a109c3f4888f0ba21f143cf880106aa0f3c1f8925d0e82103a1aac5bd06ce543c48185f7205e0d5499a896886cf10842118edd1da2466c24b815703f10d1e2f4834686ab183431b877713550d1e2de84210846183431a8edd09263b421a2c3450be2237a1a2c2050c0e109c21184250f3e1fa441e888f0ae61caca8788db079e354446f4343884e108c0c585748683184c975433387ba42ea198c60f061f16f431b42dd85460c8a164c0af04750b162d58adc85830d841b1936a856f1094213879e84234e9410842ab87b6407a14fc38707120e0c563429d879e3f3214dc1b3238e02ea14cc56b0ace3a7214ac23f0ce2345c405909310c21bcc85f427387ce087a136c3b905b909ae204900084d326f444642619d3a3a842b38e9e84a304cc9bc405d8cfe1b2402e400f801e24e2127c00f0cad092e007824a848f003ca1d4231801e55ea117c00f28ed085e007955883e3003ca6041db801e22c20eac00f2abd073e0079534838b003c47f41b3801e2302008c00f0021066600793208327003c6ee4191801e22a209ec00f250d049e0078cd0824b003c85c4123801e06ca08fc00f230503fe0078d66815f003c6e440a9801e3f0204ec00f1ac9023600789c68113003c93f4085801e4092041c00f204d01c600791fc80c7003c3c0405f801e165a02ec00f0cc5008e011800f80ba251ca668293001d0176176800e80b31b4c8d140578db63f8a02ac7251e89014e2f68a9a80771464a8f403987c6472a01ac7791e2100c629785b10b2500b6734811f1c9100ae93e80490ab9009e2db90f0800b094c8de4003800a3c240018ed7004e12146ff847d1dea11ac1368ee6804f00c475b80051e121c1c78986a9004e3c3c363802b05a21bfa015c0051e12000c76b802b1bfe00b47338d0d006a1e6201bc0bd027500c60188ead005637fc0028f090e1e3bd43858f0f006e04ac0928e471cce011415590d4806f0014784802b1bfe000c76b8033805a4632015c02b000a3c24383870b0e1e3c4c7878ef50d8e12c478087491e2e19fc372402b800a3c240018ed7005637fc0198035a02a54c2019c8190f32000c76b802b1bfe00b40028f090e0e34347898e6725163b9c1aa80590d1e1c3c780845324c63bd42b181c70b8a18cc78d402b80063b5c0028f090cce10840158eb700d600cc773868f006a25240f88e85006e00e440c870f0e0e3bd478993990d52152478d8e47223209dc733863300be02ac22985630b8a4d7c0fa81eb230a2c3c90c8815287a2fe201cc0031dae00d40158eb700d607c474280051e12199c80a904f1a2e3c5c01c8ec9083a479c756403980d600147848d8321063ab401f868704e500d67808035000a3c2401989a3241e064201ac0051e12000c76b803b007e391cad88eac806700d4015c0311d5a000c76b80051e12009c78786830e0e3c4c363802b1cce00cc72382ab0dd100ce33390870fba4054019402b80623ab40158ef5007e4662015c005147d009e2288005800a3adc02a80271bfe00ac8af8f00805700e47429251005500e60138dff00721c1477a4039a48e1a7478980271bfe47bc7739163000a3adc0018ed709c642fc40c9015015e478a015cec924c208ba013c0031dae009c241847f00723c02013c0051d6e000c76b802b00a6009c742805724e23ab202bc0570cea42da013c0271d92001475b925100a9014e789802b004e3b240028eb700ae014c75692511d0a264c8c0402b800a3adc015805580623ab2015c02b1d32009c76480051d6e015c0018ed7005a494474281c901121e643cb90150fb6345c49b8f171e26506c8e68e472a5e3c3a015c0051d6e00ac0298ead0cfa24dc02e4053800a0a7a015cf0121fa3b9c0028eb700063b5c3ee87e3202a0de440e90bf00563ab468e8d5509fe00e691c8ef480571f8c1bc87dd202a001475b80271d92000c76b92511d0a345c78b941b1276391a013c0051d6e015c0018ed7005a009c01587dd0fc640541bc8d3701123c040ea8062804f009c75680031dae11942368ee70d424192015c0051d6e015c0018ed7005a00ac405881521261e7469b8089010e3c040e381cf023a015474c90fd1dce42f42b191ba8057) (ReplayFast.packedGroup 6 0x1a5434686b7832217b42f889d08d1b02f40c88421084e109434689d1126a25dc10286070dc61fe441284e08d1b17fc26d868c8d5f06740d381b28d2b459c27a811f04651a4e27a897a8d1b02f406c80d301ba0de433ac421084a246c272892889eb041c08180228807081421284270bda47721bcc11f22210a6e1bc819111d617b40c888eb0846109c14d872b2926403c42b85ff0c361414471429b8ac619d446b8403030e06fc205829a8807064447585ff084e108c27a8575032e100a33ac19111d617fc202829b0686136c46244f5884e109441e879f040a100e88888c48537064447585ff084e108c2128575089e2104102878f118a18546b68fb10de203b427a88e2835b179420185fb04663ec40d685dd03660a6c22945e5820e4dca26dc427084a08148ee437989b6062c1bc834311d9123e1e785e486f3136c0c5848f0bfe0de433a8421084e10942f683cf23ba17946b78d77039615346a44675830e444449246618bda56dc80245e5884e109400f83ad23b90de60c585ff084210941a189290bf617ac80680bd06f21792321c421084a17ac28785e58c3e55a426e45738dc613822a5c6150839136e2478423084e17fc2ba900f10ae566a247c1911226123c49a82050c0e062c0c884db13a1123e0c88615081607541f38977083a0bb44d944538106453220ec3e107fa07521bcc191126a13ec4964343830e44420c8c41d08a626bc20e845306f226c40c889a7084e108c21286050a06123c46d85a50686249488891bf030e03b42f2448f88a610742a5434386f2107422989b10c0e06444d385a506862104411848f135d114e31f85f706f2109c21184250c1a41bca8787770de21cac31c863709ee166c2df8453040a198432186090ae613ac48788310bea1e7a330c20511ce22fc30385f50c81190e3bb85f70c1a18e431b859b08a60de44ea890b0bea132a229d06f0de20de40c88453137e24c468780ed0cea2752229c4f72a1e1cac83786f108a615ce2138423084a181427593770ae5114ea87872b125a064421384232a26061c2bc8841104626ec27b84528c83109c21186608c7f1ddc9a585f922ca189c2fc91af252a081c321906e89b717c422743798b620de2229c421084618fa1bcc41d06f2114c26d892488a710740c8837908a5136e1bc841d0322269c2108427084a081432085e91356142c36d84db104a1fe430489ae8c830de420e8191134e182c31a84f70d6a19042d688db0a9726ac36d856b0a96240c81789688d0f466c2fa91c48c83108421186408a97108421285f126264cd2229c9a70c161ad4205858d28ce1a1c2d688da889f109c211844e883b10742a582f105da22bc97c896c883b152c20e854b08a624a495d82e71309114e2a589070bea114a344c64d11ad1a1e21084231ee23d3433d93a90d6d19d621184250a06123c2779017104116368df928b0b1919ce90884ea8cdf3eb43de919b11423eea247c42108461ad4281848e8063182c018466da5161652334c45b08ba191c00484448ccf111448046638b221aac19f41f187ce1f0c06b8f9b01be07c2330c2b724d5195e1038f9b043e190e933853c8c833b4477c91331db9152e2a58345884210941a2463f8d6a123a2cbc4fd09d5152e0c8850b0a9515ae210842506cd152e27e89ba89ff1bc499144538322114c36d89b5139208142138423084a1824281879f10621c0c2754453840a109c21293190c1226ec4e48421084a142c4e941918c1a567c22984f70322108421284ff115e0d161e785f1068913fe178819089f3091c7cd44e7887e4e1a252c1b70e7251b221bc3a90fbd0d1636d9314839f0bf41ca8d308323064421b81cf084210941a284f706ce22ba227c2b7107a15d221bc51b068b10dc0c88345089e226a0e7c345094a06442108425039e226c47685f925f2403448d80bd125217c4272d3350dc6138e446882909c1073e2528191039e126444b44a583220d1445689250933146c21b41918322114a24ac7bd273910de30786ee832313dc1a28421084a064421b89c9125a1b6c0e789d3121510de83786f10eee13dc1a28423084a10dc49481cf1a1e241c07682030bea13bc41882b70c0a4ad44e6443789ee108421284370be6031c26e8829111a0f6c9954437a0de1bc43bb84f7068a10dc476934b0842108c25284991ea510de2108423084a343c07685f10db613bc86c84da832318342108423084a26ac4d789250be21b6c20584db104a20b441490170f8a22349ce89030bf24e5c8df80ed09de1be44bf810d200a06444c8434589c6146c27b83450b7a12544e488af0c120bc44d5934b086d1256271851b09ee0d142de8421084a17c424a8609116a1b6c26d882d0f8a4e749a5890a89c70d142de863a875f081421384250ba21f3c11443758722531a1a2c345040a109c21283750bea0f6c1d783f109c61fe43cf87bb0ffe1f248cd939f039608a2271c3f10c0e0e441ed93cb081e3f8c38f88010f7a466c0ab8faf0db62732265c205084e109430385a70f3e20f41a143af8eee0f6c2fa8205084e10944d786090ff222146a889aa86eb18342de83af0c120dd4265851b121617e431a44cb85e222d21d7c77709c6114c1028427084a13dc28d88af075e132a271c77708a613dc17884cb892a26aa255c7392201127e1f883cf04563ea41c891128833)) (q (ReplayFast.packedGroup 6 0x1d248ee43558caa217a15bc355053606442f78203084e109415b91dd0bfe18041e38cff13a90f1e0c8829b0bde109c2128203056e1e048ee42b786aa0d0414d81910bde080c1e38cff125a180415b88550e090f1e1e3819105362734363856a878f167c0c843af8c0254921aac29b032217bc10183550c020adca9c4355868e06442d588e2868f064414d85ef084e109410191dd032218044e48191053614342b54341853606442f784db0536080c2128427032217bc30187e9111e0d041a3871f1f750d060c8860302ae0d021a3c29b07b60a6c0c885ef0c06109421382030fd2223c82c829b032217bc3018425084e080c2e887c5042a0adc42a86210fd2223c26b834713560ebc1fa89a11ca60d521d7c29b032217bc3018425084e080c2e887c504261fa4447859b075e061c0e688df03f60e641aacfe713290d1e14d81910bde180c1aa43458b820d1a1a1d02108c601cc8d343418536080c21384250d0d0c061f894ea853b14d4180419183220a741a289d0853b0a6c2fa8191053a27741e388eb099624d44ec860506860d021e3c191053a277420183c71349100e0c8829d13ba435c49a8425084e0a6c10185f50c0e1e7c3e487f90f760e5c0c8840311764d946ae8977233e262a201c397053617d41018191084e10943fc88850682061c201872b0c82166c2d181ff0136270a201c29b0bea06444e0900513350d0614d85f5084a109c10187f9110a0f6c1a0844f0e7e1d721e3c72d078e24d4303819706810f1e0c8911113b2061c3028341853617d41018427084610942be429d83220a744758339134a33fc49a83f50b6a0a6c2fa8203084e10944ec86090ff20ebc3dd8885030e466c802815713360e640fd429d83220a6c2fa8203084e109414e87251336401c45d83c7110a405c3fc89d90c22064421184250c1224d426c91bf0682262a1e3c29b07b606446a889d0853b0a6c88a81910c220a6c1ed85f508461094693899b200e22ec3ae8885202e0a7449a84d9237e262c4ec834181da1be427784fd13a10a760c8829b0bea0f6c3ae8885084a109c10186bc85370d040c8891305360a744ee85a711d6342c4d989d10d6e4d7c81780bd08050a760c8834112260f1c8768d0b1366139419c829d13490f1e0c88341078e24d44ec8609040a274427e8450853b1c7c14e43c78682064414d88eb0b5a270c3088913040e17ec29785e708720f1c00580b70de50a7635b829c8873184483f4345832226cc21c8344891f227421543418bda0d044858505068213847d086f10df2214c42a88fd202e3eb4204848f01da138a273c3c92a29138e1a09545204623da270c50509c1108610e83b126e90f1e2fd81b50112020c27343418536108421285ed078e17ec68885ab11a60d04802914d1f36223405e83e7105223342b988de868334442f6859b084e109446985a90b3e401446e88e7110a0d044628205293913867d0882f0d75092e205824a878f0a6c271871f0cea17b42108425205e08749af83c7017a1d74446882909c2212c371897089c719d42f6859f205e342c9af90ed017a26c44ba86e309c51e0630187498c0224b233acd0b135608741e381750bda166c21384250cea081430183f1075e1fe40c387ff297207ea33ad35f017a08741d8902f0bda1d249ba86748e93167c4e64695843a4d7c1d983b101b2034c34a437f86fe0a723a0c17324264d240d981a9011e07e2382d56112510d06309852f02da05fc3798d390112008c22b83408de7184c29785fb040e08d4a09917d01111bbe1f392e68dd34b3430f46c789f62752201c40309c510e627e89d888071b8c4bb429b88720a6c20144e583220df41c3838d072226944cd93b311d5100e0c884e513ba1b1c4d884030a9624c2363c19113ba0bc445c89cd291a27544ba86438c024f322ecc38907da007a272c6e908061ba42ec86430d8e17b42108425222246fc37780bd0162022406f88af09ca228a377d14d0c22102c9cb91bf0a5e34e404146c7a22206d40d791bf0366040c2294643913624a449685ed0c0213ec30d907310aa246c7d680dd200a35ac48f45d98dd20bc42ec85190c86344448f46438bda4014a4c888e8bb317b43219005111e20ac2ec46438816184436389911ad626bc05e86010c8626aa374c6b703221ba44d983cf0dde24d41f886f31176401c4cd838d1f9d1bce0c886e9136617ec0c88d1505da25da377c1910dd214bc30886ef117644440da81af237e06cc69c84528ddf06444d9900713364fbc39591348dd31adc0c8861107fe1b1c49a8205084e1094688899b200a221435ec6bd0ff11b1e1f081d48d7b18244ec46bb8846109430084ea82d714dc0d7816b235910e621c819112261aec47684db8c06136a201c60308051aee48586bb0322141448946bb8322244c3118853202e46fc076848f12151a361e79514891f108c212860109d90a6e479829b0d1a1adc0ba8d0b0d7a17fc24788af0d761084212861b20e6215436388a2891f17fc35b8421084a123c4d5850f0c3641cc42a89690d8f209c1f3935109b9123e2ff84270846566c247885310aa20ec7d694930e8256b235ecd0b02ea1adc0c888bb13a206444d985fb0d7a138c371902f12ed138e210842509c651aa35ec191017a032411083e712ed1aee27d88b48d1b0a6c817821d26be0ecc1d880d901a6) (q (ReplayFast.packedGroup 6 0x300a458c5ab13c122b64568d2e915f175490b48ada60e43b21bdc2fd06f522aea1a91f9097922a69b1893f2ada3d2a451d0c301750b2620382c8914347e490d8556913b47242f3489b9e52382c2368f30912f175c05d488190be201ca21484f8352213a410c0d7104121d60d4859100da07e2438ccc1059e3202435c06d1ca121a61dd93972185218e30984071f6208dc0d780ae90c3141c2878cda84eb4c1413a88f8909f067c011484d817a4ba2425c4fb14bd212615682b10cee4a82420c073004520fe97592af220120f635f8f3290730e44553482181be008a40fc3cd07922d0a26fc6df09bd20762f785eb16c91ab630080f306631be4ac740a994520cc405492d114520bc460840a9945202a4198c2ef17c502a661386ad01520cc4514881f268e0f7c2f6881d1ff654e4611481f94520ba45f946ad8662342c054436986d21c64356481d8bda2da43209011153502a651482f1145202a417482f11905206e1e9821490331f5c0cc48158c964692408c04104011fee14283df20120ab4341924f23f215723f6d58521891fa694e941c8fcb0f6c2fa87e38db642a46a847dd8b7e54f235dc3ef0d751f5e1f394728fab551459344e38c06138a3c0c7810f2d02a66728a290a3202a466e47d38bda18843e0d011266902a636d80a9177e180c9c580f119c102a65148cdd19ca50945ac850f0662338429186010f82549405483d519491f463de8fa68f27180c3c991608f831bac77787b38db61b7462f417182e2037ca9147ad8382231c0a5821a8f57055401141f18bf207c23d4c2ed186906460c88868847b064411e426583220992003c191000d1e1e0c887868f2f064441c47858322218a322c1910c891e060c887848eff06443bf44e1887e1572198c4e106611d261f78c3486630cc457385f114521b6c3a48a7f018e416444688291ac22ba2198c74906621e023aac6b50ea91e3e1fd83df050a44ec8cf46cf8db64e82198ca29162a04bc19886cf0f1e1ddca128cef1a8a3f2462f8cb307be24847fd83930f924fcc66646cf87f608246879513021e50946a28fc918be1af4659456b8c1203c493a433194522c543cb812f20de1ddca87833107fe1e3c07781172786351c32486cf10fe0ccc87194250ad639da198c7770f5214842fb83308f53183c3bb879d8bee18e23cbd42519211e3ea128bca8f031d245ac8a2919ba17d49ce80c70db61f044148d6119c11d26097873f8c7e3042382c4b70d563642363c6331da11a1e2fa8d26825f04bc3438d9514511aee1f68c7a825f04bc270c2f1145104be2708687025e28a233ac0bd1ad5137605e843109b913863438a2909c20bc456f44e18d0e28a427082090c2a102c88893970cea1aec1788ce11a8a014c62a88550f7a4e3465286bda2860b3c0e046bb85e22d622ecc6010b56176235bc12b03c11a1e2708a290d0e2bb430a86b7083a2db235bd0071f9232ea343c4e10d0e1ada344c60115d11a1e30a841d14521a1c1ef8b150d123fec42a80528d0f28a4343860100a600ec42a8b270f7a1aea343c68716d11aee6a7939d18bd1ade2708615083a19d6514867514521a2402988550f7a4e7464882e914511a26514942519dd1a1e6a28c628ceb0ba459b46559b564cda2becfc9196513be1ea952489c328a427084ef15da33945e9900719760fc421587ff1f52362c67944ef94520bc42774535870a368a277ca2909c213bc301851919c203c49c586db19b904be09785ed10aa3eb48028d11194913be1788bbe89c718045e7412f80a63382090c95b024204bca5244e1984e28a429a857d0c06138c8cf84e115ce146436d938b01e22ba2270c6550bda081c27784e1180d138e3018a2909c628a42f68655040e180c1fd842909de00ec2708c4a8cab180c32a83df0bda146431088551f5a3fec8028b4314fe3e942778b4e8cab180c27185ed0c0600ec59385190c42214c42a8fa90f7a41dc6938c4b1f4a30fa320d005168515f6514853515261464320857d1601190628c8d45171e0f7c7fd890c8ba33fec42a4535945217b45be86030a6a174428c862110a632447d4952520ee0f5463d8fa518e117464eb8a288afb2a4c2f6950b10aa3eb46889005175915ce5a78d271935138630185ed0a32188442a8fad10a63ea401d83e107261384142835701da4e2c11586db074e1d742b5c725196514d64eb8ac289df062428c886c89cb16ac9d744e380762ae2270cc3f09b717b496695a28997401463844a5880e222411b819b015d118e30486f901fa41d481e958e88a31c7ca95444f8722007a1a0c5ed068110e67d084279ff22152212c3dd05fa0e4ca6b44238a0a547a201c3cf01da36ec1a342b78f7a3eb415b43c787ee141407e951c868f1ffc4298885081e566c3a695ac86834cd48089560856f06441ed85f5233608546a88147005e48a214dd4bd19f906462128423053606441a3859f056e27541a080ed205613ec4e64341a37e0d0215bc3470b360d0425281910b56102c15b829b0bde108c21283c70c02100c815862101da217c83d88070d12236a201c1910a0a0f1e0c883470b560d04205937511c50d0e355834286830d040c883c70806167c4984403878e0d0415b892503220a6c20185ab0c9a231419c892288070d0414d81910bde20144158fa112590f1e14d8341032217bc1018427084a) (ReplayFast.packedGroup 6 0x2b049c0892918f20e1402b49a5879e24962d583912a092316aab8a728e2717ac300956110a6405c38a885f100e21547d6856305ce14b4aab944f165914b60a48a72858b231438982c50c4621547d6934f0a5a328a18fc2090c2e0c7a462c71319b62d5c16288998c460f6c7b34713981a17b43894897a69e2cea3d8c0db01aa249238ac61324964efc37888968e27180430b877901d655843788853202e45b4389452d82d6231218fc31f1189052610184c50c0217acab0885310aa1fe43de8fad0f36466c8028fbb019a05240b187210f6214b2379c089046d05f6309852f02fa34e4083813508a50c7e88881af0c26102c0b5938107ce1de438a417d8bf6184c37980d9282505ae309816b02fa036406984f5011208d20bec61302d605f4349808909ea0c7a44bc0ed0e25212ea468b8682fb0f940be82188fc310fc027478f909629722c2c6010fa50c7e7d883bb112e504a147c4cd051d0b460958dec80c323143f0806125d909be308924b0e7209ba030c8c50fc2018444c8061118a33fc1ef87e1233e4d1c1fd82850fd216d468585850ff5018616888c50fc25374688839307f601841ef831f050a185c29188fd1aea0c8c15685858fda562218fc8c50fc20fec16894dd07260a140308617041248544ac8d7f0a4623f418f8585225a538c001873d1dd90b4616887390c22231403086170fc2148c47e8d75134a1e3c4d3c5b322010b4646282d10fc125e63b18db6922701ec4d393fc8fa33eb43e848e7a69e28e242dd34f141d16561ed952486c335348c383610b2921162d985948fc323140308a1b144e17b430083c70df23e8450488531ae6405c076958f14491f4697787d08eb70f7c308827524961ce435490e504ee12e437f89c1001225e225cc4b90dfd1cbe8288c57055d1c6e37c88e28e2b1dc447387728e2718049714699a1860ab219ec67f067912e61448dd888374e242c781870b364d0a088c3df08360aba030c061219e2312030c1110972231444c806089732314088843500c24d1c67f83fb050a0f7c30b871b097251ec4ba90c901ae503c862884f00e6166630887630b3112e68688d130d5249b20edcd1304e2076a1a5c5ed22ed0c4e14283df12250b461d0919e80c32314308811107f60a141ef86170a46146421a806124961ce47bf80ff128e467c13c9381134a1e3c001835d218a01cc2328e8f1d62216c76d426f85a20dda030c8c507be044421a808b0a32185c29182850572158c8cf831304f2429c25c8e8f0b0a000c47c82d11d6201841a5869904de1f84422872f0e261c54183831f1de516161fd87630e6a36da25cc06f206509e686882790da10c4e8cf83df011618441fd8285046e485443189ab1afe0c8c18e831f0eb64b3c3b18ea71cfa3bcc0018313225a12e42c28fec8627163435f8c5711520c4c76749ab87be266221ac07b086a269e369939a934b467c14283df06b61e3c1ab835d27124a2c4e549a381e62dea4d0d011269d044608886170a45264e39c891c929329bca128aa2825b2dc4ad78be88223231408881170c260ff467f918b025912d633b942e822314644628d730bda04441ef85631cba420436884b523c2363c75882bd132512d6232894926f23bac035806d096a3ac476d8eed2212421a4cfc3bf02aa430a476d12911d9264e5f880f116e125262d589488a4b184492544b98b6612fc25c867b213d044630b8525118a264c08b83fd0c260444096499b816e4d824ccc3fd19fe4e044cbc3a10829264e30b8525132526561cc9436932723144ca80a519fe1afc28c89931dd9265630b85250da114562838515182d264e35a8bed182e0f1c5bb4111822233fc052409f8a5e4f3c4c8809e91db23b437f499180d201b4975498ba69e2e4a4c2d005165525fe13d859092f70acc4a386e48ab73c542ad41bba1f656140dd48678c22219c80d945c9227402448982ae92f3192412f441b8776106a0ddd457037525de2aa84bc92eb0a141ef92f32011070e0e18de91bda07646fa49718882253a4b6c64723a525a62f1871a92b70fec14283df2012251caa486e4921324244abc7030e163e123ecc20b0fb1253e95182b092932a643c98a82928f0acc34182ac8e371c6c1e2493b8046208405d49398b6a4baa3b0d0030ec124de24684811c1d24d60d78306923f247c785493381fa235a164c613034a0b2200bc0171f4124c608b8e5d123724c448d8bbc926303c40798b96918b231430b87790c2e148c47e8ef6925b14bc2c78077220124a61f683ef18f1249604491109247180426284fb09d904862f78120923f11ac774491b81de320248cd1bf0cc70694309866321dd24561d28eca92270114864490f9db63bb423584791d9e01046f9490d887e12f2485c4650cca10f476c912b1a4238040f18e86920f01047f2490384164f9247fc041009607e247ec5050a1a299a47bc3cf068d23ce51e907514bd23b614482b281170a1404548eb87e2510a473c73111ba0c1c8cb821691c71804ac748df85660ac402490c291bb191c3258649060e421246dc3e71f35235e30194a2918f1b3445fc0b7099d22ee83c88c7053f22fc14f88ba91a74f0c3b948bf853e22fa466c1b90362008a463d079073e3b2a462c6170a3222e2460c617056922fe1c8838d15890dee2a4837a91772b441c78c9491731de46cc48b58712)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52cc42a8ccb030e3eb439c83f8896314145e4449b99ee2bf222bcc6d1a4e2cca1fcc9c1269e32c2012c50d004909d605e9284804b09d401282bd819205262f58584804b09d40128149058909d613a802500c22f5213ac2c5004a09d215dc5cd09bd09d617480610dd656346be812d02934c5c99a87d3111e17f4301882b0c4622c420e950b13bd04b603085eb13ca542c42a88271f5a555c9a789fb145e14bc2fd8d6b109a2412044c0c929890096162802507c20524096808907fa184c0ea4089973a108ca468b80804b09d4162812d02920aec2b1852d270237541fe8613046e35cc0818089012e119408e85b30b5600946b980ed0ac6188c6fa8eb310a6205c5f8901712450aee57983db13610526162814907c2081c13a82bb0b3614bca4690cd0bf64a1437586db01b206cc77790d508ae18444828e6312fe499c75a42bb858a052415d827507fe081c29785b30bf64a14433890501a641a45624149825a09d416282bd0b3605242d583fd0c2608dc6b981030112025c21f83fd0c2608dc6b98103011217ac1fc888f0f2220ac310860114fa28fc8cd83df0f62055c20a855d009e0cac4cc43f987fa184c11b8d73020602249a786db2aae425453a871f07f1106e3008a3d0df2214c80b88e287f3060c2ae41498ac616ac53681490cad0af615d812d04ea0b1430883ff057a35cc0818dd5046e0224019c097023a14bc2d9843f1dd63c0c7598df51da22b143b180330b1e126c77c4361aaae2bfa15ec62310aa3eb45fc42bb825a09d42f582c507f24e0430885250e721bc420d86230576214c42a8fa5202e209c7d6858708521bc447180ed057a0d84258813b017a1b6c696441b8b3614bc2c78657088e18042628a3d105e13aa15dc2c5270204b431188551f5a3e940d8c41b1aa104b615d85eb0c06188442a8fad025a16ac4628d110eb504b615d85eb0c0618844298fa9044606c40968a988eb713bc55d44ab8c06231483b9557165906c616282bb0a4a1bc439c86110bd6180c31088551f5a214c80b820504ea12ac26288e309d603b4223875b037206c48ee85270b1e243c0d9813b09620502487c7390a4a0b1435489848eb71ce442244ab89de3e9463742bb858a243c2f586030c42214c7d483f70452061c255859b044618441ff852f2202219c15d8d110eb50aee2f583f711ae180c31088531f5241d442a8fad1d6a1d8c86782ba8957166c30884aa921f09d448782c4857b03b40a182bd21663ac2487c5eb07ee235c1ff890f085216cc1b0c361057a3aca487c6030bd61884111875a8caf16ac548452d8a5a2b022c3d0051755106e1ed8aec85774cd49a78c3c84eb2a6c55082c50c2e184413a83e10836147415d441b87fe14941f084151a220e8215dceeb0bf6195a13ac62310a6405c162861707fe184435f8275156e14746b9858d046e03b40818587011235b448786f111c6305a13acbe30a5e188c1628c15083609d442a8fad0bd63ac45fc8b0f05760af446b475b90aa3eb44298fa917f241d4aab8b1288371d8c31188551f5a17ac354898508363ac45fc82bb057a4eba20dc6110bd61d6c6a6841b15d11aa61ff83931326490c35490e4982b185c28e4bf9aaae2bba5f1cbe30c2e0b1429282750a3a0afa5f1c5250c462c3e42a8fad10a63ea409688c495db0f5457a42bf9de20afc7584ae985c62e0c578862915092b7eaab8a70958b3acc15f8efc930b17acaab8984956f14747754a9b8c2e147477b441b87ee106a4bfc97f0b1d28fe53e8cf9156d10b63008a3c8397072c216478f90c21e3a49dd0c312751b3e2f886ce92cf17bc4b34a3d8bd655824eec51913b90d861b0928292af1c344ab48fd8a3223f2197c32f264d108e300842286670fe4199467180c202a2128c06704a110ee338843a886b047421a49f1a33e0a141fd93fd07be36b24eec6032715276e1f8900a93b30e24ad541c587c607124eac3ef07da31da4e8c3ef07e22e6a4e7c64d14d927360308a34937f16ac1c883f1136717b44e642c5937e0b144d982e7191d27361e7801e93930f3c2f6844f8b56113a4e3cae50a0e27c2162c5050589270e2f783cd003d26fe28682c4937b057c85744e581fa13924ddccf918a526d62828b5693670b144d5c5050a1a336a3c0c6db28d51b862f785eb16651b663cd9059019a030c36c86e10f0126961e68f9903964e7a371c0dd1ad50b1637182c513562a641f889a4858b0b144d58b70936354944d7c601173926ae17386e292530a1c14484ce8fa34cd462147af95b641dc65f40078f5e001a33ac67517791c561f183a30fa119d631088551f5a209c36d955709de34b457c867517491b8e5f582c50dc61c5466d8bbb2aa241d238ac2c50bd61c4c31088531f522dd483a8c0e8e2718043018bbc8dc72b6c56e8a8b0bd60fdc49945858fa64cd437185cd25550c7e56d87d315610b96a768b46858b0b94162831f0bda2afc64786010c42217c403944f270231da18fc2e705890b9618f82c50e260b942c2871518660bac99a8a43112205ac4039381125226ba38ac5eb0c025584429885f202e201c38a87d313551616555858515810b9618f82c50e260fbc4d282e505be2ada172c5eb0c025584429885f202e201c38a82df155e139c1728aad02d6279218fc2c5063e1c4a4d7c42b289e31a24d5d44f18551c4e38982e7166a) (ReplayFast.packedGroup 6 0x19345d9423f80be08fc1fc865780c22ad42118ae487f3017c11f802500422a3c301958b07f200cca8f8ab487f3017c11f83f9156a0094010899d151d0fe602f85ed047e29ec0128021151e180c1ef958b063f1744310423f804a017c11f802100c20c7c1778bde863f00841fc423f863e018402f8657171608fc50b465780be0c7c1fc80610c0600ec5ef43f987f2299a18fc02500be0c7c01986570962141462e88bb936e568a32bc025063e00cc02f88bb0cae2e2a45dc603119616ac31188531f5241dc45d84231995232e2d5862310aa3eb42f68fa52a8a401461d431f863e16ac02f84b10bda45dc46585ab00be17b425886030c3e21547d680250a0a2d8c7f384df19610c7e012805f121e2bf45e4950b0c02215418f83dd1f5a3f547fd8b8a921f017c01286030bda188442988551f5241dc4878ccb16962f5c64c83dd1ff6108c623490f89be3eb42f6890f200a2cfa487cfad17ae3f54a8c8c3a9197141466548bb971641dc6234851940a349c526484b99324e345a5449b95fa349c5d441af835e2c8a18fc49b1751017e18f805f11f90c7e02f831e8fe70e143f9482f93f6349c517405f80be184c26c80248f272154216473d87da2492096c3cf2a49017e096805f1505195eaa2888f1056108c32b862282d705ac07f459984ea34b2096c12d0a1a0c7e03086170dd60af636d94e8825b017c096958b057a17ac301862110aa3eb43c0831e857b009402f882f025b562c30182bd004a17ac31088551f5a1e4c09642bd8bd6180c012958b0c422154019873d057a433ca6e84092286209c14289f1017a036c038885102121bf4689906122a216642f18d7f0da634b455242bd8bd6180c310885507be0af239ec5eb2b16188442a83df004a137c15ecffb09de29d2096c7d315bd017e39e850f057a017c030812d16dd1cf6096805f00c21434a8588551f5a532a096c603025a143c3e9805f00c204b430185eb0a1e188442c886f10aa3eb439e86030bd6143c31088531f5241dc36d89dd01e2312239ec50f0bd61ce429286f10dd61b6c3888f0f0e7a1d62096c05f11fa017c30187d300c21bacac68d7d0259204eac68eee8c8740145c14451880242ea0ecc9f7019e282a02fc5eb03b2017c28686230c42180432b435787ce03747f887b70dc9017e42f880710aa3eb4425881303b211441ab80250812184430b877928ea1dc4398805f0c861ede1f3828501ba251a321c7b7289e2e143218bb490970d5c22881d91176212c42a48bb8bd616ac28687130c350aa6200820707ce0a1406e88cb1fe22264154810502120c0c4dc802290973eb499a884a91630414084802283b317ac301896f03b221547d685eb0f0107661ab881308a2180c2f581d89133100410383e7050a03744a8486787ce0a1406e89b911964bc47f8484589de328a3e8c7d309de30e20ecc85310aa07647d48fad1ad641dc06e87d083b3214c42a8fa91f5a41dc8028c9483a70f340ec8967273e1eec0e9950683b33e641e6896703b24e7a228c357108a204c433845110aa217c3de880729860bb4578864d1709219e30185cd0c0617ac429885510be3ea43de88070b5641dc172865f05da269458e484d85da2c6a422c3570c2e205c012482f8c2e205e3bc84090c220a14149811d1b0a22ec9ac83e3228636f44a3825500e20abc7578051265e19dc3408e011e163b64242923290270d5c46047b7a66a53d23d8d073170d0d5e1ab80250f2734443c947978dbe34b23c9c3fb0852081c29785fb250a1d2c48280d32682042483482d680670a1435480328eb73e9414280328e970f8494290cd03651aa606e89f08b9b17ac4b7458583120fd44de4545887a1572296c5ab0a1a2262279c3db09cb180ca9244df872653721abc02506ae114442988551f523eb499a934f2aae2bc458d860320ee3e9458e44c98db60aaa1abc5ab233e433c14283df07f6185c228885310aa3ea47d68ffb269e0d5c4f8914301b601c44288109265e1d8c689814300ea01e4422851c86af17ac57a860320ee354436d8b39074e01ec3a5835688a316ac21dc50d0c450b16286907282d701c44a3403387c2037446594892a450096012803300c205ac6188a41157e08fe28c892e82d717b40b541af9a4e30ea0b5c2c5004a00cc0b588fd0c2e148c0d78613083a018411f82e907f3108c4e6423f94ce31746a28b62835f045c5e49595142d05ae019802507ee23f446b879301fa299a019c025058a00cc55f8c8f0c021414a85885310aa3ea47d6823f18ee05ac83b8b9a82d70ffc30882371ae606bc27a8fad269e108c6368c3102d6094c67a8b32847f1ce4292934f0d5231b2019c5ed004a0b141fc8033151e2b947d088551ae60ff43098237035e13d47d6934f08462b2c55a816b04a633d453d4033858a00941fc845116f216ac28286010c3e214c80b8d7301da185c37c84f109e6130c26493811baa35cc1fe8613046e06bc27a82090a5e241401982090a3a2adc758853d0a76151411f869b1cfa3bcc76787210e4610ec409879688a32f246b983fd0c2608dc0d784f52702332c1c481870b56137c3db885510f2077c0f0950b02ae01f427b8697087e16cc26084510ab9137e6b983fd0c2608dc0d784f51f5a55149a78c5d1962094c0b58cf516c50fe61fb83f92b1624cc57243f987ee13942d595a322ee)) (q (ReplayFast.packedGroup 6 0x138c67e88550f7a3eb4193933509e62c9a193cb0119f22e3a02fc1d300420c9c02f83410bd617fc2d0861f10aa3eb41aa84fb0fa10d0662a8ce10c020d0201ac6df0069017e2a5805e89bb1b6c77d405f80be17ac2ff85a10c3e21547d688270eb61b6c2cc858680bf00842718cfd10aa3eb402f432783a617ac0108327145217fc2d0861f10aa1ef47d69335105d0c9e0e985cd0bd60084aba91bf01da13742ff85a10c3e21543de8fad0c520c9a26ed1bf01da55d426e8793087517360e985cc8c53349c76390588b9b00842e686288c8317fca9246298f6e180c67e88551f5a555c3ea4573a66a2bc221dcc63262e2da2193c85310aa405c7d6885b13090886293822080c744448df894100c608620e9c3270876074a228c2850216205c8d3443b9a22008421d85eb145216842ff861f10aa3eb422844ab90fe35b2228d55713f110ee2f5843b0bfe168430f885310aa405c7d684512aea46fc0769557160e1c6c5894451887617ac2d085ff0c3e21547d6845122ee2fe2228c5eb0b4217fc30f88551f5a1144ac083a726551146aab8af68877008421d9575095510ee01085730b5610ec4298855202e3eb422886292aae2da2314d1bf01da1c6a2fecccf0c021cf22b9c021095717f42968b0083a70c9c2f580210956074c1f385730b425234529917714261766205861503a915ce44b81d289570c9c25585730bb200cc2a585eb0bfe168430f88551f5a1d6ca298a0e8bb315cc32095750b9b17ac2ff865712dd15ce0108a292aea138c01985eb19fa214c42a8fa90f7a15cc83b85d889570c9c01084ab0b9a523431444ab864e00842e685eb0b4217fc30f88551f5a12ac4b791bf130a03b42f585a10bfe187c42a8fad10a6405caab885ba8a60cc45a044ab8bd616842ff861f10aa3eb44298fa9004a12aa2e6ca29291a17f43db91bf01da137442a85cd0c0232dc7e48b6889bb17ac3de8fad09ba106c22847b796022eb47cf81b08bfb180c3db43278c2e0c9c2fe86e3859e361426f87788bfb0c9c2fe885b0dc6288242dc5fd064e008460885eb0b4217fc30f88551f5a0bf41f184050c2e216c1049197118323ec3bc8d9a90b717acaab885a86f70f8c6ab8287080a0bf4104919704aa094c04e81231ada0dec8d3485b965e009457c475b8bfe17ac32bd581074e54922fecfa5064d1146aab8b36864f17ac010832708a217f432b85ff10ce13bc52446578042219c51445fd8eb6076c51480ed0bfe168430f885310aa3ea47d68d2b0a96216a228c02108a2074e0e985eb0b4217fc30f88551f5a195a228c327004211442fe95750c8117f62f585a10bfe187c42a83df118217ac2d085ff0c3e21547d688531f520a141ef8405036234ac07682d312b609c4038800f0606022a228ca2908a217f426c84e288a3173442a8fad08a1239e1c78a488c5317ac2ff85a10c3e21547d6854b11cd0c9e01083270c52225ca4686611491225ea468a288c5318a42f5854b0042225c2d085ff0c3e21547d688e790b600944734897945218a606e9284864f008431483268c8317ac2ff85a10c3e21547d686612aae27fa314c6410b4217ac2ff861f10a6405c42a8fad0c52195eaab88968c5310141ef91bf2222105407683651ada1bc4471934f17f9074e5ac8ca50b56074c3144327864e13bc5ff46418c82195c4b7c5eb0bfe168430f88551f5a06c232bc5eb0bfe168430f802510aa3eb44c246418c82138c2e6464190a621547d487bd0c822eb49c68b008c8317ac32084fb09b9190630185eb0b56195c83a84dd96d2349c65b44518bd61654320428b85161142110c5fb044213742af401f8b42007a4b3d3351869254661a9317166d24ce7d683cf0ebe007c369837d29ce2c2a492ca3119f22802460cfad1ff64d3c4ff489995e650945064817a7ea1af23dbc5eb0e7a0624286886c8e7b16545a7465798e2557459b45d99602349c5d643cb82164fe4abf4355a66a314a0e9c4fb19c1017e99a934f187d00961fb95808043017c0e986570bda074cac5805f047e2b6c012835514f6081c0108a8f0c06529431080ed10be201c1768ab50f6e22649918ad51b7a139c565435583a6017c11f8adb0c2e0ad45728ad506aa3e820e9c1d300be1cf403085d911fa16ac311885f100e205ca8a83cb05e2273240bca5705d6311a3d7c52f12091cf602f81d30bb208fc0128617102e24922f4c3ed07e22eca0e9c1d30bd2017c11f8a5d0b56218431189b718a117a60128021047e017c5dd823f00be074c45d8c5083a708fc02f80250ac619c40e980211775074e0e985630ce203741f3823f00be16ac30185d9197e06241fa9177071217a49ff93e08bb308fc46043f98bda45dc65f41d383a60fe402f85d9140a01841758b228bb3017c1fc806103a61ebc0e58933270217bc2ec82eb188e146439e45d994ae1764533493380c2285c5c593711791074e11f83f900c2017c52e8c5116aa4dc466d41cb879a17bc30183f103a6187c00f81cb296524be2828b628f5f0f2c1e68b2287f30fe4012810b277e017c11f87af119624961768c5d188e1804487c3ed1391232e628842319b51ebe203810b27a606d49df828527d90fe611f805f0c2e17b43bc907907f21ebc258950a8f5f180c4b743f9847e017c42f880707f2217c40388531f5208fc02f860306ea1eba1fccbbb15fa) (q (ReplayFast.packedGroup 6 0x8430b841f01521684212877901d6445c399843b057203fc47e8523068619947c08f6f0b8a10f42328f5b0866202c3ed83ad1e76346c1b18f1e887717fc33089c907de31b2212c6611941107e1938083024510661938615083a048a193c1231a220c9a1d6c38f07223282193c5ed0042017c091841f084a03cc42a8fad2a8a0c9c5d48bbb17160b9c1d6886717350c9e07988551f5a214c7d4812300be2194193841910ce336ca268a5c883f109466e8bcb196617b41f8842b100a20ac20f4425868217b407988551f5a214c7d481cb2b02009469583a701da1d7c3308ec703b631b21a0cbcb09b632ca0e5c661175106be3008cee8247017c01085ed024606bc079885310aa3ea47d681cb16aa219457e8209062a55141738b23059e2cca0e5c5ed0042017c09181af01e6072c1a088570f1a21547d6861720b206c420c83910ef2445c395870b29291066aa28c50868317b4010805f024606bc07988550f7a10620e5c5ed0042017c09181af01e621543de8d271f5a214c7d481cb07b6416436e80f310a63ea430b87791b0a0d0416788cb10ca2e2a1a0c0f310a63ea42ff832717762744227432790ca009463f41cb9942219424d41af8c2e33745b281cb17963f24659820919ba0bb462f82cf00720a2446041238bda101402f8021084a03cc42a8fad035e082421d83dd05fa355c24a954516460d041939197050e060c3938123013a270224ac3dd05fa0e4c4c3443b8bda008402f842501e621543de83150833349c5fd41af8bda008402f8425035e106457e802509be2cca20cc2fd07260f74a6b80f2835f17b4010805f084a03cc42a8fad0f7a126cac08025074e115c21d8215017a55143af8419035d10ee02f8314884b17b45b28cef0b563f24300861f084a32ca20fcfa119dd0eb648882f1142d0d861fa872d083d0c563308b3e8553313c67c8b52844326ec5ab41ad853e0e7c744408d8c061612041c5e5035a040c046845301060ecc06c81b302464bfa0c0cd23062903ce2ff957680bf017c17680f2827b1f0430f40f3827a03cc02f85eb0042526c0c084950152318c1e786012aea1d2422741818bd60aa42ff861f10a621547d488271f5a219432189c9171a0f941d695ad098a13ec38f879f03020882154cb8f09c626fa09ec0f3040e017c20680210c2e0f9c154877901d6445c352948d11fa148c1b089b9081a185c3bc80eb222e1a941f382071a2204f437f828907220d6c79d413d8c2a102c142808b0df6522c181813c80c70f9c06e8062855310ec02f85eb0b4217fc30f88531f52219442a8fad01e6103401086170ef2143417384cb11720aa41ab86fb10fe1dba265cd11131510ee0798021291a02a215dc50d05760a6a079c05f01e6008421d85eb0b4212562ff861f10aa3eb43c0443b88761804096443787da10dca8a44518a4635d2225c40b04121142079c02100be03cc2ff812c86f70f8c6ab40f38152103430b80f30412102c3bc91170e560dec142810b234e0b4c0c3807504c60dbc35e85fd103e1fca1bdc0f30a1a17ac1bd860118450dee310885513923eb41f786bb166e132c0d8c37b19e903ce271812c80bf03cc0d8805e8753185420590c681e703cc02f86170a1e047445c436190fe1cec9e1871901150d561f385d8857b0a1c01c8d9e81e703cc30a841d07be03cc10482bd00be047401082850bd619c42d0850f0bfe187442a87bd08160d849ce835529ba0c8c15695850d7a44421aac5eb0b42143c2ff861d10aa3eb442987f106a90d862f5811d0ce2168428785ff0c3a21543de84df273a21547d6945316110d562ff94532a4a2ce41d38436864f0f7c22542bd81e6185420e805f01e617ac08e86710b42143c2ff861d10aa3eb442987f1064e0d541d383a9057a0d844c286db0fbe1d64596871f06810d862f5811d06c219c2225c37b072647621b0c5a10a1e17fc30e8853202e1ab21aac11d0c8219c21a0c3df06f60e4c8d8432796260af608e86710bfe17ac2d0850f0c3a125442a40f3857a017c07985eb023a09e42d0850f0bfe187442a8fad10a63ea43d8944d06a90af602f811d01e609e42ff850f023a17ac30b8523126235d415c86750bd6168428785ff0c3a214c7d48d53289a21c44224279804202a2079c0f303631bac08e850f0c2e0af2079c0f31a2203cc08e8671250a02f42f585a10a1e17fc30e88551f5a209ca2995250db60e9c6b09581175503ce07981b083a70e9c3c440f3823a19c428786170a4635d41938e5d04f2074c07980f11131074e2f585a10a1e17fc30e88551f5a074a193d47b022e43244f841d38bfe17aca92858706c106c608e85eb0ce2168428785ff0c3a21547d686570361017e0e9802100be13cc19383411a2217ac2ff85a10c3e21547d693350bd617fc2d0861f10aa3eb43de88531076405c4b28b1f040641648cd879b138a13440ac91dd06aa14a42cc844b0ce615ea225c44d08961b622ccc1870ade469c07689228b0f0e9cac044f380be074c1938d1109e616842ff80210b0e17ac30f88551f5a1434839955713f5161e30a820907ba0ffcaba91bf22224e5c0818fa5128236fc6c68573a4ca12aa279c021145255d48df80ed1a2210ec20d8950864f017c0e984f3064d14b60c6818b142113ce68885eb0b4217fc30f88551f5a1d6c2968572864f017c0e980211a22) (ReplayFast.packedGroup 6 0x1a941448654857b018415e401f803e0b9c5f341a1a91a2ab2079c6ef1a2a1f5c0b285d70341007e00f82e70cd619cc079885d0dc22ccc596838728ce46fc8888b37166a03b40c385ff0b3e1cb427d861b10a6215c9e8878d29fd19ce33580251a2229ca335c5ef0cd62174a33867310be201c3268be88ce753f4648842d192519ae0128a988ccb185c21946578b56167c561464588462aaa0d8c50d125d049e2ff868881e73f0c9a480d901a6049a00fc2e7003e0bc451c401f85ce0bc420586150c8a0184054859f003e279c88689fd1192215442f81b1100e193451d401f8bda007c0798a3b10aa34440d889fc8c8b0bc41738a2d0846290a321c5050df21cb4ab54629870e287a30ec9330e3e4b821accc29084631ba00fc5ff07da0f3c2f68385003d00a6104835900520f122e2c209081603ac88b91bf0b8a44422fec7250ea621dc43c883b1f5a500a2f2c3f725e910de9af8175086d176647882d48b9b02540f787aa81ef03dc02d82b68b0f11ec2c345c5a4ca500223dc47b126e057223dc47b090e122470945a19cfe39e40e88de88b3338947b484751c31161e7088e228afb012c2224577801646522b9c0db1b0d0d4e1a98c128a6b00240c244f39252179a0d3c1a7033a01c211ac07503fd049e08f85d50ba608dc11a83b9020e13d4093815489e34fc40fb40f981f2410a26dc10527091346181816925fd132e60082f71811131e04d85c104010e4e1c982fd29921ae488f869f123912ae1f685348937168c3aa4495873a0d1222bc38d1801113e04281f888970f2c219443d850a257a21dc5b503f10f2e14283ca8343037427a8693034224ea21bc6af03ed06a606a8071109e023c0ff419f8352067c03843cb8c5e101c1e544338ef2107a217c08f0045109627e9310883f1854205943e883303f419843f9871a426a1dec77f23b50eb60b3817700450a7610b829c86a70b9c5fa42818fce4262121c4c70dea1b5c14086c48483090412187f686970f741a0c3a1014d0cf61ea83db14e90c5612980228523231c6b6426f8a161ad4388422585ce0b8c55841e18c261bca0efd459298d054e0a9845a83974344a07947b12e906be2f986df019e33e49589332813b02743ba418d801e002414283bd001e341c97d415d9eae3df42418e2482a74f1407c412f85e22a7a091d4d11296383207cc6a720720b5a03fcaa900fe4b4437580f90eee350c55a40f980fe4b4437587771b2502fe4a783bf067902360df88c280ff2aa454f807f011a02fc097812325f229ec2fa8fd11596054c07c4159828e06420a9c3e31ff60714400837d298d02fe05f812f951e4aec07c40bf817e048e1768ab481f30b9c55f40bfa5f229ec2fa8ad5079e54547e888010e2a2b2a046ca9f00fe023407c80bf024503e603f80f905da2a5a07cc0f902470b9c54c40f987e20f3c6a8888511223ea4403840f06fa0c1407682250456061c303826f1071023654f807f079e3544448880705ce023405f9515157902fe95d8a82811b224440394c7070e2a72043c20707ce022a03fc2f113c5019641087c2804b0144688805f1622017c09180250c2e00840978c05071216842f680f310ae1ee40c681e110aa3eb47dd90590cd61ef48cd81590f3600bc3c688530fe2289405f807f129a1e1c36a872d0e425254322869106a500a62b98290804b00946888050804b0474091805f00420094043808d071206342f680f310be201c42b878d0f7221547d6885310761fc42d085ff03be078401489d9086e1cb45aa89a90af652541a990590e421c8c032408d80be048c2f6802500420144043808d01e621547d687bd0b4217fc65f8b4b28d60e444e189d5085e112c623408d8b4217fc04683cf0bd2113a043cccd16ca33742d5838907da06bc4e14025823a048c02f8021183e009430a84d9237e44440768187180a0e2402f81230b4230142f680f310ae1e343dc885310761fc42ff81e103be00a439683530af6525434d847921562fbc28286f927a100962f6802100be048c60f80f310ae1e343dc88551f5a1ef4429883b0fe216842ff811d068200948bb892715fa0f6c8cd875d20b21cb41c4815d0e421c8c1a9857b292a0784032c69b00ca11e404387990daa1e12012c5ed01e621547d687bd17662d2c82c80250f361b4c63b80bd201222ec623405180be014407c80210152048c2ff84250cc2243c64c40f981f2152c01080510152048c02f85a10cc2072a07cc05f00a2048c0108617025e17b407988550f7a21442f680f310ae1ee442a87bd0b4217fc18a8cf7193206341c486b70f350146091802100a203e48888d9f02a50c9e396898c82a746fc30a840b024600842fd8153118e12ac26740f980a21854091805f004217b408e83270bfe1684079885310aa215c80b87f110761ef47d687b90f1a0c546938c99031a1b9c396838913b241640f0815d02b20d4c2bb857b292a19ac390847909b2173c34790ab08ae141437c84f101f21b541324341831a062c5d941cb99320d2c5d4408d87f22eea028c08d024600840df805f0c2e0d042d081cb03160eb40288424875b17fc4df40518bf604743a591af00a23a442a685c51d161194048876d1bd50236091805f004217b404685a101e621543de849b22ee212a046cccd16ca2f2c0468cb2864f15f45b241238246344420c832700be)))) (q (q (ReplayFast.packedGroup 6 0x46fc30b82ab226a042c01581a31b2e1854203947d021a0eb40f581a5059207f402092af275507ae155802b1b2e042c08683ad0c2e44d430a840728fa07ac6d48349067623bc38b862883d7435c08541a383d64442015c2ab0216185c01583e528ce46fc3bc82cc805746fc08586430c2e0aac89a84e50346101c086810f075a4754057802b065614bc07387e10cc50cae30a8da906860cac9d48fff209a1382195c0a9121a185c28086a90b3a147c7b4402b865600aa354ca2318160bac5ee4643821613948df810d021e190a0d1c2fd03460e546ef91a7040204341d644e5821621f408590d70c2e0aac89a810b237e043c08683ad0c2a101c90084e5067623bc38b85b50c53485439d44e58c2e0aac8df8db10ef213922e4c62914411396375861711fa148c7c58de52b190b2690982c883fb16ec04c81fc88a3249452e433397b62f643268b048557101c7fa810b85560c2430c86170dc60aac184861904f2009414284090042562c093810b06ae194437d8db682171394228802502161ab4310885310be3ea440383330d7a354c54e44e5804200945534451855609e418486190d5200942f683e302160084ac581270c42214c42a8fa91f5a11442e48d5314ee555c56a44519ff629fa13cc02506121864155861709ca0b3c13c84508d7b273c54444e58556042c01282790c2e148c03081bf1d1e34444a489f486e32d1c1b88cc08557042c01285ed09ca17fca7e88551f5a1af415582ed0f022ad235ec0250bda042c27294fd10aa3eb435e88531f52354c7d28ad5266a2aba35eca8f266a2a12272c025004213945738ab90c0625f2271c5ff09c51aee37e873511f11ade853947e8ceb19d454242578db64cca0c1c18304ae52aa356c5ef0bd629ea091d4d10246252c47a88e48d3741048bd42d988e63dc2146c28d05b10f5e1eb85ef04250b36203820901d6445c16686fd0ca909e628689c682170c2430c91bf0216009408782790ac6101c10491110d7a1a6a28ac9412221140630b85150a02288a13cc3090c3255d413c469b93c60bbc54b4693850a3f72347c07700c503d62cf80f48c33017c2f686190f8e53f230cc05100be009400f8d1115060fdc83a8a7d11c21a4a2e4c5ff151e54941ed868e86c3354c0cb8fa910a64b54a7e85c90c320d82349c59f0bda19aa347cd1114d90cce5458d5315a10aae558951f0a1a2b6a02fc01f06661a3c4398b7d0c0619cc02f850d0db60aac6888a7e8d230b8c59341598c060562347c33310e60082217c095085d1a2612381fe8ceb108c5484673804a2b9a335c3db0c064ebca59861f106a03ca32fc5ed07ee180c9d7861f296603f442a8b57135a1ef41ed80f28c3b050496d814489cb009454942b7aa8a2bc207ac5ef07ee180ca5993af0c3e016c07a88551f5a0ada199c05106663444173860300a213942f7801707b6549466d44e5878e2d5a15bcfd5056d0aa61548cd286b341d4282936c8667007c0c8c05105ce2dd2028c02918da00a40288b2b07b6007c2728b9280a306448178050832300a41ac418f89ee05020b9c2fd07ca05cc9a486af09e100a60288873005105664db861e81e7016c0ac82128053007c028887d066600a430185ed01e616a430e83f1079e258c114822b2a4a061c0bd818f072a0d14643418f838e016c1e78b3318ee2604a8a818f10021ef40c8461d965e0f6ca928c7e81e7047430185ed0c3e215442f8fad100e03cc1f1865f07e20f3cad695150c39197e597955718fd03ce30185ed0c3e21547d695450f7a03cc58c895d079e4da432f821500b6195e05582b6866700a419986570c0617b430f88531f522154a4783e30ce219ac1ca92e122e21c7cadc8b2e8cd719c46a98061165a29140908c72866700a419986578b3e19c4a4743338c0617b430f88551f5a05cc1f28333072a4c7438f95ad212a1b6c63f43338c0617b430f88551f5a55144298fa9066619c46a98c730f0231da199c60301e60bc45164029972e00a42cf8b9f039e2e545cd8387100500a643e8af300522e041f18333172a0bf40e78395173e261ca7b4333870e0fb41994643875a0802199c9af138503ce2f6878b2a8a30b2014c4231739007e014801f01e62f9c9d68bea81e700a4028c051004217b40128abf024e562c32b861b10aa34447d688c480a32aec02f8c6c8053007c30b80290666102c30a805128ce435c8df9111272e018c081819b023e0254079864307be01c40a28415075214740f684bd009b01344b84643a37e03b4a3386430a0a18042f682e3187619ac61f40f3a222061c8df80ed21ae519c1718c3901e6329464a8ca3167617fc2cf872d0df214142f7956a80a300a48df80ed004217b40288acd024e2b3c565958b0cd71be4471859f2ac9199632993088c870b8c61e433380520ba450e42bda6e2328a014c40b00523fd433240638686470c6b64029857a46fc88880ed030e00a401083331f4a018c0128a6f0bde190c2cf8aa68c87049c5528aa70c862a721d4c615081644bc1d48d6c866700a401083e30c2e1de43354029804200a4012822484970b8c538402987ba3e948df8103081618549cb9111128200a412591bd27b50af619982bc87534ea48a543338c2a102c10491bf047e44449cb83a928c20ccc0e042bd8c2a102c10491111b420af4a47466b8816082407591172786) (ReplayFast.packedGroup 6 0x167c327400782b617bc1018121000e03b4022871300b626ac46b8621044e0fd44298855202e1ef411080ab18a2310c262892306721e7c2b78c54815700a4090815b00b617bc00380ed1356235c1d380450e26188442a87bd042a033c1098157017a088441383f707ea02ac08e81c706e233e40828109197e056419c802319ba02542cf80c10b8205e2067cca1019e30e20cac4270c41016e090805a82c717040ff415b961a048609080070622180c07683f104563ea43ff85ef294a00a41769443187613ec61e4159833a1342090c1a50c06001c07683f104563ea43ff802928862132055c02901562e1c5188c511872180c1f58380815702ac301812110c24dba090c29b14b902ae2f78249142620b43e29364800f011400380ab0f1e1c4c0ac85ef0c4221543de845126ca04841c08c5082b3039c5008b1f15f22d5c5aa80c91c71048601482bc8157001c01481590bde0c441f8812105da28dc0558a2e82b30bb417889fa81f7268431040cb975210b45d54007819609642f781630c06001c01480fb18a230e42868cfd07a621543de821302ae167c2d48c5505520ce4172886d030e125207dc6030536167c66e8339197e00a42f78603135618844368855030e16a43de8cd307ae055c24a40cb84b217bc0b186030c3e21547d680070052032c7f38c38819709642f7815902c503062f786030c3e21543de83d702b653c406080cb10b2208c07d8c0b08921ad42488945077903ee07d819526cd09660038b1f02c6180c4da951e83333ef43fa827e82c7001c02dc0450685001e18881c7033217bc1768007079a17bc30180290c2e051c429885510be3ea43de88070c4a3e64a6a939f030e055c18680bd06fa0d1428e869700b5051e67e8fa118b9001e30180291876143467e94a510a621547d487bd000e1892055c8811f41016e7538259027d001e02d8029109a25847cc94d5005e051c0b180ab000d0c4617682bb808a2dba12dc051002e328a124cb871776033c15d41e785ce01420d2c04505da2bc20ccc2ed160905e621f855d04b6013a022c045034a33fc05486170a4623f41f48209034a18548df840b02f2368405b86170a4623f4888801f2402079c29d8ef31cfa0c4475e4179808a069467f8d0b01ce102c30a80290c2e066429188fd02f20924a5681a328fa026424d883c84931bac4094045881618540d2804504920ccc022c0450c2a00a430b834d084217ec0ba8fb703324d7c023855d0ab214c4a4191348937435c0cc8da90082438c2ae42218442336a1f4c59f1dd501160d285c10c2a102c90081a3237e185c28f8615041200a447e86eb0ef2523c7c580eb021a563476388c71bca14ec07280451f190cce199802907d20694888840b04120dac922434d80520fa430b87790b890cce8519116858717b42ff898913fd0ade28c82b684ff0e0c396849a834b0cccaba90d7034a09fc63d82e3189509fe1999575003e44440c391bf01da069434a82f7070613c41f9869104060f4c9a78885202e1fc43fb834d04fe0b0c62f88e318c513c6aba8695034a0ccc40e8c35166e324464980cf0dbe4ccc414888d12cd0cceaba801f066617b434b836d8bfe2622199d111237e040c08f8095034a1a3caba90d70b820ea448641a5a6f6041c0818085034a16d41b6833286e331fc64080cf0f2d0cce2978918864f198405442dfab4e200215ec2bd1871073e2cf81ce856f141452741cf87060c9a015c17701320802014c1cf061200ac02f801f005217b4a7e88551f5a0adc184802b00be0ccc184802b003e00a42f68af100520c24015801f00be53f442a8fad2aae2e2a014c3090056017c2cf8028839f21f408540298bda042c43e83090056017c2ff861f10aa1ef401483f72966214c9d780fd039e042c0e382df07ee0c2408581c7164a0f6c07942df85be197a0e7c3090056017c2cf85ed0612042c1cc83dd005600a41fb817b2966061c27883b9082900ae01582ed06e100ae0e7802b16dd0dc60e7810b00564d1c1a1c343170d0cce2f7889329f90b36442888f1f521e442ce42ab8f7a03ca0e7c10b039e0e54199887d05da2c142f683cf07e2180c184810b02f6071c155861f0b3639ec38f875d059a18a444242ab8bda0f3c42988551f521ef41b88624839f0ccc17683330612042c43e83cf07e2073c9a38603038e17b42808507055618942cd82cd06e253f4593437187e2180c07983468557180c283861f0bde2c741558b268667042c9a386030bda0ccc4d586208667042c9a389b717b5073e184810b10fa4d1c0e381cf06e20bb4199462981e6541a166c10b02f61ef43e288011122531cad6837d05990cce1e783f10c0617b428086250a0e180c1f895251f420ccc3ff88010f7a03cc5b1450790be201c1994371821621f49a3850707b25514442888f0f2220ac184810b268e17b430186211f52071c4da83710b3b03cc114437187ea0dc2079cfa9040a08ac12080f28a0f180c58f83db2a4a3142280cfa911ed13963858f0a89c31b7c7884173872a05ca1d6c3f107b6180c102861f26d252cc42a805b0f7a1e0c32b82148687108c5de433b8c06187c42a820507b61e0c335432b8c022bfa01dc60300750b3638f8e7a811302246bd8b8a8593143c0a442ab9aa61f2c80789428517141c07888d683fb0bf46ef83ad03d70834145402baaea)) (q (ReplayFast.packedGroup 6 0xb4c1388070809b0424082809b0b8202140ac88b1087e4dfc2ae84c103564e1c33c88ae808b0134028804507ee180c096803b0136016c1ff8ff507b6017c07e95251961017e30185ef0456235c3e484f70f7a37340a2405b825a011402680510bde016c02f825b009a079a02dc3f7025a17bc0e3859f067501160268007008a016c1ff8ff516e5016e0268007008a0642026c12d009a016c08f8c1d0c060f4ca92411f8bde005a083c6030bde26ac0ca405b809a04b430183d300b65494647405b8bde10e2026c0070076016c09685ef009a07cc1b68107000e00ec02d804d025a0f4c5ce83af1735041e01d809b03e617045be861116f22dec09680070c021be42628107066213ac07684470276067c97541079ff220c2026c3df07fe105409e809b237e4444a3381030752047c34781ed097a036c026405b820e2dd4096805b020e086418485ef07de510c40088050f7a20aca7d8157007604b42f784c71f420e7419c8bce843317bc5cb8b9d04fe503410c4107861200ec8df90d70206041c140405b8b3e17fc09683d30076026c2f782a903e6186c42a87bd103602f409d80ed16e2016c5de841b17750aa601d809b000e46fc88890d70206047c06d814509ee0aa202dc3ef00b50a060428280855304b42ff85ef0b3e186c42a87bd061200eca7d815705030e74263427f86722e7a0f9c50d0961063e1ce820081e7047c080403b84fe001c0c7812d0bde00ec1ef934701e632ac7fd953881e7001c01d934707be07cc301812d0bde3f9c7fd888f10aa1e44310881b09ee02f40a2809512e900ee0f98007025a17bc154803b19aa327c7d083e30ba100ee301812d0bde00ec0e3811d079a0fc41d688f7059a3ea47dd86250e9a0a0407942a983e604b42f795bb087233520f9c007079604b42f78bc51f4221547d68fe71ff60f8c5d3418f83e604b413f81c70552180c09685ef17da0fdc7f38885111e3ea43c8882b0456206c31080ed017a063a154c0510bde0aac2cf82a885570fdc2f7833a8553017c00b8caa85370aac40041f384fe001c0f983df07fe10545bb812d0bde001c02291bf2222519c083819b03d201c40a284f706da30620f9c27f000e07cc022805105ce2ee20f9c27f0c2e10cc5dc81f3173109fe30b86bf0a261474a3142198c9a0b9c5ca41f387de0b7ca2141718b82113a0b2c395038904b6096800707be185c13f8d3f01ba255410c8171027605140b2851d07fe10a40f9895f218601cc455894f10925044158427f800e04b409e8b0b16220a6c096827f269e073c44290170552180c20c8b1284ff09fc58342a995de33fc58a429b825a0ffc7fa8b0884ff001c096813d07be0a148cf843d07f60df414d827f05522d3436d829d00f64c32154c27f0536001c09683df233e0df421e828505ee2c4c14ec5eb07aa1c949a786db0ec2223412688292ace0ab213fc29b000e10f42f6827f16c50a6e003812d087a4d1c584412d800e40bc096829b0bda09fc5ab429b825a0a6c57c8603000e2cec1f18b550bd6143467e885310aa3ea44138fad2a4a1b6c1d3909511ae1c7c076829d00be354c9708b46853b0f8c142932300f62d5c6de9333017a251a14dc0070c2e112a096c12d2b7604b414d861708660b9c579429b8bda001c1e58aff04ff4b347d0412d84fe2c44301812c852f3eb4ab9427f800e01141e78afd065654920a0c611264605043b180db01aa213c2c9425981aa0a140ce921300e2213c04794b11f45050609d9579028107f61ca81fc84930f741c94227804219ca110c59b08f5084e325829c83630f241fc41a5ab1601fa0b9c95502e5060e3938182833b036c3494179804a1ab20a4c3e12181051e317885c827b0f7c8f0403b852600ea07dc3090c31017e184805e804b071c01240cf879a56a2060c3bf06d101161e5801e800f0304301803b000e342c01480450b2a13bc58d40458182180c01d80071a1601140148c3b200a223c4158146818300ec15d40458bde17ac591403b80760114301829b08463072022d545111e20ac00385ed0076180c68580290362186c2cf8b151a160ce402287252a8a2234414888b0fde221436e83d9040a2c2c5888b1307ea0bdc99c82971a5901166858b088077001c0228d0b15de4c5c5bc40358d120802003c0450052030401a8c51170e30e42f58603000e28c428780fa800f030401a80070076167c2d48c55019e313a01dc0c1005200d461c934f111e20ac0228b870c0631442f59324806b030401a803b008a052201dc13d006a030401d8a5c827b00d406080451776284c06482c8806b03040038617027a05e4375803482f3167c2d48cdd019e334a09ec00702ea453406c813d019e22b209ec029008a03040bc85ed024204f20bcc5ed1776328430186e882b719fc39441498f1e1f4c0a486030192284a090c5ff0c062efa060c17901820c4430182ed0bd604840ad83f1110104862f580c106220bb4090417981820c441f882ed005228d461d94430ffe3ea46c58c5c82b710b4310850f146d04860148a2f2a2e30f2060c31105da001cadd8029079e0fc430183471f5205d48a68625030e030461f83610b3e30dc4d9815906fa06cc0478436819f05d469780c1229a10fc069884e818305d42da852f043a45340fd81f90766034c04785cc80b717fc02d40ab8bfe17ac286898880b7) (q (ReplayFast.packedGroup 6 0x18f453486db14d6148c27e946480431de401040af8002401a030cca700020bc4528405380023652022c78d0053168c91040258dba1b6c6284021800218f4530401f8002338a00bc28507c6256400282ac800f23342c94001803e001c01484092286042c02280170002018414283e30c2e00940104051aae6295a010c021003e001c01484092286042c02280010ce2564c17888531f52287c6a98a088043007c00380290812450c0858045002e0004030828507c6185c0108025841236ac3bc9135290a03aa010c017000e042c00080290ce2007c2049143008a00942f685ff135618844298fa900422eec57c9425142501161f1839503d607f417e91d91bbe0c52012c0070052005c08580010ce217fc1f1801f040e0b3c2f689ab0c42214c42a8fa9104e00845dd8bbd0db634b405e811e8043354c5298cbf198203c436d89dc800f01140128021000d009633880070bfe014c1e7952505e22932010c2f100a60bb45174007803e014c00b8021174a185426c8053002e00845d2801f1492014c00b802519422b1ca12800710322cea010c04500a6005c2f686031492328c14583a72a4a328200fc05300a20b9c0298051003e005c010800101f62e9456385ab06b2328a010c02500a6007c02880cb002e0084090867113564b544298fa9202e02bc6ae891b177a0cc45dd40218042018400340af91e6284a029c0530b564d3c447882b0c461c941c7888b0f1a1c3c3ab4053808a03f402285ed000e005c30b86610e4a02a4029837f056a2abc17589ea80a74d3c447882b000e005c4f6805315b9005e022801707fe04b403080f50c2a049c26f934722864f1c28a80ae824f04b407a861507be0ffc0ea814081eb005c07a934704f103d60128127056e04b403080a9002e04fc0a080f5150e2b3407889dd0db62b2a07ac127056e005c096806107fe185c21490190a46167c07a8eeb0dfa1d8c0f681f500063a3c368857122f63b6a0a0c017024e04b415b8061015217fc2f6862110aa0f7c7fd8b08827f018405483df141e27a41b092d5148e21544a98ffb058504b60938025000e00a455684231599049e07e80070cc208fc05440f5850a072a065c029000e2ab417089e8802f009402280cb003e03f400b40cb802e03d40228061024e032c0284127802e011403080a90bfe03d407d85ed024e275c28c8989150d049e02289e1078e27ca07acd0b002e03d4093805081eb005c174800101ea27dc1e38a0681eb000403080a901ea2822093c00101fb018419340f580020f1c45980f4802f005c30a841d027e011407e800705d2279207ec423000e03f46a289f2802f001c096813f0bda049c0038029002d049e0108126802f005c566413f800e1914560412d800e19d2093c007019619841718ab881830304136411f8bf6372a083c2e905de2f52082c8c70bcd03f61258a72819f106481e85e48157117486d80730465017e8ab845d00b701cc09d40458002009401080450c06016c113810b09de2b3a02dc0250002042c02f80010216011430180250cc2549402d833c80bf1984565405b8b3e0b140d04045800201140128021152617fc547810b09de2a1a022d57500be152c0008025008a0084093805b09de089a02fc0010216008401280ab2aea0004012804501fa008430b86152222102c9cb8127019e017c11240ab951e2a4c0558a8681fb00040858021004a03f45638a7515962b3c1e6864081fb00040108025024e13bc55140cf89de2afa065c6611585017e377814b11f606cc37783e711da25b446f405b800200940d28021024e05e44c4404581f6007c543403b83f607fc0478084800304b40008007008a0a1401d861700b60f7c09e92bf233e4d1c1fd87e900be032c30885bb0d7625a46db81410ec604142c9884f01b61fea065c6030bde0f6c7fd952510aa53f4659405f825a0f4c003804500b64d1c01d83df050a1fa48cf85ef0b821fec05e82150f8a22447f3405b8002180c0968007008a17bc02d805f07c626ac18f405f80b6000409686031356041c2648ca080b70004301812d0076026c1e683f1019e0e1c02d95251809016e096803b01360004003804507e2033c1be860308060c12026c401050a026c0ac804d00b50006003803b008a00049a383cb03e6467c1ef8285025a17bc3f4805f17522eac26295570db622342e0931f0ff5017e003804500024d1c01d83df050a1fa41e581f3233e0df495f813d025a17bc2e087fb017a036c06a805f019603f40e78bca81fb0bdc0e7829d179d032e1fd86110d76213c4bc89a680bf40145da8bb3111a131436d92a88003001c02283cb050a00ec04d800100be2e940ce8409228622c40b293f90b8252fa02fc001000e01141e582850076026c09685c10812017c065819d02f6450c45893f903f1032e5d1864d20e2032a02fc12d000e0f2c2f7833902ca2eb4a7e88550f7a3eb467a8f991f7647e46af4001800e01141e58001177a04b47f3888f105610b45dd4001808a185c3bc805f025a001c1e580010bd25112000c0450c2e1de402f8409000e04b41e983cb050a0004169826301fa18443b8872b069e0ebc5da40fd87a603f2000c03b0b82011420480070796026c23281c7023a041408480851c0207e40008799202a242c07e94750df6093a07ec4e32a49017e00383cb20f219845be405b827e) (ReplayFast.packedGroup 6 0x17dc879852f0b6205f428d89050b1a3f5c83484cf0b1e19247ff91b5072216b46438fbf00ae2cc214bd1bf0206082430792bb034201fc2fb90f30a5e16c428d89050b1a3f5c63e9069099e163c2d691b50c923ffa10bcc872b1e0a5c41841a1a5ae4aeca3391bf22221a3c081819b085e068495d8217083e1ddc888819b237e040c21780f328ce183c63e87dd0d2a00a409a825305da30ba0d0c51b0341085ea338419042e4aec11181a50892324210bc60f25721064232946722221a3c96b92bb0c1e088c3ee85bf09ee069463b8c910d6a1cb42d182171ee910662859111033646fc081842f257603cca33868f08164b5c30786db083e1ddc20d84190fba1a5409a841d0892320401482ed04a630ca20ecc830052094c3d444199eda18cc20c441b881625b48948d6d1f3a36a437244199eda387c7b9848d09063de40e58f50861f17dc187431d826600d213ccb210d6a09e43bb8b230dd61b6c35f8f94846b4a4c11a9118824b1b6c36e8b8a816b081c09280b50639100e36787fd28a50fe61a6812687d70aa40c5828087d3102414280dd07ce07b46db43af824e0bb4145400587c60f146df800501b60eba1ebc6db1ff90f1e21781f6877f255c48487090e1e3e4a0ccc14d053a0a0414d819904fd094e1f1857304a64a94a5b43bd84be3a021d7c3b326890eb60f485cc86871204404884306850eae77c85691dbd000600084ca86a700041a9407f800201fa1c9c0012b0d0e36000953a8703000438e437f800251c21b8c0011b850db6000944686d3000483e4361800232121acc0011b390d3e0008db2869b0004829434780022a521a2c00119e10d0e00085ae867b00045a8433b8002327219bc00119910cce0008cc286630004633432b800233b2193c00119c90c7e0008bc6862b0004581431180022f32186c001175d0c2e0008bc085d7000457042e58002337a170c00119b10b7e0008c4085a3000465a42cd8002329a164c00115ad0b160008a808587000457142bd8002313215dc00117210ade0008c648557000463042a980022aa214ec001184d0a6e0008c00851f00045fa428b80022f92140c00116fd09fe0008c0884f30004594427380022d6a137c00116c109b60008b4484c70004610425b800228aa127c00116d5092e0008c24847f00045754233800232e2115c00119d508a60008a64844f0004657422580023232110c00118b508669af817502b216fc06986af085e07e210bd2d31b523ffc7b586331ee103060609066842b16f42ae41fd8bf609ca0f9c60d0f3907b614293f71fe104162ba872b0a4e04146b640078e72001a067c609019d07ae39a922683cf079c58280c91621079e06280c717bd07561688e3c839f000458b8c21184a1f9451541b180023afc6f68e8903fe074403f41ab8bf235020b0c5f5079e4264a7583371fc61ffc40086d50db61ef48cd816106161fdc05680d10f420b9c3be40f781ee08a20d2cc8f25762f22014c2ed0051060603991c282a74b5c0e740298002054c1c6802903022db47f3819f11222f4c40390988303054c014818125760b9c5f94181871a1c9458a8fe711162234448878d10de201c0d89099173e102430681810d6a1d445e5872b0db61dd4378826e809b3a3432d8002808b026c35f402982a601140cf80010e4a0e34a3881910bea3f9c442888b1122405c3c68807005206c484c8b9117422f44302804d09ee2f3436d84c52632069427684eb01da13fa0d2c56f0ada15942fe404d80020e347f38891100e42645e881b117422e445e3888b0fde1c941e4804d176e2f3499c86db098a13f469189d28323000458b404582a61c941c6860d008a3f9c442888b11221fc43c68807036200a40c092d7257644440c3884718ea146c3ee41818c1a0e347f38891100e426444587ef0e4a0f243ee84f70a362f0c5e286db098a51144e983ab030101160a98191008906862e183a9097d064695d8725071a17dc45282e703490116392838d0792068428d81ab03222bec022888a83571c941c681ab0b461ad43ab88791f5a514c58841ab81f62d720d2cb311666168c35a92ad2ae5067eaba843282a700040a98b431976067c5d692bb05ce31c20cfc5f5079e071c1f88cb7196618240d241538002054c6208b45033e112c5d7419f838e181c090819482a7067c0a981ab25ae08c42df91bf020604dc0e7c085031d072e9d490ea8357183c3ee4153834213dc28d85bf0bee054a0d2c2cd2aad054e2fa8203034a2eac5d48ba70c0a1b6c26282e713a6168c35a844926322e4c218852702a6155c77f8f70834b17d41e781c707e2181c166955717f5068630687dc833f18340cf8af525760b9c595419f8c0e08142df85f70fba146c5a08b3f167a17c436d82e7098a168c22493191656149c0a9807b1fae3dca0cac3f10bea0f3484c89db05361ffa0c8d30115f905e63b1828f042d05760d585250e7219b2072c0b301c905360008c1a82831d9c39c9486827f00046dc412d8b0e0884096815d08fe3d72096c48b1ea9049e0008c128243000422b8c12823f000466c838d195d042e77981311bf9021e0a6808681fb000431e40eb9a2203aa07ac60f094903ae075863f00c103ae07582f101e903ee2f88fd081eb03ac8178bdb181a358c60740eba05e032e51082ed14310186685800100c2342c39280010ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x450c45883e3204607b405e896a80b30674204914311620f8c81181ed017a17d413d800f034a0a1420483e3033a450c45881ab000a0afc81186fd03da02f4169932f00ea0d8c0fb8cbf0c121e6c3dd8fa920ee354c03f8cdd0b72016412c41f7834a0a1416983e303be468c1be82890da601fc157823503ee095438581430c660cbc35c8dda86c70674204914311620a1416983e30356001403a91a7204607b405e88d886c317d413d400f833a10248a188b107c6408c0f680bd0df60d5c007824b16ce09ec131400f833a10248a188b120461bec1ab8190800b003c002435da22201bc8df426d86ba0b341e6826c86bb0f241e98272863b0a048ff824a827f04fc093430387ea08143fb827d27bd0bee20480ff0bb10b667d487ff11d504ce9538095026625d2163d11f13950ade04783ac84870eec1f282d90816386a0d2c77702d74adc0acc3fb034a00ce019877725a21bac16e8f10814f0ed4962403b8b86106404d831d028500ce01992ed07f640647d29421048500ce0b58fa50ec600ec1b18397139600cc121403b82d61d8c1fd8415076a0b541b7842909b6029c3958fa502b2064414d8725267a166c01d4159a33e0fec2148242814f0adc1fd837d082a0ed415f80a702d61d8c26d82d506de056404283c6856f3e9413ac29b071e0aa20b5d50f04ea0b1c1cb8fa508020adc209816b041e090a15bc275041e0b1c1cb8fa525da090a13ad50f1f4a00cc0c8416b850a0afc007808b1efe0d74181816b05a900ce019837104ea0b7c15582b707aa17c46a8888d250a20a4a9042758536098c125872509fa131413a949085f33f241a342c7814e1ddc16342dd8dba4ed2163c40121820f7c21482a4857f100497e42a5851609960c8931704c5090e14582a90322369414d41b78cce24040258fae83373c8c795846d1c0d064e0db89348193031c0648b04830717c4247415386c2096a010c103004102fe1f182b1017e0ab2081d57506a603361fe8615222246fc1d48193237e03b4aba854b0322092c1ed80cd1ba6098c8ba8d5109fa1314442817d202e054ca248605053903360c983fd019a3fdc0be40cd8a960644066955704c503360c9824b019a040c27e82628207066c15f40cd9ada44441b2827f0a960644101861508360a2c8df810304120ff49cb81870e560df40c983f3083a001413e83db110a1fdc17c82fb04961be407687eb058e22344379575030617d415282dd0da60a9c0a284f70e221acc131827b01860334121826485bb56f41df42a587320aa430a91bf020608241fe9397000a35b4395824b01da44440c382dd054a05140a984f7053a169c9e8441d84fe0a6c00087951fcd0ea681b85490ee9064eaba828e830718541fe934d0752060c0c9441baaea0b8c14744198136146c0a2440b87ca11c471543e587760b64243846f1c390b66245848905b10eee2cc8f69091a11dc7b5438d9dfa37ec0e88e96870b17549034379872222d21a5c52f1fad0d162de86be86830e8c01c83a485330a64797409d880a0272129c253115224fc47442979d2a37e40e48e82852b3c9c79b84d51c9d0a2660683851809075e2d082890392075c74842899bea07346f5427b8db6552caab42539152094c23f84671c39094e70984731e9d00762c191a10039091e1c6946e819f334c63e8cd5019e2ee2118c3c309e5072e35f81ca83c322bc9a941cb8ef20e3478541ab850e035405d84cd12f5068e0478095027204dc451842e834318341dd82850512234c946419f87ca488c0d591bf048e44420cdc137237d054e8df8103081606840f040f38336085c0798615081646fc2c681a32402040c1bc819f082a0f7c28e815306e21bac0a28f6d1c4e011c2368f58833703cc10b858d2222066c8df8103085e0de4a3390d72aea0ea409180470a3a05120bec2e30515054e281850b068903ce0e5817d01e604141718bda81e705f430787dd0b7e08c495d91bf2222040c0798137026a094c0a94217829a05f4605814d03970b9c08241a5aaaa0d020bed2bb0eee05f420f9381069647420d0c3df0ae626620bec77702f904160828777020a4ad40bed2bb2ab641bc8ac950e820b05f495d860f237e44440c381a1034a320464185f7093231f42d3850308921814076820918fe13142768833201e04142bd41a1834201fa0d2d111030e46fc08180ed0c1e102c9cb817d257612641c881a51912322c30285a7039654f4643821709ee04d426295730de2114c4428d6d1662405c395827b267a0d9c27687bf1d661c8414a41cba576069424c817d1916322430282970b4e0e448888187237e03b43478633039635b4395827b0bfa31ac6888b31267a1efc3908c87042e13f42628edb1d620a541b341cb8c0a46fc07681ca852f4aec24c8c89237e03b4205860f0ee6072e3788216834b05f41c8860f0bee444434791bf08164aec10481a50ee6445c6c486390c6e4a04352873b272604dc1b28539113506960be91bf0206183c205939722221a3c95d81a51926140c0e58633026a04dc6488453098a2cdc1b384311179072e95d817d034a324c28186b5093254020d2c17d0d6a1264888868f039606942818449052d069635a84990d7e088c776850b0349072e35a85ad0c1e46fc2058633026e22f40e58ef8852f1afc7b5417d834201fc14b91bf0206082430792bb2702) (ReplayFast.packedGroup 6 0x33c66b852f05c216c42fb860d01a204643ee8cd509ee334c26286db06ce4b0c7fe40cf81a20464046802f0bea0f6c07d8cd50fc600bc0468a5b019e07645dc40cf805e0234111814715b2062c067802f011a051c56c8cd501f6034408c81af1f92313c0078c9e828f00bc0468cd50c0a03ec26282e101a204642fa82030db6555c27e83671ffa221421881570ff217dc2df902c81f700bc669808d829a085c112815901a20464343808d03be053407d8a4b034a31ac6558463195103ee04680d1023205649ce8ca8811b02340a386ec811b0534110877701f6077c0ae92b5011a02a2110c77702d64b020efc14d02ba2a340ac80d102321a1c12f8ba682b305343bb814d256a089c0ac87c51122077c5d383dd029a543c83786a507fe034408c8fd5171206846c2865482b3053430685f70c7208a40ae822104560564290422b844a1eec7d4860920ee03ec83a81df0dda31aa110c1df0f763ea4655822119d108a695a814c844f053410bc77703e6085c290422582ba01fa110cd530dda03ea0efc7c5112203447f38118818f031ca25415d84b205720e2c3f51bad057612381478eee053208fc3d10e4a21ea068c14d023e1ddc068411f805e302a07bc02f0db6334a068c0d10bf21834290863881a34be4017863f19a6313c36f9404805f00bc12b40ad85da1ffc4008fa9015900be17682f1005e047c06880f7142a4be45c440f7823e03441f8935525f240bc4f783cf01ee4e7c215927b06fa292c0e280fa81ef047c97c88011f5a55cc53140d181a22004511802f16ee04641e6939f26aa003c564800f06fa047c20680290b724d740ae830481a304640178a23040603440a383f101ed051e7d69355001e55cc65440f78f4e0582068cfad2ae62f0a056c60907e203dc6ad402f8572047c10492bb05e228cc0f88119079e080c0a38a4b059e256407d82f507da19343ff88010fee1ef47d6879b233655cc82c802f015a1b5414180d0828f047c7fc880109ce03ec96b8fc913dd047e206822905da0884146811f044a0f2c21e831f02320fc4a22822707c605941a681de823f0a3411583cf07de047c4aa83e3028e046407d85f5070e53ac81d8fe3017a0c7c3698615056647542b98868823f0fbc206828d079e089c08f94452076046434a831e828f0a34115839512aa0f8c0a382fd0232261c18f87c920e90a3616183cf042e0c7c14682a3299e41e2151c2c301f60f3c10b831f09561824115428d9fb20caa114c0530451076610b8a5a811302240ec8a168513075c03f427b8316062460342798bba18da137c12707160a6a12fc3dd258909663bb92b6846b181c0c585a7071e17f208cc26f02322d4c3bb92d104f21bac2708b5c8233280c11a80fb04de096496b825f02324d5212fc23501f60ce412cc26f046a03ec30682590e7214942d8892b125a463a12cca7916be52d410b8afa846b2d74ab982ed11220b9c59088071662139c0078b3c823303ec08c840d205e08d4014816504af0b9c5f6423585e2288a08ccb77046a046412b83750ffe3ea44328b5f25f20bb462c425794f24be41768ab2823302a47ed83cf1f5624441be82f11f8e04640e28a4a846b01fc11a87c910ca306211ac3f129b20bb41e787bd0f3602f41c88fab18b232b49fe82cf05ce322a07dc257197a08d45d880fb15a64274a6388011f5a55cc6624235842e08d212bccc5066e18fc9688b49262e311211acfef197a0cdc11a863f169108d67f78cbd14aa0cdc6a292d1188903ee6628235066e4d5c07d8c96846b0fc45a483cd04b2095c11a8a5484b306bc6634257823a2d241f88205188a331c2318c75001e325c9ae8160846b375c66341f7899e1b3414641cfaa4e11120cec4092661066618682f9062906360c6829b03223f24154418d82662c14a1282aa82e30f7ca1c91cd0cee0b1a099c133205e073a099c873026605461ff8ff6826b05140a180d522dd04ce09e837d019a04cc09a81f503d2026c0b88611107d04d609980cd205e0f7c09a8151017a06060c8824b06c2098a0b8c27f051e092c000828126160a720a8c2ad028a04ec143811b00e6253c15884b50d0214742e084bc826b04cc066813d205e0f7c09a813b0aee097c4a3837f04fa064413f800105360a041ed8fe707ea221a09ac133027a47e4867841107be036c06a941b132a0a8c12f864b0c8e374c09a85db0ba6177c1e283210abd04d63ba873b109e04d418387a4826b1f6421d4133819a433c208813d07be0a140998199033a0acc06d825f0c8e36dc3b1876928720a1406d825f0c8e36dc06a91f9031a082c00a808b27da054409a910302e20604129831f044e0cdc1a8832a831b0a1412f86471b6e22c446e8143031a14742e088aa833b0f7c36992f10d0601ec006808b25360c1a0ccc285055e1b4c94e896d00f636dc8ba88dd0d0205a42ae85c10b6a0662099c285027a04ca02cc1c71cb2397c72d8e6103de0d0c72a403b8a3600ea007c409033a450c45890230df60d5c02c8b11081206748a188b120461bec1ab828505a60f8c0d58005001e069402c8b130c1a01d48d381ed017a499c2f881f715f21b6c27e807b131e149c2fb85e683ef17c412b87fd2ae5016600781a5033a10248a188b1050a0b4c1f181ab000a01d48d382bf265e408c0f680bd0dfa016411a8bc903ee336a11ac19d0812)) (q (ReplayFast.packedGroup 6 0x4dd4031811d0152084435f8239080e4dd402792d700c6222408680f5023a0a140258017259e011c29080fa80971afc1ce85bf066e012c408404f880e03d40068889021a183c11b937503d6047405585c3045e4b4407394ad009e0494053869a809f3fd494b84a7009e07944414125823a039c37584bd24fa0492055c11d080e4dd4054860f01561afc1088285233e0f7c900872f066d084617786bf17c2089c0ec8ede83eb07d476982ab1dbd07d616282fd1d99045605890c510c6045201dc03b04a507be029825a83d3003c12d41d1a91a096a079c8a501e5068e13081a31e5a15c47a041a38ad20a620b5c92d208505561e68210829f37b475f81d11d1102ee9f392a680c30204154404d897a0cda018c061006201343bb81a2811317dc8aa4059893a125c904404d806201840f481f5009a41bc8699155119e1754772404d80c200c40268059072e442c837877702d64a0202cc0612a1e00c2026c03100c21ddc0fa92dd00c100c603081e903ea07bc02680312326055416c917e806301340a7805900c207a40fa81ef044e3be401882c716f90136049809b00c207a40fa81ef063e026c03081e903ea02a4044804d093a0d7a044c1e9222207d4197825d0126026c04c8059043601840f480bb1b5221fc1ce86e50112068c3b38d7f05fe430a12ec20d041608ba0d1c60d061d022607380888177018412e81a301760c3a12ec06103ea12a41af41a3872a07d40f4814f013602a418381ef096e1d8cace9543034609742b491b484bb3a5c3808e9483473b843808ee2829f01840f481f503de1afc04d84a3095a12cc1c28ee5015201348a3821480b3053c195806103ea07bc02c8385063902ee306806080b3068c195814f0082466444f8059043601840fa81ef0272111482882b11c760adc34285e10a6610bc05d94ab00522f6a0d1c32b0a41053e0a7832b0d7d053e02c832b03ea455c19b4059865601840f7833d00b104de4c891f480b307d40f4806106560cd40f086bf0c160cdc03684a1255e463c81c845f26d6191c4818059012a04dc0d180f9112a4f8c12e834280b30cac0fa86bf066e117c81c806d231e158c111837d1fd201640a78346866f0cdc76f8ef905423b4a1a3c89501de286a1a1ce3b17a90cf602081ce866f0cdc15f82f91d990cde76e82a31da10cd62ea88af255e3b92197c49d092e128c382432b81360cac054821b00c207d40f7832f13f20cd451283f106fa015a19ac607040a297452f9557110a1b6c2f984c509fa274c21889730ff10cbe10d832f05e25094606432f85e22c32195c093013601840f481f503de0c7a0e9c1d31b150c7e2fb831f270d0c862fb9386863f182c8fa8497070a164218ec041056f17dcaa041e18c160e147c481e084f3175c13c40318c1600c4975421b80c203ac0f785f91f360ecc10d81f50272034c1c282b6862b28841748bea85b307bc0fa81e900c205543078237080e4fac8c941558c1e08dc1dc9193012a04dc27a838502a901860308395072e072c04d81e905b10c1e1d58e9285b3096c14d812722220a0416c831c839701841cb81ca860b04cc0d2430382660b7c7f38d0b160906ce057839c80c307a4030839d0726023c1818fc3269206cc2ea94a8860707a4030839d06fa049c88882810612071c0c881950c12092a030c39905360c0c030819104b604cc9d8828a80c30e6403043038606342c0c843038bea0e6414d8725013604cc145827f03d207d4a7988850fe244441408fbd053a1844975852f255e0cd2017c483005d0bf6242802e85f3120401742f58a2e00ba175c47f005d0b8623e802e85b7122401742c98b4a00ba163c5a3005d0b1623c802e858711dc01742bf88ea00ba15cc473005d0ace238802e855711b401742a388d600ba150c469005d0a36233802e851312340174283891600ba139c487005d07862dc81e08427152c02940078c22001a014c40d005107ae08e80ea835319641094105820a040a0a7c61103d5036e06d81a8802b005429a40498092053c45040318bee00c42978faf0d5615648218009260d09be150825a84830dfc1a7840f0ffe0904139826f0592536419e426f85ee09ba139c34729b20c52137c7ff060608fc05682c484bf0c2c166801f06660bac13986090b09096636d8c0c824b0ac409240fd81fa096a12bc06f05b5013602690a483cf16fc03f40ef81de268c5b840ef81de03c45f8412585ba079c7224081810200ba044c6eb011204947224253a0a248ec29f8727088a4f3c7dc412b8256378a123c39111cd056601788b7074a02940ac42438402070c03f4123805e1afc091422b83f20a2205bd32d099e02dc09d4229aa7e00ba113c6b5005d01c603886988237006c00a811a825b04b4260802e844b142c017422189ae46a20d5c1ab042f3bbc3878f0483571c2c3868eec814700fc0369157042e0f8c05080a3242606ac011421788be191ca1941df805e247c76c41d9889200ba0d2c2ef0515066e057829a825704c40958e4c82bb0de4a5741598336381470184731e41053613782a8828f12fc121802e82330a5472584d31c9903ee25d8253005d03de091802e81a315ec2e58578819f02dc420408d8b5a00be017808d01f62b6417080cf19ae16c42fb80d102323f2464f852f19a603dc2a3931723463ff462780bd02ae02fa07dc08d005e) (q (ReplayFast.packedGroup 6 0x96c0fd81cb03f1020e308893880c31bac1b88f4680a700248d9404180820322025c04b000f001c06782a8800f014c00380af05de0632003c0af00c2001c2a581c7070206fc03e83a11d11001e0418007015e047403080a9038e181c0c582750bf646bc0ab826703ba0fdc3da828f1f5234ac07681db0349020e2a5828080c3020c03081c7023a014c0778207033617ec3d784c3250a02f42018310810702c4029811d01fa020c2a5819103360c2403e81070c260ff410482ef01960f7c04591bf046e467c189819306d64794325917481970af42fa932880c3014c03080b185d20a3a030c0610e721494308811d044602c40d283e10a5e076c0f6947b04ae0452058c11d015e088c0e380b080c304740e38223015e0184058c107015603c4284852304de39f4a3d90a7030901860e380af045e014a01ac1e30069001e2fd800707c208ec27c9284800f047400380eb00fe02a405880610b4e3a42058c63f023a001c07580a90a960faa03ec38f07120cea030c63f1a220a6c39280cb0bf601f41f08f9b0a9e042a003c0070c7e342c2d98060800f18fc0d2863f0a9604741c9823b047214bca3d811712ea02c4003423b8c7e01f406586d08473342c11c822f874208ba11cc63f015d08be1ff842884430d9449540cb823a148a027c04f01950846144802f1ec907160e28e2e83ab07541088dc705123402108c2db04e634120eac1d51a0503260238144818b032462e80c516c507be1fa8d58832b003c10e40cd8c120652041c083019a152c0c890d700fe096c7e4819a81070434041821082e705cc086418383de3d840c18e2e843b04341ce41cb8136072a10dc34f28890856007817084270b9c50d42118426096a083c1070321028e22f864701460d220fac3b1258d07be0f782c3005e3d4a0f7ce210542385a0c1c2ab1eed054e6f982ab1db504160398633066d036639f810503de17e468a87b301b201fc1768b8f18be0fc40c140d99a2217e468a87b30c1a567c2df935f02ea08743ee80d902720ec40a980f71dfe46cc2ae41ef8bf2345431f8d11194a0bb461f41058c7e3044173810483d715f42a981d98c8e04ac009904283ab37141418dce838707540e182eb05c238220eacf231c0e0bf479a41c39c060a0c79240f781ee3f9409841b39af235c4017812483631afc039415f9f060bac718415d85c20bf47134153a3424b4c3ba413f8d7e04c61138e311f1e0b0c7bc412f825e38b470a82f91c6104be0978f5f05123d8a097c2fd005e3e3a08cc29504420462095c649099d04966fb81251be901ce039812b1da60a3476f412b85c20acc766410d83de049c0948353056a0434014412986b2043c3bc8914821f0d4c1c9810d801e0eba083c15f033503460ec82c901a1040e1ef899681df096c057819881c7038c081828081c7062413f40bb81ba2122055c23f049e3f2411940739db63b3c1518eec8097040c12d40438ad23baa01ad46928310086010812f00c6082400b82f1024e013c01a8fc9059e2fda01ac04f03e22c3200bc05300c6013c1428017006a183c108403581120e8c0448017020e057472c401781120e8c039805300c6013c044807f023a00d402580ab080e043c086801704a2432402195bf128216dc0e1404b806a01cc0298063009e0a14044807f023a07c494790a727aa03848f4804b029e16dc13d8e88809702240ae403580e6014c044811d053e00d4a3d90a727aa47a42de81b0806b022414f8073006a014c027829300c607c4203810f021a183c03f811d046e02ec4a085b71d7e038c25984a928f23b040258eb881c7075402181c2817704748f480e303a9012e6998ea4806b02240258369006a06cc72c81291d7900d602581b3011202ec1288034817702240258369027e04740a980bb23d206cc09540bb86d20474005800928f6005c1cd8e28809704c4027804b08120a140448073023a4a9c99791e90ac20104190804b009e0a140448409023a02eca0f860d25be41fa025c089023a04c48c591bf01de02241d1815d009639ba098c089026100d60ae80351d7904c60ae83a30429012e044815d074607ac01acde1026213dc368804b006904c6098815d1bd907ae094808903d613dc71441eb84a23962039c073074601cc03f808103ea07ac6f642159d7a04c46f64211880e4fe411d41f580e605720f5c11d00e60292070c2f116e90226010808903d602ae17880aa80e707d40708073004204747f4908083eb01cc07094ac838b38d417c8e16824b0be46f740e1823a1482055cc0f161a2dd46018c0d07b60712039c11d01c207ac0258021218a01cc05580fb8d7e0cda070c08903d6047407d80e100c60a1420492a681f703ec0448021020f0bc460780f116e903ee04481eb0096379c08e804f00c603ec0838e7105fa1afc73a4107805e0a2435f8e7281f70a14397958507624fb207ac0030e861d1c3a28ef88113033c0258088819f0c14029404b8b7e0c1402540a783ea029a055c0472191029e6f78df7054637c2025c5bf00a50086025802100c502162fb852f25d6033c2f34063823a0bc418a40218096041c96880208097012c010c2f1060a0082027c2ef05e22f6a025c0f51112043420382390c1e012c02793a9269a3e1c22080850429013e20393750096170c444810d01ea0034117823900c62432025c239080e) (ReplayFast.packedGroup 6 0xf9c103934b0c1a022c060829f0ec6068a013c001001e00cc97c902f0bf2182c01b803d0a5e16442c9886b004e4aba01bc00107ce4c0a019c001205e0f9c0f885f92afa4d6a007c00107ce17e40078f9a803f0bd400ac2251449003e000800f01be1f0a008c0010c1616c4042400fa05e001c1d2800107ce17e410f80d7040e0a1420082d505a6004446383770ec61dac29e8636800f18fc000c01f002a001c12d800f038e04a40198001051e064402581990156118c01b401f800e096ca46801e802b000400781c700fa00541cf9272802b0ffc00a4037800200dc007403f8d4e006e0029042802b003c0e3801f02060006000810e800b01b402d4001803e001c12d8001017a03740c040018002003c0e3804b000e096c7d290fb0036007c00280bf002240c4034813a800b001c12d801f00960ffc0008fa502a2001400781c721f6006c01f83290b021474080959d0275001601f804b0036007c003825b008a01a4002861d002a007a022c01b003e001c12d8145028601bc0028015854e03bc00a4001800e096c00f800f008a03740c880bd1f4a038c000870b23450116003825b1f4a007c01f83e3001e038c000870b0e0e3a5474b896d11d900060008e92803700fc1a9801b02a2007a00dc01f07c6001c12d80130016006c038820d050e0ffc191403f803e001c0f4401f84960ebc058800704b600cc00f819106e241644428fa9001e00fc304907704fd00fe0258280803f001c12d83710162003c0e3804b075e00cc375801f070206fc74a401f800e096c1d780b107f60dc403d801f01a61d2c2fd87af021207da00fd285075d00560008216801f01fc00a8001003e003c1b886eb0ef23e5c3838f94801f003c00381d0803f003c003825b003e10f44aa83e701ba23b43eb8dd30ca20ef200fc3af002b003c685807e801f01fc00788730322012c1bf800f000e096c099801500660fec13282bb0bea0af416f83db06061c941fa82f70706221418b87f71f521fc40ab827d1f7a0cc481485b5015e061c11693f8802b003c147813302f9003e1d7810d019e003c025834f03220054a228232802b0644025834f06da0a4c00a821b06190056025837f0322001c0b080cc801f033c1b6826d0ef2012c1bf819106160ccc00f82cd001e17d41fa87251fce0bdc994888511161fdc0ab87f10fde1e3413e8fbd26720c9c12686110b6a0ac415683b10ee21dcc39587350e6244a43a880ff02b61514113400f817a0152000c03f0002001c12d80152566085400086a3002a446403a8009002650b4959880d007e001c1ff912d001e096c02282cb027601fc1b880e900f60a5cab88148808b001c12d80010d461afc00a911900ea4544a16880d225a003c0a1807f06e212bc7708e63071a13a41254015800e00fc12d8033051e05f400086a3007e001c12d8033245a0f7c25c803f0492001c12d8001245a0f7c05d800f0d461ae40198277002a5434a7c80450cf63e1c292855d127a050a022c0010d4644b4916803f02220004351800f007e48b47c3912d008a05f4030824907ba4afc9594061800e096c07e83a0808b105c9ca827500c100fe007803f008a05349394045807e000435186b90cba0eba01fc353007e0004351922d225a352c1d7403f874a003e003825b001e1afc01f8033008a0e541d7843d0439011600786bf007e001c12d803302e6001c12d800f0d7e00fc01980ca807f011400780010d460d4c1cb90e502c5003e007800704b60004099880d0d4650b488c813b0026002468580e8801f0ebc00086a3000e096c00792b307d20652007c00704b6000401f8285087a1024007942d22a24fe404180c880ab0d84172403f800e096c000880d0d46012c81a8075026a07fc257851c800302d4000804b000e096c04b88d1007e19f41f1805502663e941ff8ff7224e1afc84f86b9269a0c6c92888f9012244f42ed81bf133e0f12067c00704b6003c1a94097816a033c083810d0002001c12d80b5020e1afc04b83df012201c4019828f0096046c44a869d0971041e05a810702660f7c000804b000e096c1ff8ff70d7e457c1d084a3012e0244038810b0c2214dca0385910b1e40c48a392ca8217012c0df82fe820f02d40678001008a0644025800704b60da41ed83530812003c12f82410535033e003825b07ce02ea05ac0010d7e001c12d8091000e0ebc12d874b05490116003804504b500de7e482d08003000413194170db6344414d94311e19000602a8001016204cc0c8804b000e096c1ed85f505020aa47e4829b1f4a09fc05a8885111e3ea43c881ef0f3603b401b40b581de1d7a058c17d051d01561a9800180aa033c003825b081202c413582d705aa0a2c08486dd0496041c3bc803304fe000434f86bb1e1e1cb414e400180960a0413f83f507b209f410286b91f0e19f41319335035e22140c887f7000202d4a5540b1819e1ac437880ef0496041c3bc80b10516098c99a84fd04d1041e78880cf8cee033c8e6826a819f4f8c40a82fa80ab505c07780cf07fe041c20a83dd053650c402a4107800e096c0a8828b07fe10541ee829b07060b8c13f80fd80660a3a077c6db04c5033e003825b0ef2032c765835902e60fe2065c77905360484a188f48819309b4025800704b6049c1b68353053600a412040b1850a0f7c0b889cb055e095484f40af800e)))) (q (q (ReplayFast.packedGroup 6 0x1d435f80650272020c78580731c01007609c80650106048c0858fb30ca2192405980832392116c03b936b1ffe020c09c8065005d001604f807b0bc6019409c8083000a01d4053857f00390016002807f012201ec0328139010604bc026852f21b64684381838c800b024403d80650272020c04a804d0142001422d90db2342191c328809d00cd00160418065027201342c58339045607fc002839c814314bc0328139009a020c22e90db1a16019c09e94ee80c33ba403082a3058a385a048c091013f020c35f4091810625b403281390122116c05340918106010403e807b0bc6019409c80bf014d01ee2f3807b00ca04e404186bf036501ee2f3807501061afc6ed8083044d01ce17e8ed880cb020c8a09051008e3f4c324808b1f6601cc04b85390bce081c1db83c300ca245a039d259010601cc023813901ee1c2c09c808324b201cc6fb8ef905863b7a039d1410c923ecc3238fd320a2410c334809b016214bc0908207076e0f0c032c2af29dd000604180950001018671a82ab1ec90106032806100ea01ec020896d0d7e1184039407b80ca0184a96806100ea007c04a80a51db637cc162950080cb01ec00f806500c201d47478091120e06c2048c1531be63b3c2a68e7d0392043a03dc6bf00ca018403a804100e50196032896d08b50196025806181fa01d403486d30d7e0244032852112da000403d806108b614bc0904065812201d4032809f00ca0824048807500d24a7c7f2824304560034004852112da55d40309129024214bca0481c0813f1afc026896d067e116c82181b5234d0196290807f01221afc03a80690da625b4030806500f6048422d858902d5024603a86bf120e25b422f8336805f0494017828905fa037a017cef9005e3b4a020c0411fc9014e048805320910246334852f0136022c0ea85e703b211142be800901b900ee04d808b013d00d6074809b012200ec04580ab0a5e26449e78115006a0282074c09b012200ec09b80aa81bb022c08d81d50016227206dc0dd1001031e0638825105a3ea43e281d281ab0354512850919b5035628884fd14bd01c604d8070819314bc08a407181160d2a002c0f3025e0794000874129623fac192817702ce0cb434582dd1f4601c41e181a908b20014a7781f51b4d019e079800100ce07fc0ba817b01aa117402f94ef01920e7206ac0b1010a0e72014c131236a1c2c3818f7b058638ca000c0e901e60134828800104864a7c7dc813105ba03cc0ff824302960ac40fa80db1fee00a412c400181e6013482881470252022c06b80690266035407b813111fe110c023917512da4184372813b129e1b2c1d882d5000215da06ac08b20a21b4c158914101aa1a14095813500ce15042a98231076e1cba09ac6d3056207940d392cb073904ce04280d780b6035a094c0f30dd6049e16e813081d303cc43e81751a1603a40c740f380b600ea000c0f3000104864078000823b1eb400040d981b20002082c1050001016602c800082370adc0004115a3820002088d1550001043e0f38000821b0784000410b84f20002084c1cf0001041e0db8000803b0074000410383420002080c385000103f61af800081f70c3c00040f9a5ca0002077c19f000103a610c800081c707cc00040df8d8e000206ec66f0001035e95c800081a7560c00040cfaa1e0002066c92b0001032e480800081934b4400040c1aa7a000205fd529000102ee4c18000816f4d4c00040b5a2ca0002058d2b5000102be86f8000815743cc00040a3a0de000204dc60b0001025e3138000812b16fc00040918b720002047c5b70001022e2fb8000810f183c00040858eee0002041c51b0001020631d800080fb18dc00040798c6a000203ac633000101b6318800080d718b400040698c56000201dc03101360254035803b1d7601a475f403b800201ac04d803b0fba03ec44f93b91df61c2c77c403b80d6026c036803b01f6227c9dc8ee10e163b7a01dc0010272025404d8031057e03ec44f93b920a211142fb8ea91c760ac4342803b0f463c1a036c7dd000101ae000809b012a023c3ee91990272233c81c845f01f225b405188951c760ac45ea4069857e0a8475c91b31d81019e0fd803103f10196000851b009a03dc94f8fd3001a075c121813b0eca08849ea40618d9202da02dc60d000101560ce8000807b1afc01bc5bd0001009e000808d044e3c1477c863309c9003e00085f907ce3e6c000802707ce0a1400784010fb20192007c027001e44643298086806720840fe402780024be48178037000e003c138829f073601ac03a8079004e0f9c0f8820700fe00cc2a685bd02b2016c02a4033815201840d1402780020f9c2fc8f9b0002003c01e807900ea14bc2d88ee4801f40bc03f8001205e003c003839f053e00cc01383e703e2081c306808b029e51040df836b282a40ca030d33f0115016e0408dec8067000401992f9205e01fc013800f000e07c414f839f009601546f685bd0101015600081bf01520e7c14f86330a5a3a8a025c5b1000100ce0008345006500f600083e7050a17e4204821f0fb22082019c001000e40bc007829f0736009c1f385f90b7a1dec0e1402780024be481780270b7a0292013c001001e4be481783e70066009c9c7806700da40bc003800f073600f2022cebf1d1215a475d403d8002001c97c80a9205e) (q (ReplayFast.packedGroup 6 0x13148df9111005e03b44cd88bf030e1cacac784ed0d8621fc06886f7089a08f41bd80371e3a012402e4015803628a403f85a70c0a000c5128355222203bc8df835d14622924076811d023e563c39586f10061004e00d8a25000617c436d8825110a4ccca729557017a07f450040098036000c5098205000a01fc52f800f1452181451285f1098a035480b87f10ff200246888a491f7a08d4529872b0ada00e40184009803628942f880031426081430284c50ff2149c500836707ae10c40ab80150229001602d801b0006297c0078a290c0a28942f886db098a035404a80eb1402080caab8367110a10c43fc808b0a4e011408a817b02d200640028665253a35f400485e7099e004c810802312ed003e00d8a250006297c26280d5001e28041b383d70862055c027400f8036289400185f10db6297c00781fd017a4ccc414888d200a3444524400f8036000c297804b01d601fc51285f10db6297c51894e507b20b8c445888d0fde20a49998425017a10c46b580cb022a2924123871f02ae0bcc18c400b859e003a001c01505da006c50c803b0016010c383801b1226000c03f8a290b4e0e44206803f007a3d0c79f876301e9010e00d8a19122600ec001807f001628a42d38391081a3cf41d183a5059e00fa01dc03b225a006c001807f001628a42d384dd144900f614283408077191c329803b0e6e0154206803e8077018c030400b80b6000c297800b00761cd42c7403b80361154350803b0079002e02d800300fe002c1048207018235e404680430e72017c066904b2111010e00d83cf00c6000c03f8391114e28445858a5900864e7a005c00b0036018c001807f072201444468829144a17c436d8059081a29642128431009e032c1b98ec28017000c02c807f0722149439c801d080a499c36688c7019a133c37f800b0172019407a801b144a417c91a811880cb0b0416940638036000c03f8a251f8a55ca02ac0ff00a9000e00d806321ae287c00d806328ce28a48888187144a55cc44287f1108e000c00d8a1c80c7006c0758063003627e2031c01b144a0bb450c85f32ae62244403868d05ce018c0328fd11439019600d8a0880c7006c03081651435018600d8a1e80bf023c0dc91d680bb022c2ad4049802a012202cc04b00e1014e0998c0c809f012c0644047803603aa022c08b0aad010e17880ac80330064a1340418036045a01fc0630036084c18a403d8036148402140398de213142cb400d8082003201ac05b022500a602d80288063016ca5d401b802a006a015c60701e2513483587cd0b9e4c6a000c05b000203ec290401983c600d401580950032026401c803d00621b0407a803f1b52000c871403f81ae00ac00c80950062026401c803d0d8207ec12e80f50aaa00d402d87170a861d8c0548737007e01b424e85e7008a0c1c02e874f236900fe00c80951b2100f625991f102023a3c721803f015100e6015801e803300ac2908095021a1afc00c402b812a03ca011c003286100668ab8228800b1964a2f400390e602540458005000605ec02980950116026c07c80d3016e14bc064921310ea1c9c21f849300460064106807102f1000e015817b00a6017c512808b012a016c03e8079015221f40018201072a287c4fc8a2107da015a001c095006201642598ebf1d763b042b38707008e000a015c05f012a022c02d807900a60df47dc802b012609748fa803d009e430c01c85c880bf02540298089072a3ee412e8063059e013a029c095003614840458095015d013606c80a8808f1d8c762403b809600ea021c12d00a6051a020c5c70601007e020801f0086035427b8085006e0202021c2f1144901062888a2509fa289a01fc0431db500f6045816f048900be14891be8053022c103914d11b6179c02380e4802b00dc113802f006e1afc03a801505ea3bb200ac02f005200dc35f8075002a3bb2017c0e3005200dc2904029806e0004071803d008200040d54009801200a46fc82b91ddd00260048ee08053002401486bf1dc20b147824029801204fc03a8e368013002421886bf025e00a403a8e3705fa01d47ca40298d7e00240ae815e801335f40048ed4804f000429040098cd2026c0f581090016002482191c90c8e1544083401b800203f2006c3cd13b500160578001800a020c006800123de006c02f88cf006a25b40258065236900060148083001a4ee4000807f113e009a014c0830052027c082402981061afc04181de801b020c35f8005027600bc0068029009900be00280830036017c46a8651117e0072014c061001b00bc041800d0c8e19ec340801b005201d46e0400d805e001409d80830afa1114005800d00120f04034801d007e19a435f806680d322fc8e493610ca201a403a86bf1b8101a6a708fb50051019e115802f0116020c00081bd010e01f40208028807f022c04b90ac805f001409d8083007e231c35f802f20a2019c8ba8445056200241e0808b00b6179c29c812680cf231c04584431ba622c402d820b227d00be01f80830d7e00bc0264065811a01fa01fc005010600fa00dc0050106006a030c0050106012c02f802f80ea018200ec09b0116415a002c083000a025c032813901360074a818069030500760028069012e0072002c00501061afc035806d003b019409c8083038a08447c882fd1ec100160418005003a) (ReplayFast.packedGroup 4 0x83c00c806700fe00b4022808f1c8200ec1f8839102aa0734006402d804e01fc107802b00ce00642d380371c810066015820f0031009e013802b041e006403380611c7d00ae015807f005a0e441e683f100ae3f6420780db19dd00b601d820f04460214018802c807700ec66d402d84460104015807f041e012401f805503123a6c028802c80ab00ec665402d80be00b201fc07f20f201140c5803f1d350126020805d1cd100fe05d836502a100c60818031019e0ffc1ef892103da0154024803f06b64fb2015c013005300ec02940038056000a00dc01b005101a60638002803f006c00f4067818a000a00bc01700050196070800280430084001406380361ada030c2f5000500b6016800280bf006c901405b80b624b202ec91b0005015621a800280a3006c0dd404980361fb2022c01b0151010e2b58002807f006cac2403d8036429a01dd425000500e66c580028063016c836402f80364112011c0f10005006600d80e6802b0bbc001401385e2000a007c5090005002e17480028013081c00540038006001602d8085011603ec01380b48007006c0018a2501aa297c26286db0be2003c5148605000a01fc2d38013202e20ec00480151402080c1b381af06c21fe451880c30a4e14a4295805b0036022c11882090bce01fc5148605144a))) (q (ReplayFast.packedGroup 3 0x18c00c4003801a011c003807f009a011c11185a70022018c00f80090046000c00cce5f00ea3972008c04d0316169c74d8011002f3a4403a8e8e8023003c0044007801a01340038047044606fc00880471a2206b2008c18b032e004c568400d808e14bc03f800b001a006c027400d840e01640588d11009600740038009004605b40bf800d1cc600941f380331252050402d400d844600f4017806f0021002e00480230c12127a001c00920f202ec01a804d0e561bc42d38002801300140098009002a314a004c00d1626001c0058009002d002e003801300163202006c00d0116009c01b8110801b004c01480270056) (q (ReplayFast.packedGroup 2 0x1824021958f074e20dc3e780388007004c003800300fe04cc5864007844600240088041000e008c0068085019e028c6a393c30d9a0072008c00d010a000c1118031002a2c12006c00b00062c32003c045038e00242d3818b001a003c003400d8012062c01181c704463a6c0318e68800f00240118223002e) (ReplayFast.packedGroup 1 0x14000802100c900060008085000e002c0018c0c8003002400780011ded001e009807f00a6000e001800900d21c0c00180090046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34262 : (runProg 6 (evenMask 217) (s34262,get4 s34262 0) p34262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h56 h60 h62 h64 h80 h84 h102 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s34262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z617 u80 80),Z4757,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5347 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z159,Z3866,Z159,Z159⟩,⟨(R u29 Z1057 29),Z4916,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1832,(R Z5534 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2554 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z323,Z4144,Z323,Z323⟩,⟨(R u93 Z1287 93),Z5067,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2035,Z5998,Z2035,Z2035⟩,⟨(R u56 Z2841 56),(R (R Z7472 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4385 u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1416,Z5208,Z1416,Z1416⟩,⟨Z2220,(R (R Z6341 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3320,(R Z7802 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z722,(R (R Z4788 u20 20) u84 84),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5385 u20 20) u84 84) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6855 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3990,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1114,(R (R Z4942 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1853,(R Z5599 u102 102),Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z7351,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4206,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1341,Z5092,Z1341,Z1341⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6074,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7688,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z543,(R Z4479 u102 102),Z543,Z543⟩,⟨(R (R Z1463 u84 84) u124 124),Z5230,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2249,Z6442,Z2249,Z2249⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4817 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z5438,Z1754,Z1754⟩,⟨(R u49 Z2494 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z255,Z4052,Z255,Z255⟩,⟨(R u24 Z1158 24),(R Z4971 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1870,(R Z5655 u103 103),Z1870,Z1870⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7438 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4263 u20 20) u84 84),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1360,(R Z5119 u103 103),Z1360,Z1360⟩,⟨(R u106 Z2171 106),Z6146,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3056 60),Z7716,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z562,Z4568,Z562,Z562⟩,⟨(R u93 Z1494 93),Z5263,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u106 Z2283 106),Z6594,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,Z4854,Z934,Z934⟩,⟨Z1815,(R Z5476 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2519 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z294,(R Z4089 u103 103),Z294,Z294⟩,⟨(R u24 Z1204 24),Z5007,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1949,(R Z5726 u103 103),Z1949,Z1949⟩,⟨(R u62 Z2751 62),(R (R Z7456 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z476,Z4317,Z476,Z476⟩,⟨Z1394,Z5152,Z1394,Z1394⟩,⟨(R u106 Z2188 106),Z6258,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7753 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z590 u16 16),Z4734,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4768 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5358 u20 20) u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2397 45),Z6833,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3875,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1077 93),Z4925,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R Z5543 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2558 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,(R Z4156 u102 102),Z332,Z332⟩,⟨Z1307,(R (R Z5075 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u56 Z2040 56),Z6018,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7477 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z518,(R Z4392 u103 103),Z518,Z518⟩,⟨(R u60 Z1423 60),Z5212,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2229,Z6362,Z2229,Z2229⟩,⟨Z3328,Z7808,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),(R (R Z4793 u20 20) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5418,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2467,(R Z6862 u64 64),Z2467,Z2467⟩⟩,⟨⟨Z194,Z4002,Z194,Z194⟩,⟨Z1139,(R (R Z4947 u20 20) u84 84),Z1139,Z1139⟩,⟨Z1857,(R Z5608 u102 102),Z1857,Z1857⟩,⟨(R u113 Z2614 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4219 u102 102),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1347,Z5097,Z1347,Z1347⟩,⟨(R u45 Z2095 45),Z6094,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7696 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z547,(R Z4517 u102 102),Z547,Z547⟩,⟨(R u29 Z1469 29),(R Z5238 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2259 60),Z6534,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4827,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R Z5446 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,(R (R Z4060 u20 20) u84 84),Z263,Z263⟩,⟨Z1186,Z4981,Z1186,Z1186⟩,⟨(R u45 Z1885 45),Z5667,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2713 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4273 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1377,Z5128,Z1377,Z1377⟩,⟨(R u106 Z2175 106),(R (R Z6173 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z3066 60),(R Z7731 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z567,(R (R Z4591 u102 102) u103 103),Z567,Z567⟩,⟨(R u29 Z1501 29),(R (R Z5277 u102 102) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),Z6614,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3801,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z957 u20 20),(R Z4871 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1820,Z5509,Z1820,Z1820⟩,⟨(R u49 Z2526 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4100,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5030 u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1996,(R Z5762 u103 103),Z1996,Z1996⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u106 Z489 106),Z4327,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1401,(R Z5166 u103 103),Z1401,Z1401⟩,⟨Z2198,(R Z6290 u64 64),Z2198,Z2198⟩,⟨(R u127 Z3245 127),Z7769,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z599,Z4738,Z599,Z599⟩,⟨(R Z1552 u126 126),(R (R Z5328 u20 20) u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2329,(R (R Z6749 u16 16) u80 80),Z2329,Z2329⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z692 u16 16),Z4772,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1639,(R (R Z5367 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6841,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z174,Z3879,Z174,Z174⟩,⟨Z1091,(R Z4929 u103 103),Z1091,Z1091⟩,⟨Z1843,(R Z5553 u102 102),Z1843,Z1843⟩,⟨(R u49 Z2579 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z347,Z4168,Z347,Z347⟩,⟨Z1323,(R (R (R Z5079 u20 20) u84 84) u102 102),Z1323,Z1323⟩,⟨(R u56 Z2046 56),Z6038,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z525,Z4427,Z525,Z525⟩,⟨(R u60 Z1432 60),Z5217,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2237,Z6386,Z2237,Z2237⟩,⟨Z3337,(R Z7822 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z768,Z4802,Z768,Z768⟩,⟨Z1712,(R Z5422 u102 102),Z1712,Z1712⟩,⟨Z2475,Z6869,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z221 65),(R Z4016 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),Z4955,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1862,(R (R Z5617 u102 102) u103 103),Z1862,Z1862⟩,⟨Z2628,(R (R Z7415 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u24 Z372 24),Z4231,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1352,Z5105,Z1352,Z1352⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6110 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u127 Z3037 127),(R Z7704 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z554,Z4531,Z554,Z554⟩,⟨(R u93 Z1484 93),Z5248,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2269 106),Z6554,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3420⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R Z907 u20 20),Z4833,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1788,(R Z5455 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2511 113),(R Z7015 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z270,Z4070,Z270,Z270⟩,⟨Z1193,Z4991,Z1193,Z1193⟩,⟨Z1934,Z5693,Z1934,Z1934⟩,⟨(R Z2731 u125 125),(R (R Z7446 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4279 u20 20) u84 84) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5133,Z1383,Z1383⟩,⟨(R u106 Z2179 106),Z6198,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7736,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z574,(R Z4603 u102 102),Z574,Z574⟩,⟨(R u29 Z1505 29),(R Z5287 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6638,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,Z4906,Z979,Z979⟩,⟨Z1824,Z5515,Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z7130,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,(R (R Z4126 u20 20) u84 84),Z309,Z309⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5058,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2001,(R (R Z5791 u102 102) u103 103),Z2001,Z2001⟩,⟨Z2787,(R (R Z7464 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z496,(R Z4339 u103 103),Z496,Z496⟩,⟨Z1407,(R (R Z5194 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2209,(R (R Z6310 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7776,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z606,(R Z4742 u102 102),Z606,Z606⟩,⟨(R u29 Z1556 29),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6784 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),(R (R Z4784 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5376 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2446,Z6848,Z2446,Z2446⟩⟩,⟨⟨Z182,Z3980,Z182,Z182⟩,⟨(R u24 Z1106 24),(R (R Z4938 u20 20) u84 84),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1849,(R Z5589 u102 102),Z1849,Z1849⟩,⟨(R u49 Z2590 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4194,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1333,Z5088,Z1333,Z1333⟩,⟨(R u56 Z2050 56),Z6058,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2934 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z536,Z4446,Z536,Z536⟩,⟨Z1451,Z5225,Z1451,Z1451⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z774 u80 80),Z4813,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1736 u42 42),Z5432,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2485 u80 80),(R (R Z6886 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z239 65),Z4027,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z4960,Z1148,Z1148⟩,⟨Z1866,(R Z5627 u103 103),Z1866,Z1866⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7434 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z392,(R (R Z4256 u20 20) u84 84),Z392,Z392⟩,⟨Z1356,Z5115,Z1356,Z1356⟩,⟨(R u106 Z2164 106),Z6130,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 Z3044 127),Z7710,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z558,(R Z4558 u103 103),Z558,Z558⟩,⟨(R u93 Z1489 93),Z5258,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2275,Z6570,Z2275,Z2275⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z930 u84 84),(R Z4841 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1811,Z5467,Z1811,Z1811⟩,⟨(R u113 Z2515 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z284,Z4078,Z284,Z284⟩,⟨(R Z1198 u88 88),Z5002,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,Z5712,Z1943,Z1943⟩,⟨(R u62 Z2742 62),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z460,(R (R Z4294 u20 20) u84 84),Z460,Z460⟩,⟨Z1389,Z5142,Z1389,Z1389⟩,⟨(R u106 Z2184 106),(R (R Z6234 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7743,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z581,(R Z4631 u103 103),Z581,Z581⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5315 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2317 109),Z6666,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z986 u84 84),Z4911,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,(R Z5524 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z316,Z4132,Z316,Z316⟩,⟨(R u29 Z1266 29),Z5062,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2031,Z5978,Z2031,Z2031⟩,⟨(R u56 Z2797 56),(R (R Z7468 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u106 Z500 106),Z4370,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1411,(R (R (R Z5199 u20 20) u84 84) u102 102),Z1411,Z1411⟩,⟨Z2213,(R (R Z6322 u16 16) u80 80),Z2213,Z2213⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7782,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4752 u20 20) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5342 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4758,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1591 93),(R (R Z5352 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),Z6829,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3868,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1065,(R (R Z4921 u20 20) u84 84),Z1065,Z1065⟩,⟨Z1833,Z5536,Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,Z4147,Z328,Z328⟩,⟨(R u93 Z1292 93),Z5068,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2036 56),Z6002,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4386 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u60 Z1417 60),Z5209,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2223,(R (R Z6342 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3323,Z7803,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z724,(R (R Z4789 u20 20) u84 84),Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5391 u20 20) u84 84) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6856,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z3991,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1127,(R (R (R Z4943 u20 20) u84 84) u102 102),Z1127,Z1127⟩,⟨Z1854,(R Z5600 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2605 113),(R Z7352 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,Z4207,Z357,Z357⟩,⟨Z1344,(R Z5093 u102 102),Z1344,Z1344⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6078,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7689,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z544,Z4494,Z544,Z544⟩,⟨(R (R Z1464 u84 84) u124 124),Z5235,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2250 60),(R Z6446 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4818 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u106 Z1758 106),Z5443,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2497 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z256,Z4054,Z256,Z256⟩,⟨Z1161,Z4973,Z1161,Z1161⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨Z2681,(R (R Z7439 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4265 u20 20) u84 84),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1368,Z5121,Z1368,Z1368⟩,⟨(R u106 Z2172 106),Z6154,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z3060 60),(R Z7717 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z563,Z4571,Z563,Z563⟩,⟨(R u93 Z1496 93),(R Z5268 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2286,(R Z6598 u64 64),Z2286,Z2286⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,(R Z4859 u102 102),Z936,Z936⟩,⟨(R Z1817 u103 103),(R Z5482 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4091 u103 103),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5016,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1983,(R Z5727 u103 103),Z1983,Z1983⟩,⟨(R u62 Z2754 62),(R (R Z7457 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z483 u42 42),Z4322,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1395,(R (R Z5157 u102 102) u103 103),Z1395,Z1395⟩,⟨Z2189,Z6262,Z2189,Z2189⟩,⟨(R u127 Z3242 127),Z7754,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z593,(R (R Z4735 u20 20) u84 84),Z593,Z593⟩,⟨(R u93 Z1531 93),(R (R Z5321 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),Z6720,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4769,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5363 u20 20) u84 84),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2409 109),(R Z6838 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3876,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1082 93),Z4926,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5545,Z1837,Z1837⟩,⟨Z2574,(R (R Z7297 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z334,(R Z4159 u103 103),Z334,Z334⟩,⟨Z1317,(R (R Z5076 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u56 Z2042 56),Z6022,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z519,Z4403,Z519,Z519⟩,⟨Z1425,(R Z5213 u102 102),Z1425,Z1425⟩,⟨Z2230,Z6366,Z2230,Z2230⟩,⟨Z3331,(R Z7811 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),(R (R Z4794 u20 20) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5419,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2469,Z6863,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z195 1),Z4006,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z4952,Z1140,Z1140⟩,⟨Z1858,(R Z5609 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2615 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4222 u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1348,Z5102,Z1348,Z1348⟩,⟨(R u45 Z2096 45),(R Z6098 u64 64),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2999,Z7697,Z2999,Z2999⟩⟩,⟨⟨Z548,(R Z4519 u102 102),Z548,Z548⟩,⟨(R u29 Z1473 29),(R Z5239 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2261 60),Z6538,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4828,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,Z5448,Z1782,Z1782⟩,⟨(R u113 Z2508 113),Z6982,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z264,Z4062,Z264,Z264⟩,⟨Z1187,(R Z4982 u102 102),Z1187,Z1187⟩,⟨(R u45 Z1886 45),(R (R Z5672 u102 102) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2714 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4276 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R Z5129 u102 102),Z1380,Z1380⟩,⟨(R u106 Z2176 106),Z6178,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3067 60),Z7733,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z568,(R (R Z4592 u102 102) u103 103),Z568,Z568⟩,⟨(R u29 Z1502 29),(R Z5279 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),Z6622,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z959 u20 20),(R Z4878 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,Z5511,Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z7082,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4103,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1215 24),(R Z5031 u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1998,(R Z5763 u103 103),Z1998,Z1998⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7461 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z491,(R Z4334 u102 102),Z491,Z491⟩,⟨Z1402,(R Z5167 u103 103),Z1402,Z1402⟩,⟨Z2199,(R (R Z6294 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u127 Z3254 127),Z7770,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z600,Z4739,Z600,Z600⟩,⟨Z1553,(R (R Z5329 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u45 Z2331 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),Z4773,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1645,(R (R Z5368 u20 20) u84 84),Z1645,Z1645⟩,⟨(R u109 Z2421 109),Z6842,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z176,Z3881,Z176,Z176⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨Z1845,(R Z5560 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2587 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4171,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1327,(R (R (R Z5080 u20 20) u84 84) u103 103),Z1327,Z1327⟩,⟨(R u56 Z2047 56),(R (R Z6042 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2893,(R (R Z7484 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z528,(R Z4434 u102 102),Z528,Z528⟩,⟨Z1440,Z5222,Z1440,Z1440⟩,⟨Z2238,Z6390,Z2238,Z2238⟩,⟨Z3339,Z7833,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z771 u80 80),Z4803,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1733 u42 42),(R Z5423 u103 103),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2478,Z6870,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z227 65),(R Z4017 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),Z4956,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1863,(R Z5619 u102 102),Z1863,Z1863⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7416 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z380,Z4234,Z380,Z380⟩,⟨Z1353,(R Z5106 u102 102),Z1353,Z1353⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6114,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u127 Z3038 127),Z7705,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z555,Z4535,Z555,Z555⟩,⟨(R u93 Z1485 93),(R Z5249 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2270 106),Z6558,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,Z4838,Z926,Z926⟩,⟨Z1789,(R Z5456 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2512 113),(R Z7030 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z275,Z4071,Z275,Z275⟩,⟨(R Z1195 u88 88),Z4992,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1936,(R Z5708 u102 102),Z1936,Z1936⟩,⟨Z2734,(R (R Z7447 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4280 u20 20) u84 84) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1384,Z5138,Z1384,Z1384⟩,⟨(R u106 Z2180 106),Z6202,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7740 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z575,(R Z4604 u102 102),Z575,Z575⟩,⟨(R u29 Z1506 29),Z5298,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z6642,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z983 u84 84),Z4907,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1825,Z5521,Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z7131,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z310,(R (R Z4127 u20 20) u84 84),Z310,Z310⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5059,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2002,(R Z5823 u103 103),Z2002,Z2002⟩,⟨(R u56 Z2790 56),(R (R Z7465 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z497,Z4346,Z497,Z497⟩,⟨Z1408,(R (R Z5195 u20 20) u84 84),Z1408,Z1408⟩,⟨Z2210,(R (R Z6314 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7777,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z607,(R Z4743 u103 103),Z607,Z607⟩,⟨(R u29 Z1564 29),(R (R Z5334 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),(R (R Z4785 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5377 u20 20) u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2456 u64 64),Z6849,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z185,Z3983,Z185,Z185⟩,⟨(R u24 Z1107 24),(R (R Z4939 u20 20) u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1850,Z5592,Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4195,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1335,Z5089,Z1335,Z1335⟩,⟨Z2074,Z6062,Z2074,Z2074⟩,⟨(R u113 Z2939 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z539,Z4451,Z539,Z539⟩,⟨(R Z1460 u84 84),(R Z5226 u102 102),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2242,Z6422,Z2242,Z2242⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z776,Z4814,Z776,Z776⟩,⟨(R Z1737 u42 42),(R Z5434 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2486 u80 80),(R (R Z6932 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z244,Z4031,Z244,Z244⟩,⟨(R u24 Z1153 24),Z4966,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1867,Z5638,Z1867,Z1867⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7435 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4258 u20 20) u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1357,Z5116,Z1357,Z1357⟩,⟨(R u106 Z2165 106),Z6134,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3049 u124 124),(R Z7711 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z559,(R Z4559 u103 103),Z559,Z559⟩,⟨(R u93 Z1490 93),(R Z5259 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2277,Z6574,Z2277,Z2277⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z931 u84 84),Z4849,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1812 u103 103),Z5468,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z4079,Z285,Z285⟩,⟨(R Z1199 u88 88),(R Z5003 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1945,(R (R Z5717 u102 102) u103 103),Z1945,Z1945⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7453 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z465,(R (R Z4296 u20 20) u84 84),Z465,Z465⟩,⟨Z1390,Z5143,Z1390,Z1390⟩,⟨(R u106 Z2185 106),Z6238,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7747 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z585,(R Z4632 u103 103),Z585,Z585⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5316 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2318 109),(R Z6670 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3498⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨Z988,(R Z4912 u102 102),Z988,Z988⟩,⟨Z1829,Z5526,Z1829,Z1829⟩,⟨(R u113 Z2551 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z318,Z4134,Z318,Z318⟩,⟨(R u29 Z1267 29),Z5063,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2032,Z5986,Z2032,Z2032⟩,⟨(R u127 Z2828 127),(R (R Z7469 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4374,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1412,(R (R (R Z5200 u20 20) u84 84) u103 103),Z1412,Z1412⟩,⟨Z2214,(R (R Z6326 u16 16) u80 80),Z2214,Z2214⟩,⟨Z3317,Z7783,Z3317,Z3317⟩⟩,⟨⟨(R Z614 u80 80),Z4753,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5343 u20 20) u84 84) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6789 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4759 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z5354 u20 20) u84 84) u102 102),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2393 45),Z6830,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z163,Z3873,Z163,Z163⟩,⟨(R u93 Z1070 93),Z4922,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨(R u113 Z2556 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z329,Z4152,Z329,Z329⟩,⟨(R u93 Z1293 93),(R (R Z5073 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2038 56),Z6006,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2846 56),(R (R Z7474 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z506,(R Z4387 u102 102),Z506,Z506⟩,⟨Z1419,Z5210,Z1419,Z1419⟩,⟨Z2224,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2224,Z2224⟩,⟨Z3325,Z7804,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨(R Z745 u16 16),(R (R (R Z4790 u20 20) u84 84) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6857,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z3998,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1128,(R (R (R Z4944 u20 20) u84 84) u103 103),Z1128,Z1128⟩,⟨Z1855,Z5602,Z1855,Z1855⟩,⟨(R u113 Z2612 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4211,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1345,(R Z5094 u103 103),Z1345,Z1345⟩,⟨(R (R Z2081 u103 103) u120 120),Z6086,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7691,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z545,Z4495,Z545,Z545⟩,⟨(R (R Z1465 u84 84) u124 124),Z5236,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2251,Z6494,Z2251,Z2251⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4820,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1761 u102 102),Z5444,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2505 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z4055,Z261,Z261⟩,⟨Z1167,Z4979,Z1167,Z1167⟩,⟨(R u45 Z1873 45),(R Z5663 u102 102),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2705 u61 61),(R (R Z7440 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4269 u20 20) u84 84),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨(R u106 Z2173 106),Z6162,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 Z3061 60),Z7724,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z564,Z4572,Z564,Z564⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5269 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2293 u124 124),Z6602,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z953,Z4863,Z953,Z953⟩,⟨Z1818,(R Z5483 u103 103),Z1818,Z1818⟩,⟨Z2522,(R (R Z7078 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z296 u102 102),(R Z4092 u103 103),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1209 24),(R (R Z5021 u102 102) u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1984,Z5738,Z1984,Z1984⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7458 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z486,Z4325,Z486,Z486⟩,⟨Z1396,(R Z5159 u102 102),Z1396,Z1396⟩,⟨Z2191,Z6270,Z2191,Z2191⟩,⟨(R u127 Z3243 127),(R Z7758 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z594,Z4736,Z594,Z594⟩,⟨(R u93 Z1532 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),(R Z6730 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4770,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R (R (R Z5364 u20 20) u84 84) u102 102),Z1606,Z1606⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6839,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z167 u20 20),Z3877,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1083 93),Z4927,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,Z5546,Z1838,Z1838⟩,⟨Z2575,(R (R Z7298 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z340,(R Z4160 u103 103),Z340,Z340⟩,⟨Z1321,(R (R Z5077 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u56 Z2044 56),Z6030,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z7480 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z522,Z4422,Z522,Z522⟩,⟨(R u60 Z1426 60),(R Z5214 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,Z6374,Z2235,Z2235⟩,⟨Z3333,(R Z7816 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z750,Z4799,Z750,Z750⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2472,Z6864,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z200 1),Z4007,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1142 u88 88),Z4953,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,Z5611,Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,(R Z4223 u103 103),Z366,Z366⟩,⟨Z1349,Z5103,Z1349,Z1349⟩,⟨(R Z2107 u42 42),Z6102,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3009 60),Z7698,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z550,(R Z4521 u103 103),Z550,Z550⟩,⟨(R u29 Z1475 29),Z5241,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2262 60),Z6542,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,(R Z4829 u102 102),Z883,Z883⟩,⟨Z1783,Z5449,Z1783,Z1783⟩,⟨(R u113 Z2509 113),Z6984,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z265,Z4063,Z265,Z265⟩,⟨Z1190,(R Z4983 u103 103),Z1190,Z1190⟩,⟨(R u109 Z1917 109),(R Z5674 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4277 u20 20) u84 84) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z5130 u103 103),Z1381,Z1381⟩,⟨(R u106 Z2177 106),Z6182,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3068 60),Z7734,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z569,(R Z4599 u102 102),Z569,Z569⟩,⟨(R u29 Z1503 29),(R Z5280 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),(R Z6626 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z960 u20 20),Z4904,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1822,(R Z5512 u102 102),Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z7091,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z4123,Z300,Z300⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5042,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1999,Z5774,Z1999,Z1999⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7462 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4335 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨Z2203,(R (R Z6298 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7771,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z601,Z4740,Z601,Z601⟩,⟨(R u29 Z1554 29),(R (R Z5330 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6782 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),Z4774,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5373 u20 20) u84 84) u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6843,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z178,Z3974,Z178,Z178⟩,⟨(R u24 Z1096 24),Z4932,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1847,Z5587,Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4190 u20 20) u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1329,(R (R Z5082 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2048,Z6046,Z2048,Z2048⟩,⟨(R u49 Z2895 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z530,(R Z4435 u102 102),Z530,Z530⟩,⟨Z1442,Z5223,Z1442,Z1442⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨Z3341,(R Z7836 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z772 u80 80),(R Z4804 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1734 u42 42),Z5425,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2483 u80 80),(R Z6873 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4019 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,(R Z4957 u102 102),Z1146,Z1146⟩,⟨Z1864,(R Z5620 u102 102),Z1864,Z1864⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7419 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z383,Z4235,Z383,Z383⟩,⟨Z1354,(R Z5107 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z6118,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3042 127),Z7706,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z556,(R Z4555 u102 102),Z556,Z556⟩,⟨(R u93 Z1486 93),(R Z5250 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2272 106),Z6562,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,Z4839,Z927,Z927⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨(R u113 Z2513 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z4074,Z276,Z276⟩,⟨(R Z1196 u88 88),(R Z4993 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1937,(R Z5709 u103 103),Z1937,Z1937⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7448 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z455,(R (R (R Z4284 u20 20) u84 84) u103 103),Z455,Z455⟩,⟨Z1385,(R Z5139 u102 102),Z1385,Z1385⟩,⟨(R u106 Z2182 106),Z6210,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7741,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z579,(R Z4627 u103 103),Z579,Z579⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5313 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2314 109),Z6646,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z984 u84 84),Z4908,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1826,Z5522,Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z7152,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z314,(R (R Z4128 u20 20) u84 84),Z314,Z314⟩,⟨Z1254,Z5060,Z1254,Z1254⟩,⟨Z2003,Z5954,Z2003,Z2003⟩,⟨(R u56 Z2791 56),(R (R Z7466 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u106 Z498 106),Z4347,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1409,(R (R Z5197 u20 20) u84 84),Z1409,Z1409⟩,⟨Z2211,(R (R Z6318 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7780,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z611,Z4745,Z611,Z611⟩,⟨(R u29 Z1565 29),(R (R Z5335 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6786 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3649,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),(R (R Z4786 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R (R Z5382 u20 20) u84 84) u102 102) u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2457 u16 16),Z6850,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z3986 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1108 24),(R (R Z4940 u20 20) u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1851,Z5593,Z1851,Z1851⟩,⟨(R u113 Z2602 113),Z7344,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z4202,Z353,Z353⟩,⟨Z1336,Z5090,Z1336,Z1336⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6066,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R Z2942 u125 125),Z7547,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z541,Z4452,Z541,Z541⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5227 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2247,Z6426,Z2247,Z2247⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4815,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1752 106),(R Z5435 u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2487 u80 80),(R (R Z6935 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z247,Z4032,Z247,Z247⟩,⟨(R u24 Z1154 24),Z4967,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1868,Z5653,Z1868,Z1868⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7436 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4261 u20 20) u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1358,Z5117,Z1358,Z1358⟩,⟨(R u106 Z2166 106),Z6138,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3054 60),Z7712,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z560,(R Z4560 u103 103),Z560,Z560⟩,⟨(R u93 Z1491 93),(R Z5260 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u106 Z2279 106),Z6578,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z932 u84 84),(R Z4850 u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z5473 u102 102) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,⟨Z1200,(R Z5004 u103 103),Z1200,Z1200⟩,⟨Z1946,(R Z5719 u102 102),Z1946,Z1946⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7454 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z470,Z4313,Z470,Z470⟩,⟨Z1391,(R Z5148 u102 102),Z1391,Z1391⟩,⟨(R u106 Z2186 106),Z6242,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7748,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4675,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z6690,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3500⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1042,(R Z4913 u103 103),Z1042,Z1042⟩,⟨Z1830,Z5532,Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z4135,Z320,Z320⟩,⟨(R u93 Z1281 93),(R Z5064 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2033 56),Z5990,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u127 Z2831 127),(R (R Z7470 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z502,Z4378,Z502,Z502⟩,⟨Z1413,(R (R Z5202 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2215,(R (R Z6330 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3318,Z7797,Z3318,Z3318⟩⟩,⟨⟨Z615,Z4754,Z615,Z615⟩,⟨(R u93 Z1582 93),(R (R (R Z5344 u20 20) u84 84) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,(R (R Z6790 u16 16) u80 80),Z2382,Z2382⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4760 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z6831,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3874,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1076 93),Z4924,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R Z5542 u102 102),Z1835,Z1835⟩,⟨(R u113 Z2557 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,(R Z4155 u102 102),Z331,Z331⟩,⟨Z1304,(R (R Z5074 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2039,Z6014,Z2039,Z2039⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7476 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z512,(R Z4390 u103 103),Z512,Z512⟩,⟨(R u60 Z1420 60),Z5211,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2225,Z6350,Z2225,Z2225⟩,⟨Z3327,Z7806,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),(R (R (R Z4791 u20 20) u84 84) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5403 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2466,Z6858,Z2466,Z2466⟩⟩,⟨⟨(R Z193 u84 84),Z4001,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1131,(R (R Z4946 u20 20) u84 84),Z1131,Z1131⟩,⟨Z1856,Z5603,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,(R Z4217 u102 102),Z360,Z360⟩,⟨Z1346,Z5096,Z1346,Z1346⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨(R u106 Z2992 106),Z7692,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z546,Z4515,Z546,Z546⟩,⟨(R u29 Z1468 29),Z5237,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2252 60),Z6498,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4826,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,(R Z5445 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,(R (R Z4058 u20 20) u84 84),Z262,Z262⟩,⟨Z1174,Z4980,Z1174,Z1174⟩,⟨(R u45 Z1879 45),(R Z5664 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2708 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4270 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,Z5127,Z1374,Z1374⟩,⟨(R u106 Z2174 106),(R Z6166 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z3062 60),(R Z7726 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z565,(R (R Z4590 u102 102) u103 103),Z565,Z565⟩,⟨Z1500,Z5272,Z1500,Z1500⟩,⟨(R u45 Z2297 45),Z6606,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z954,(R (R Z4868 u102 102) u103 103),Z954,Z954⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u49 Z2525 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4099,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5023 u102 102),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1987,(R (R Z5753 u102 102) u103 103),Z1987,Z1987⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7459 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z488,Z4326,Z488,Z488⟩,⟨Z1400,(R Z5160 u102 102),Z1400,Z1400⟩,⟨Z2197,Z6278,Z2197,Z2197⟩,⟨(R u127 Z3244 127),(R Z7762 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z595,Z4737,Z595,Z595⟩,⟨(R u93 Z1534 93),(R (R Z5327 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6733 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z671,Z4771,Z671,Z671⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5365 u20 20) u84 84) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),Z6840,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z172,Z3878,Z172,Z172⟩,⟨(R u93 Z1088 93),(R Z4928 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1839,(R (R Z5551 u102 102) u103 103),Z1839,Z1839⟩,⟨(R u49 Z2578 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,Z4167,Z343,Z343⟩,⟨Z1322,(R (R Z5078 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2045,Z6034,Z2045,Z2045⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7481 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z524,Z4426,Z524,Z524⟩,⟨(R u60 Z1429 60),Z5216,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2236,Z6378,Z2236,Z2236⟩,⟨Z3335,Z7818,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z767,Z4800,Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5421,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2473,(R Z6868 u64 64),Z2473,Z2473⟩⟩,⟨⟨Z218,(R Z4015 u102 102),Z218,Z218⟩,⟨(R Z1143 u88 88),Z4954,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1861,Z5612,Z1861,Z1861⟩,⟨(R u113 Z2617 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4224 u103 103),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1350,Z5104,Z1350,Z1350⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6106,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z3025 u63 63),Z7703,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z551,(R Z4523 u103 103),Z551,Z551⟩,⟨(R (R u29 Z1483 29) u61 61),Z5242,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2264 u42 42),Z6546,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3417⟩⟩,⟨⟨⟨Z87,Z3741,Z87,Z87⟩,⟨(R Z906 u20 20),(R Z4830 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1787,Z5454,Z1787,Z1787⟩,⟨(R u113 Z2510 113),Z6987,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z4066,Z267,Z267⟩,⟨Z1192,Z4985,Z1192,Z1192⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5681 u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4278 u20 20) u84 84) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,Z5132,Z1382,Z1382⟩,⟨(R u106 Z2178 106),Z6194,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3072 60),Z7735,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z573,(R Z4602 u102 102),Z573,Z573⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5286 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2306 45),Z6630,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z962,(R (R Z4905 u20 20) u84 84),Z962,Z962⟩,⟨Z1823,(R Z5513 u103 103),Z1823,Z1823⟩,⟨(R u49 Z2529 49),Z7120,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z4124,Z308,Z308⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z5057 u20 20) u84 84),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2000,(R (R Z5790 u102 102) u103 103),Z2000,Z2000⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7463 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4336 u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1406,(R (R Z5193 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2204,(R (R Z6309 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7775 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z605,Z4741,Z605,Z605⟩,⟨(R u29 Z1555 29),(R (R (R Z5331 u20 20) u84 84) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z714,(R Z4775 u102 102),Z714,Z714⟩,⟨(R Z1654 u88 88),(R (R (R Z5374 u20 20) u84 84) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2435,(R Z6847 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z180,Z3979,Z180,Z180⟩,⟨Z1101,(R (R Z4937 u20 20) u84 84),Z1101,Z1101⟩,⟨Z1848,Z5588,Z1848,Z1848⟩,⟨(R u49 Z2589 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4192 u20 20) u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1330,(R (R Z5083 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u56 Z2049 56),Z6050,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2921 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,(R Z4438 u103 103),Z531,Z531⟩,⟨Z1445,Z5224,Z1445,Z1445⟩,⟨Z2240,Z6414,Z2240,Z2240⟩,⟨Z3351,(R Z7845 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z773 u80 80),(R Z4805 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,Z5431,Z1735,Z1735⟩,⟨(R Z2484 u80 80),(R Z6877 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4020 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),(R Z4958 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1865,(R Z5626 u103 103),Z1865,Z1865⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7421 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z386,(R (R Z4254 u20 20) u84 84),Z386,Z386⟩,⟨Z1355,Z5109,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z6126,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3043 127),Z7707,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z557,(R Z4556 u102 102),Z557,Z557⟩,⟨(R u93 Z1487 93),Z5253,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2273,(R Z6566 u64 64),Z2273,Z2273⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,(R Z4840 u102 102),Z929,Z929⟩,⟨Z1800,(R Z5464 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2514 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z4075,Z281,Z281⟩,⟨(R Z1197 u88 88),Z4997,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1940,Z5711,Z1940,Z1940⟩,⟨(R u56 Z2737 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z459,(R (R Z4292 u20 20) u84 84),Z459,Z459⟩,⟨Z1388,(R Z5140 u103 103),Z1388,Z1388⟩,⟨(R u106 Z2183 106),Z6218,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7742,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z580,(R Z4628 u103 103),Z580,Z580⟩,⟨(R u29 Z1508 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z6658,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z985 u84 84),Z4909,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1827,(R Z5523 u102 102),Z1827,Z1827⟩,⟨(R u113 Z2549 113),(R Z7171 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z315,Z4131,Z315,Z315⟩,⟨(R u29 Z1255 29),Z5061,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R (R Z5970 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u56 Z2793 56),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z499,Z4351,Z499,Z499⟩,⟨Z1410,(R (R Z5198 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2212,(R (R Z6321 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u127 Z3300 127),(R Z7781 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4751,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5341 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),(R (R Z4787 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5384 u20 20) u84 84) u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6851,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z189,(R (R Z3988 u20 20) u84 84),Z189,Z189⟩,⟨(R u24 Z1111 24),(R (R Z4941 u20 20) u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1852,Z5598,Z1852,Z1852⟩,⟨(R u113 Z2603 113),Z7346,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z4203,Z354,Z354⟩,⟨Z1337,Z5091,Z1337,Z1337⟩,⟨(R (R Z2078 u102 102) u103 103),Z6070,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2946,(R Z7611 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z542,Z4470,Z542,Z542⟩,⟨(R Z1462 u124 124),Z5229,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2248 60),Z6434,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3366⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4816,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 Z1753 106),Z5437,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2490 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z249,Z4051,Z249,Z249⟩,⟨(R u24 Z1155 24),(R Z4970 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1869,(R Z5654 u102 102),Z1869,Z1869⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7437 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4262 u20 20) u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1359,(R Z5118 u102 102),Z1359,Z1359⟩,⟨(R u106 Z2170 106),Z6142,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3055 60),Z7714,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z561,Z4567,Z561,Z561⟩,⟨(R u93 Z1493 93),Z5262,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2281 106),Z6586,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z933 u84 84),(R Z4851 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5475 u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z290,(R Z4087 u102 102),Z290,Z290⟩,⟨(R u24 Z1203 24),Z5006,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1948,(R Z5720 u102 102),Z1948,Z1948⟩,⟨(R u56 Z2750 56),(R (R Z7455 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z471,Z4314,Z471,Z471⟩,⟨Z1393,Z5151,Z1393,Z1393⟩,⟨(R u106 Z2187 106),Z6254,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7749,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4733,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5318 u20 20) u84 84) u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z6694,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3501⟩⟩,⟨⟨⟨Z146,Z3864,Z146,Z146⟩,⟨(R u29 Z1044 29),Z4915,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,(R Z5533 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2553 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z321,Z4136,Z321,Z321⟩,⟨(R u93 Z1286 93),(R Z5065 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2034,Z5994,Z2034,Z2034⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7471 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u106 Z503 106),Z4379,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1414,(R (R Z5203 u20 20) u84 84),Z1414,Z1414⟩,⟨Z2217,(R (R Z6334 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3319,Z7801,Z3319,Z3319⟩⟩,⟨⟨(R Z616 u80 80),Z4755,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5346 u20 20) u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2383 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34262 ok34262)
