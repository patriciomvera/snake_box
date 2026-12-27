import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s35231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 101715094462601) (lf 1008913531800387648) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 1008901980485697582) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 9076770944255903072278) (lf 1826971) (lf 1826971))) (node (node (lf 1188963496369373188) (lf 3408241) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1368103) (lf 8264952072126085890064) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1071941932861472780) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 130857722298476) (lf 1925315) (lf 1925315))) (node (node (lf 81604190059559036492267526) (lf 954846689523949592) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3154436111) (lf 954846689524039704) (lf 3154436111) (lf 3154436111)) (node (lf 15906611397) (lf 882796796832153638) (lf 15906611397) (lf 15906611397)) (lf 16040911023)) (node (node (lf 99516339658901) (lf 878300894926897196) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 7895990176750040891422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 7231790286609372577804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1711431637323710524))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269907) (lf 6346364587667236257808) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 7896161325630509187124) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 129753513033766) (lf 14832803997) (lf 14832803997))) (node (node (lf 10268844169) (lf 3539325) (lf 10268844169) (lf 10268844169)) (node (lf 15637733541) (lf 5829873772398985314328) (lf 15637733541) (lf 15637733541)) (node (lf 12027736550504384708614) (lf 1098963530759962638) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 1153030368606601272) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 810733699330375708) (lf 9346855575561) (lf 9346855575561)) (node (lf 3154485265) (lf 6641602571436743295004) (lf 3154485265) (lf 3154485265)) (node (lf 100948774286038799349235726) (lf 936856485035114564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880243)) (node (node (lf 30238650343447) (lf 1008913530458210348) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 954849988058923038) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 129751902421006) (lf 122610110881943) (lf 122610110881943)) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 7822122127965194256400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 1008922871206674510) (lf 4362592287) (lf 4362592287)) (node (lf 53332555800657) (lf 114362363281476) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 24740957921293) (lf 810727102260609040) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154468875) (lf 7822131139562495524888) (lf 3154468875) (lf 3154468875)) (node (lf 14027366537) (lf 936833944711200790) (lf 14027366537) (lf 14027366537)) (node (lf 16040927463) (lf 8781713142954398154832) (lf 16040927463) (lf 16040927463))) (node (node (lf 114358941237384) (lf 1008895937198424092) (lf 114358941237384) (lf 114358941237384)) (node (lf 12282388627) (lf 810733700068573212) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1107999867945271376) (lf 5839167571) (lf 5839167571)) (lf 134706416484532)) (node (node (lf 118207768879239) (lf 864790088998453300) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076626847213796245654) (lf 8264952087519248678956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288983) (lf 135249863294996) (lf 6510288983) (lf 6510288983)) (lf 3522827))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 1400995) (lf 774698305979777040) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 1071941932593037320) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 129756331606096) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11611021453) (lf 734173610880778264) (lf 11611021453) (lf 11611021453)) (node (lf 7315234853) (lf 7895990173451506008088) (lf 7315234853) (lf 7315234853)) (node (lf 5302214667) (lf 15570526312) (lf 5302214667) (lf 5302214667)) (lf 15906726091)) (node (node (lf 29139004497941) (lf 86866653634590) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025331) (lf 7896161312436369653788) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974708232082422267924) (lf 1153003977105915912) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986913337)) (node (node (lf 13745439023113) (lf 954863187500105782) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 7084360467899201519662) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 108861718052886) (lf 15101272217) (lf 15101272217)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 828746454143238280) (lf 117660831105102) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 7084369478396991160372) (lf 1564851) (lf 1564851)) (node (lf 999920077649821850) (lf 1153052356557783062) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 9731907719) (lf 3375481) (lf 9731907719) (lf 9731907719)) (node (lf 10847144912193109418018) (lf 7896026197850478526480) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1745093) (lf 698139315632504846) (lf 1745093) (lf 1745093)) (node (lf 1597603) (lf 134156391448686) (lf 1597603) (lf 1597603))) (node (node (lf 87420906365063) (lf 1008889885857701912) (lf 87420906365063) (lf 87420906365063)) (node (lf 96218744414351) (lf 8265096191712208519192) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472298791108) (lf 1044926383417786406) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 7449944145)) (node (node (lf 117110136316053) (lf 864785690951942188) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 7822230222052832739358) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 107761535320076) (lf 48934106587207) (lf 48934106587207)) (lf 17248936127))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 10478164998020038606868) (lf 7084234350616960499728) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499757) (lf 7896071254737473241142) (lf 499757) (lf 499757)) (node (lf 6510338127) (lf 17181229094) (lf 6510338127) (lf 6510338127))) (node (node (lf 1006739467) (lf 684626312694005776) (lf 1006739467) (lf 1006739467)) (node (lf 12416491657) (lf 6715317487938654404632) (lf 12416491657) (lf 12416491657)) (node (lf 14027382981) (lf 738675560972320788) (lf 14027382981) (lf 14027382981)) (node (lf 16443547813) (lf 9076897063737167347768) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435957263) (lf 878301993364799516) (lf 5435957263) (lf 5435957263)) (node (lf 385041) (lf 7822194192156302082076) (lf 385041) (lf 385041)) (node (lf 100949364644899552838074382) (lf 1098986071620747332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 958579)) (node (node (lf 47830836371475) (lf 864786796906020910) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505339063) (lf 8265096195010743402526) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068439) (lf 17181032462) (lf 135804653068439) (lf 135804653068439)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3539279) (lf 13221798021) (lf 13221798021)) (node (lf 855771350710796430) (lf 6420178585559972954128) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 698136016694919176) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 134153572876356) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9887652997285959254020) (lf 864770297789153296) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15772000427) (lf 6641602569237720039448) (lf 15772000427) (lf 15772000427)) (node (lf 15638143185) (lf 140747891458070) (lf 15638143185) (lf 15638143185)) (node (lf 16577847527) (lf 1153055659521900632) (lf 16577847527) (lf 16577847527))) (node (node (lf 82814444134824463330082835) (lf 774706001822973982) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 7084369465202851627036) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 1071984265065775208) (lf 16309215443) (lf 16309215443)) (lf 2023543)) (node (node (lf 118209782145171) (lf 98961281540148) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 8264961094718503436332) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332377) (lf 9002839851673342902292) (lf 53332287332377) (lf 53332287332377)) (lf 3293453))) (node (node (node (lf 13355786375) (lf 3539291) (lf 13355786375) (lf 13355786375)) (node (lf 10773348923200854310916) (lf 6641611572038928285712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 698136016963354636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843843) (lf 17181573200) (lf 843843) (lf 843843))) (node (node (lf 11611119757) (lf 783709901133471768) (lf 11611119757) (lf 11611119757)) (node (lf 130303739125901) (lf 810731501045317656) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027415749) (lf 16509747227) (lf 14027415749) (lf 14027415749)) (lf 1941613)) (node (node (lf 46731190509573) (lf 954870333990141982) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916265447589) (lf 6641602572536254922782) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 129751499767816) (lf 119311307530389) (lf 119311307530389)) (lf 7852597305)) (node (node (lf 48929945346057) (lf 1008913531129298998) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 8264952088618760306734) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 129752439291926) (lf 761931) (lf 761931)) (lf 3473695)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 972878684850667656) (lf 963886881576763476) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466523) (lf 8264961099116549947444) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 134151425392676) (lf 6510321693) (lf 6510321693))) (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (node (lf 12282355879) (lf 7896071233846752313360) (lf 12282355879) (lf 12282355879)) (node (lf 14295801989) (lf 747682759824424974) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 17181868148) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 878288799225069596) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384938639) (lf 6641539521041959993372) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970471896088716) (lf 140748629696550) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 893033)) (node (node (lf 117110136283269) (lf 954857684640038947) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 819741998834958366) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 129751768203276) (lf 65426915254295) (lf 65426915254295)) (lf 140753999085758))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 990878240020267148) (lf 8264825971336519286800) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 8265105215404137693238) (lf 12953559197) (lf 12953559197)) (node (lf 6375989279) (lf 118759604551736) (lf 6375989279) (lf 6375989279))) (node (node (lf 9597722763) (lf 711647910458277904) (lf 9597722763) (lf 9597722763)) (node (lf 101166211170440) (lf 7895909108658213191704) (lf 101166211170440) (lf 101166211170440)) (node (lf 14564335815) (lf 891797948303196180) (lf 14564335815) (lf 14564335815)) (node (lf 7986815079) (lf 9002983993249698086980) (lf 7986815079) (lf 7986815079))) (node (node (lf 5435957257) (lf 878307490923020316) (lf 5435957257) (lf 5435957257)) (node (lf 532497) (lf 6715398554930970476572) (lf 532497) (lf 532497)) (node (lf 5436465169) (lf 972886381565771846) (lf 5436465169) (lf 5436465169)) (lf 958549)) (node (node (lf 47832447049751) (lf 954858784151855150) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 7822203208151649861676) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 82473304375316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795))) (node (node (node (lf 1543577607) (lf 3424597) (lf 1543577607) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 711647911196475408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 738675560167014408) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490649) (lf 127556637229126) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 95118293049483) (lf 954870333050617872) (lf 95118293049483) (lf 95118293049483)) (node (lf 1417261) (lf 7822194189957278826520) (lf 1417261) (lf 1417261)) (node (lf 1044953874766020804) (lf 12349300792) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 16577781927)) (node (node (lf 12013723795) (lf 810734798842003486) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 8264961085922410414108) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1108016360619688046) (lf 1744981) (lf 1744981)) (lf 16577880279)) (node (node (lf 118209782145159) (lf 963869287243235380) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 8265006130714777223212) (lf 4362543159) (lf 4362543159)) (node (lf 14564384981) (lf 9002947938064399990804) (lf 14564384981) (lf 14564384981)) (lf 3178773))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 11611185285) (lf 7822203192758487072784) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 738675560435449868) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 134154915053656) (lf 1990885) (lf 1990885))) (node (node (lf 17043571204103) (lf 810731500307120152) (lf 17043571204103) (lf 17043571204103)) (node (lf 846771849111306380) (lf 7084369463003828371480) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13624713357) (lf 828752501791981604) (lf 13624713357) (lf 13624713357)) (lf 892973)) (node (node (lf 83418980840614172431630340) (lf 1008893184392585246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 7822194193255813709854) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 17180983304) (lf 134704738771141) (lf 134704738771141)) (lf 1693418338862825528)) (node (node (lf 48932092846101) (lf 107215269249088) (lf 48932092846101) (lf 48932092846101)) (node (lf 864792845495992472) (lf 7896026214343152943150) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 6789140491931134230550) (lf 680011) (lf 680011)) (lf 3227941)))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 221203) (lf 1008923970718318659) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 8265006135112823734324) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 108862791794726) (lf 15101305045) (lf 15101305045))) (node (node (lf 10268778629) (lf 3391869) (lf 10268778629) (lf 10268778629)) (node (lf 100617059360903) (lf 1008885487811280912) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687948871) (lf 936833944174329870) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 1153051257985663012) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206245908618) (lf 783715955829489692) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1071961176664260750) (lf 7822131141761518780444) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523106831) (lf 972878684984377400) (lf 44535523106831) (lf 44535523106831)) (lf 16577896691)) (node (node (lf 7822230218758660702340) (lf 963864889196724268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 864777995108745246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 82472901722126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248821441))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 1302559) (lf 6641530507245635469328) (lf 1302559) (lf 1302559)) (node (lf 864795044384964764) (lf 7896161332227578953792) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827031) (lf 134152767569976) (lf 1827031) (lf 1827031))) (node (node (lf 7453250302387237781643) (lf 878296495001272336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 127555698213000) (lf 6641539518842936737816) (lf 127555698213000) (lf 127555698213000)) (node (lf 14564253833) (lf 10403102742) (lf 14564253833) (lf 14564253833)) (node (lf 7449927719) (lf 9002983999846767853648) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724123619464) (lf 954852741669879836) (lf 79724123619464) (lf 79724123619464)) (node (lf 3691405331) (lf 7895990175650529263644) (lf 3691405331) (lf 3691405331)) (node (lf 1712273) (lf 140750777180230) (lf 1712273) (lf 1712273)) (lf 134706483601589)) (node (node (lf 87421443301511) (lf 1008913530592428078) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 118757188632596) (lf 1777753) (lf 1777753)) (lf 3211529))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 1564847) (lf 891797947497889800) (lf 1564847) (lf 1564847)) (node (lf 141302345474257) (lf 135253218738246) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95117487743109) (lf 1008885487811190800) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 6715398552731947221016) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874766020744) (lf 13288824902) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1908967)) (node (node (lf 1220629) (lf 878301993499017246) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 8265006121918684200988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 9002677715489687502856) (lf 64327135043605) (lf 64327135043605)) (lf 16577650871)) (node (node (lf 7896026202252887867526) (lf 1008913530995081268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 7896161321232462676012) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 1153051256911921172) (lf 14564384921) (lf 14564384921)) (lf 3375389))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 7084360451406527102992) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 891797947766325260) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 130857453863016) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750411) (lf 864774695835664408) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709974640019669132) (lf 864774696573861912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027366541) (lf 1044925283906158628) (lf 14027366541) (lf 14027366541)) (lf 1957999)) (node (node (lf 99516339626131) (lf 878297596391964716) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 6715398556030482104350) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1153040260990173192) (lf 134704470204565) (lf 134704470204565)) (lf 208914994790492)) (node (node (lf 84628054252196339615170568) (lf 963875879145463872) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516147) (lf 7896071250339426730030) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1153030366324899862) (lf 1810635) (lf 1810635)) (lf 3211559))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119307280507017) (lf 116553870327875) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548467) (lf 7896161322331974303790) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 1153040261929697302) (lf 1728715) (lf 1728715))) (node (node (lf 1188963496839159814) (lf 3457393) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 30239724199943) (lf 7084369458605781860368) (lf 30239724199943) (lf 30239724199943)) (node (lf 1459212463387459588) (lf 1098963530625744908) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925283) (lf 134156257230956) (lf 1925283) (lf 1925283))) (node (node (lf 81605370723237347941498886) (lf 954870333587488792) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7449468967) (lf 963853888912998424) (lf 7449468967) (lf 7449468967)) (node (lf 14832672909) (lf 891803996086911014) (lf 14832672909) (lf 14832672909)) (lf 131407344877742)) (node (node (lf 117108525703317) (lf 819749701120606252) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 8264925058224903012382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 90169349013516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249001711))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 1269899) (lf 6420151563962208682000) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 8265096207105371308084) (lf 4094074909) (lf 4094074909)) (node (lf 1810589) (lf 130853024677926) (lf 1810589) (lf 1810589))) (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (node (lf 12416508041) (lf 6346382606463792283672) (lf 12416508041) (lf 12416508041)) (node (lf 15503909063) (lf 1107970730014720014) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 1153040264211398712) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973581) (lf 878300893853155356) (lf 1140973581) (lf 1140973581)) (node (lf 385069) (lf 6715389547731715719196) (lf 385069) (lf 385069)) (node (lf 100949364581849158054887438) (lf 972885282054144068) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16309182643)) (node (node (lf 47830836387863) (lf 810743593928343587) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 963857187447881758) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 130851414065166) (lf 135804250415303) (lf 135804250415303)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 86441664369572064459407374) (lf 7895909104260166680592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 1008923970718318670) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 118760409858116) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957888517) (lf 819734300642795536) (lf 24740957888517) (lf 24740957888517)) (node (lf 90068884478223274941366282) (lf 7895918115857467949080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638143173) (lf 1044920335768289302) (lf 15638143173) (lf 15638143173)) (node (lf 16577798375) (lf 1153049062452035672) (lf 16577798375) (lf 16577798375))) (node (node (lf 114358941221000) (lf 1008892084880957468) (lf 114358941221000) (lf 114358941221000)) (node (lf 16308953267) (lf 7822230220953321111580) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 140751448268880) (lf 14430150867) (lf 14430150867)) (lf 1103514964915290292)) (node (node (lf 118209782161559) (lf 878307492533633076) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 7084369473998944649260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 17181081620) (lf 53332287348761) (lf 53332287348761)) (lf 3178765))) (node (node (node (lf 9597689991) (lf 3440987) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 7822194185559232315408) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 1098963530357309448) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564909264) (lf 130855843250256) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 95118293049477) (lf 711652308504789016) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315234829) (lf 8264925054926368129048) (lf 7315234829) (lf 7315234829)) (node (lf 1925323) (lf 15838961772) (lf 1925323) (lf 1925323)) (lf 16040943819)) (node (node (lf 46731190542357) (lf 107212987547678) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 8265096193911231774748) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 101164197019656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986815065)) (node (node (lf 31337759301653) (lf 954863182198366262) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526455) (lf 810743595673223214) (lf 12953526455) (lf 12953526455)) (node (lf 1008925627905638552) (lf 114359276273686) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3359007)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 972861642219094152) (lf 123151745400899) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564843) (lf 819754093462863924) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 101166076067876) (lf 1810525) (lf 1810525))) (node (node (lf 9731907719) (lf 3408249) (lf 9731907719) (lf 9731907719)) (node (lf 10847144907794593103878) (lf 8264961079325340647440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1876165) (lf 698140415144149006) (lf 1876165) (lf 1876165)) (node (lf 8929278100447367282850) (lf 135255903092846) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387271) (lf 1008913529116033048) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384971431) (lf 8265105198911463276568) (lf 131403384971431) (lf 131403384971431)) (node (lf 990906280788394124) (lf 1071947981182058534) (lf 990906280788394124) (lf 990906280788394124)) (lf 909417)) (node (node (lf 99516339626117) (lf 878307491996762156) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930791) (lf 7896017198347805163550) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 108861046964236) (lf 52232775721031) (lf 52232775721031)) (lf 16577847519))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 10478164998020038606860) (lf 684626313432203280) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499741) (lf 8265006136212335362102) (lf 499741) (lf 499741)) (node (lf 6510338079) (lf 107764488110136) (lf 6510338079) (lf 6510338079))) (node (node (lf 2885787659) (lf 878285499884830736) (lf 2885787659) (lf 2885787659)) (node (lf 15637880997) (lf 7084252369413516525592) (lf 15637880997) (lf 15637880997)) (node (lf 14564253893) (lf 747682760227078164) (lf 14564253893) (lf 14564253893)) (node (lf 15369543845) (lf 1153055657374416952) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957193) (lf 864776894657355804) (lf 1140957193) (lf 1140957193)) (node (lf 4362444817) (lf 7895981168451274506268) (lf 4362444817) (lf 4362444817)) (node (lf 1712209) (lf 1107993270875504708) (lf 1712209) (lf 1712209)) (lf 7852679253)) (node (node (lf 47832446984211) (lf 878307492130979886) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 8265105202209998159902) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1153030365788028942) (lf 135804116066455) (lf 135804116066455)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 999886538786652302) (lf 6641539514444890226704) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 698139315229851656) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 135253084520516) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 86321394720907) (lf 878307490117713936) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452171) (lf 6715389545532692463640) (lf 11745452171) (lf 11745452171)) (node (lf 14564335753) (lf 11007123492) (lf 14564335753) (lf 14564335753)) (node (lf 16040911047) (lf 8781713156148537688168) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 878296495940796446) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 819740899323330588) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134419) (lf 1108013062084804712) (lf 14430134419) (lf 14430134419)) (lf 7986896951)) (node (node (lf 100615985488007) (lf 954862087988478004) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 864785691690139692) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385241) (lf 9002893894868871446548) (lf 5973385241) (lf 5973385241)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 10773348927598900822020) (lf 6715398548333900709904) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441922748) (lf 698139315498287116) (lf 140750441922748) (lf 140750441922748)) (node (lf 106994141370981130044981282) (lf 127557845188696) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6346382602072256233604) (lf 783715955561054232) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884133) (lf 7822230218754297856024) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906513099) (lf 16510050422) (lf 15906513099) (lf 15906513099)) (lf 893035)) (node (node (lf 46732801187861) (lf 963857187447791646) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 6715389548831227346974) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319301) (lf 130851011411976) (lf 134704470319301) (lf 134704470319301)) (lf 7852466233)) (node (node (lf 48932092846103) (lf 105558351282211) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288703129) (lf 7084369475098456277038) (lf 106115288703129) (lf 106115288703129)) (node (lf 761883) (lf 130851950936086) (lf 761883) (lf 761883)) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 972878684850651272) (lf 1008922875703066708) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1400987) (lf 864790089736650804) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 135250937036836) (lf 761941) (lf 761941))) (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745419399) (lf 8265006115321614434320) (lf 11745419399) (lf 11745419399)) (node (lf 15369674949) (lf 828747553117241358) (lf 15369674949) (lf 15369674949)) (node (lf 7315693605) (lf 17181884534) (lf 7315693605) (lf 7315693605))) (node (node (lf 6420178585566483398790) (lf 774708756574732316) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855780147877691534) (lf 6715326497336932417564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472298741900) (lf 882806692436803640) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 893009)) (node (node (lf 6641530511650192507012) (lf 954857689941966892) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638307581975) (lf 7822239229252087496734) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 134149814779916) (lf 65426780905495) (lf 65426780905495)) (lf 140753998954686))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 990895282651873428) (lf 5829873768000938803216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 954868679756595264) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 127555697705016) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624254603) (lf 878288798419763216) (lf 13624254603) (lf 13624254603)) (node (lf 127555698213028) (lf 8264843990133075312664) (lf 127555698213028) (lf 127555698213028)) (node (lf 15638077639) (lf 936833944576983060) (lf 15638077639) (lf 15638077639)) (node (lf 7047274567) (lf 1153035867104346182) (lf 7047274567) (lf 7047274567))) (node (node (lf 79724190736521) (lf 89620667285532) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369129474180087824) (lf 7084333436405832597532) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 6510223377) (lf 1044943975603830854) (lf 6510223377) (lf 6510223377)) (lf 958517)) (node (node (lf 87421443301523) (lf 1008901980485435427) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968418983) (lf 7895990184446622285868) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 101165002326036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 1335331) (lf 7822131135164449013776) (lf 1335331) (lf 1335331)) (node (lf 12819292319) (lf 747682759421771784) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490641) (lf 129755660517446) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10537246859) (lf 963849490866135056) (lf 10537246859) (lf 10537246859)) (node (lf 3020251173) (lf 7895981166252251250712) (lf 3020251173) (lf 3020251173)) (node (lf 972891882010476680) (lf 13153894427) (lf 972891882010476680) (lf 972891882010476680)) (lf 15503777959)) (node (node (lf 14161207443) (lf 878300893987373086) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 864776895597117468) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 76974940848136) (lf 64327403610181) (lf 64327403610181)) (lf 16577880247)) (node (node (lf 6715326495144419672198) (lf 963869282075697204) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655833) (lf 954857684640317484) (lf 3825655833) (lf 3825655833)) (node (lf 119311441764505) (lf 9002983966861419020308) (lf 119311441764505) (lf 119311441764505)) (lf 3195157))) (node (node (node (lf 13355901063) (lf 3473761) (lf 13355901063) (lf 13355901063)) (node (lf 15369347237) (lf 7895990169053459496976) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 747682759690207244) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 135254426697816) (lf 1876163) (lf 1876163))) (node (node (lf 25840603766799) (lf 819744752580083736) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763674276) (lf 819738700300075032) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906463885) (lf 882795697320525860) (lf 15906463885) (lf 15906463885)) (lf 15906726061)) (node (node (lf 86321931657363) (lf 1008913529518686238) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 7895981169550786134046) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 1153011673687425032) (lf 119311307415701) (lf 119311307415701)) (lf 1693418338862694456)) (node (node (lf 48932092846089) (lf 954868685058244672) (lf 48932092846089) (lf 48932092846089)) (node (lf 516157) (lf 8264961095818015064110) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 1153011674626949142) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3309861)))) (node (node (node (node (lf 1597579) (lf 3473723) (lf 1597579) (lf 1597579)) (node (lf 221195) (lf 1008923977362178134) (lf 221195) (lf 221195)) (node (lf 4362575917) (lf 954862082686828596) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 114360350015526) (lf 1843421) (lf 1843421))) (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 7896161305839299887120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834057990151) (lf 972862741193359374) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906709733) (lf 1153055656032239652) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206245908614) (lf 783712101566103580) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1071961176664227982) (lf 7895918118056491204636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806735) (lf 1071957876786708536) (lf 61028331806735) (lf 61028331806735)) (lf 16443662547)) (node (node (lf 7822230220957683957892) (lf 963877534184423468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 7822284265248361283614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 114358739402766) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17248813248))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (node (lf 10551816850382935736334) (lf 6715317483540607893520) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 8265096213702441074752) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 135252279214136) (lf 14967038111) (lf 14967038111))) (node (node (lf 1155085) (lf 783715955024183312) (lf 1155085) (lf 1155085)) (node (lf 127555698196616) (lf 6715326495137909162008) (lf 127555698196616) (lf 127555698196616)) (node (lf 15637995657) (lf 747682760361295894) (lf 15637995657) (lf 15637995657)) (node (lf 7986798663) (lf 8707908152260916215888) (lf 7986798663) (lf 7986798663))) (node (node (lf 936828446616682632) (lf 954870333855924252) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282405043) (lf 8264925057125391384604) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 972891879123910736) (lf 15101206673) (lf 15101206673)) (lf 134705544077493)) (node (node (lf 100615985504407) (lf 819754099167117364) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 810742496161595436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 129752305074196) (lf 53332287348821) (lf 53332287348821)) (lf 3293449))) (node (node (node (lf 4764852231) (lf 3473751) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 6641602564839673528336) (lf 417827) (lf 417827)) (node (lf 1564831) (lf 936833943771676680) (lf 1564831) (lf 1564831)) (node (lf 141302345441489) (lf 17181491270) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9731940485) (lf 1008913528579162128) (lf 9731940485) (lf 9731940485)) (node (lf 59926403964965) (lf 7084333434206809341976) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044953874766004360) (lf 13959913552) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1908965)) (node (node (lf 15944596496403) (lf 864777994370547742) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593222676) (lf 954848888547295260) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632900) (lf 1153002877594271752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1112522164304265398)) (node (node (lf 7896026205551489900678) (lf 864791194952532022) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543129) (lf 8265096202707324796972) (lf 4362543129) (lf 4362543129)) (node (lf 15101272277) (lf 1153055654958497812) (lf 15101272277) (lf 15101272277)) (lf 3391773))) (node (node (node (lf 9739988966106397196292) (lf 3162467) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 810727102998806544) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 936833944040112140) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 134155988795496) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794827) (lf 83568118751256) (lf 43432789794827) (lf 43432789794827)) (node (lf 1062952877763625100) (lf 7822284261949826400280) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611409) (lf 1071946881670430756) (lf 15906611409) (lf 15906611409)) (lf 7449927759)) (node (node (lf 117108525670547) (lf 810742494416699427) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 7084333437505344225310) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 1153051256106614792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 208914994790460)) (node (node (lf 84122774184073) (lf 963877535526600768) (lf 84122774184073) (lf 84122774184073)) (node (lf 516123) (lf 8265006131814288850990) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 8560226081394077073430) (lf 1810587) (lf 1810587)) (lf 3227943))))) (node (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (node (lf 119309428007063) (lf 116561319460942) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548459) (lf 8265096203806836424750) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1153049058022850582) (lf 1728667) (lf 1728667))) (node (node (lf 1188963496839159812) (lf 3482023) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 56628540203047) (lf 819734302253563920) (lf 56628540203047) (lf 56628540203047)) (node (lf 1459221259480481796) (lf 1107970729880502284) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990851) (lf 135255768875116) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365067) (lf 963853888912908312) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449468943) (lf 1008889885857792024) (lf 7449468943) (lf 7449468943)) (node (lf 15906414733) (lf 936839992360697894) (lf 15906414733) (lf 15906414733)) (lf 7449976937)) (node (node (lf 99516071190661) (lf 878301994438541356) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 7084360459103108497438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 91268860657676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17249001695))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 1286173) (lf 6641512492847125954576) (lf 1286173) (lf 1286173)) (node (lf 499765) (lf 8265105214304626065460) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 134151559610406) (lf 1826911) (lf 1826911))) (node (node (lf 1253513) (lf 98966985793588) (lf 1253513) (lf 1253513)) (node (lf 15637880999) (lf 6420169582758764707864) (lf 15637880999) (lf 15637880999)) (node (lf 14430036103) (lf 140747891392526) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 9003056044246666379320) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140973577) (lf 819744752848519196) (lf 1140973577) (lf 1140973577)) (node (lf 4362461201) (lf 7084324429206577840156) (lf 4362461201) (lf 4362461201)) (node (lf 100949364644900102929465358) (lf 1044942876092203076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1108019665060905138)) (node (node (lf 47832447000599) (lf 810743601377476654) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669491) (lf 1008893184392675358) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 134149948997646) (lf 119311441649815) (lf 119311441649815)) (lf 3260675))) (node (node (node (lf 11074183301) (lf 3457359) (lf 11074183301) (lf 11074183301)) (node (lf 105014031999119) (lf 8264843985735028801552) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 8265105231896812109908) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 129755526299716) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9887580933094851559428) (lf 819744752043212816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745468587) (lf 8264852997332330070040) (lf 11745468587) (lf 11745468587)) (node (lf 14564237449) (lf 1071941933532561430) (lf 14564237449) (lf 14564237449)) (node (lf 15638257863) (lf 9003074076237361938520) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 7896017197248293535772) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 1071975468972752984) (lf 16309199059) (lf 16309199059)) (lf 1103514964915290292)) (node (node (lf 100615985488019) (lf 98961281417251) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 7822239236948668891180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 9002749779680795328532) (lf 5973401625) (lf 5973401625)) (lf 3195149))) (node (node (node (lf 10134560903) (lf 3473755) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 7895981161854204739600) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 1107970729612066824) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214430691536) (lf 134154378182736) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 10537246853) (lf 774708756306296856) (lf 10537246853) (lf 10537246853)) (node (lf 59926403915789) (lf 6715425574329711493144) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 15973179502) (lf 1663115) (lf 1663115)) (lf 16040943787)) (node (node (lf 46732801155093) (lf 954852741804097566) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 8265105201110486532124) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 114358336749576) (lf 119311307530437) (lf 119311307530437)) (lf 7986815033)) (node (node (lf 48929945346069) (lf 1008906383028650038) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 7822230230848925761582) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 118757322850326) (lf 778333) (lf 778333)) (lf 3408159)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 972878684850667668) (lf 963886879429279828) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564827) (lf 7822239241346715402292) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 114360215797796) (lf 6510321749) (lf 6510321749))) (node (node (lf 10268778631) (lf 3424633) (lf 10268778631) (lf 10268778631)) (node (lf 10847144912192639614982) (lf 864770298527350800) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613957) (lf 10403037198) (lf 1613957) (lf 1613957)) (node (lf 7047258181) (lf 17181818990) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938927759) (lf 734173611149213724) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 6346391615862070296604) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062963874826322060) (lf 1098969578946330662) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 909393)) (node (node (lf 117108525670533) (lf 94568939372588) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 8264952079822667284510) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 114358605185036) (lf 65426915254343) (lf 65426915254343)) (lf 16040845503))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 103914386137229) (lf 7822104113566684741648) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 1008906378532208694) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 108863999754296) (lf 6376054863) (lf 6376054863))) (node (node (lf 5033287691) (lf 734172510832263184) (lf 5033287691) (lf 5033287691)) (node (lf 15637717129) (lf 702645109988229144) (lf 15637717129) (lf 15637717129)) (node (lf 15637995717) (lf 828747553519894548) (lf 15637995717) (lf 15637995717)) (node (lf 9003074085041038983332) (lf 9002902928456405270596) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361882121) (lf 864780749122306076) (lf 44531361882121) (lf 44531361882121)) (node (lf 532525) (lf 8264916049926136627228) (lf 532525) (lf 532525)) (node (lf 6510223439) (lf 140750642962500) (lf 6510223439) (lf 6510223439)) (lf 7852679253)) (node (node (lf 30238650327047) (lf 95668451000366) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802102669479) (lf 6641611587432091074604) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 8781587005880947834894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3449251))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (node (lf 999903581552459926) (lf 6715326490739862650896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 698140414741495816) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401323098192) (lf 17181474884) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 95117487743115) (lf 107212048023568) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772016811) (lf 7084324427007554584600) (lf 15772016811) (lf 15772016811)) (node (lf 15638077577) (lf 11141341222) (lf 15638077577) (lf 15638077577)) (node (lf 16040911015) (lf 1153055660595642472) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 878297595452440606) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 7822239228152575868956) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 140753058881640) (lf 16309182611) (lf 16309182611)) (lf 7986798647)) (node (node (lf 118208171532423) (lf 954862082686738484) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655861) (lf 7822284272944942678060) (lf 3825655861) (lf 3825655861)) (node (lf 6510288921) (lf 7674737328758622568468) (lf 6510288921) (lf 6510288921)) (lf 3244303))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 7084333429808762830864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 698140415009931276) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892581) (lf 129756868477016) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 810731499300347928) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 7896017195049270280216) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415693) (lf 2097307) (lf 14027415693) (lf 14027415693)) (lf 7315742765)) (node (node (lf 46732801122309) (lf 963877533244899358) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702859493557) (lf 7084324430306089467934) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007239381) (lf 134149546344456) (lf 134705007239381) (lf 134705007239381)) (lf 7047159865)) (node (node (lf 31337759285257) (lf 105564055650368) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 819750794927980590) (lf 12416622745) (lf 12416622745)) (node (lf 778323) (lf 135249997512726) (lf 778323) (lf 778323)) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 237595) (lf 1008922871206674499) (lf 237595) (lf 237595)) (node (lf 855787295240175770) (lf 7822284277342989189172) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820701) (lf 17181212708) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731907717) (lf 3219847) (lf 9731907717) (lf 9731907717)) (node (lf 15503581351) (lf 954842291477528592) (lf 15503581351) (lf 15503581351)) (node (lf 14295801989) (lf 882790748645785614) (lf 14295801989) (lf 14295801989)) (node (lf 7852564549) (lf 1153022670682914852) (lf 7852564549) (lf 7852564549))) (node (node (lf 711647915559436422) (lf 774704902311346204) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1071961176664260774) (lf 7084261378811794538524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523139655) (lf 891813891691561016) (lf 44535523139655) (lf 44535523139655)) (lf 860241)) (node (node (lf 7822122132367603810436) (lf 954857684640227372) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 7896026205547059920926) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 135249326424076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140753462083774))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 990895282651873420) (lf 6346382602065745772560) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 963875879145553984) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 129754720993336) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 774698303698001936) (lf 11476787339) (lf 11476787339)) (node (lf 127554490237064) (lf 6346391613663047041048) (lf 127554490237064) (lf 127554490237064)) (node (lf 14027382921) (lf 972862741596012564) (lf 14027382921) (lf 14027382921)) (node (lf 7047274535) (lf 1153051260267364422) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059469) (lf 85767142006812) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 783712102304301084) (lf 1466419) (lf 1466419)) (node (lf 1513262256791076880) (lf 1071965573368102982) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 7852433461)) (node (node (lf 100615582834835) (lf 1008901984982138926) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418967) (lf 8264925065921484406828) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 108861583835156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 7895918111459421437968) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 828747552714588168) (lf 1564855) (lf 1564855)) (node (lf 123709890961617) (lf 130855172161606) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11610988683) (lf 963849490866397200) (lf 11610988683) (lf 11610988683)) (node (lf 3020251149) (lf 8264916047727113371672) (lf 3020251149) (lf 3020251149)) (node (lf 1044949476048404616) (lf 13154607172) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1908841)) (node (node (lf 14161436819) (lf 819744752982736926) (lf 14161436819) (lf 14161436819)) (node (lf 93089501971846011145191444) (lf 7822284264148849655836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 9076428662987640897544) (lf 48933972254741) (lf 48933972254741)) (lf 16577781975)) (node (node (lf 7895918115861830975622) (lf 1008905283517022260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 963864884029276204) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272279) (lf 1153040261795479572) (lf 15101272279) (lf 15101272279)) (lf 3277077))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 12148056197) (lf 8264925050528321617936) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 828747552983023628) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 17181638744) (lf 1876131) (lf 1876131))) (node (node (lf 43432789811215) (lf 819738699561877528) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062944631225090188) (lf 7896026202248525037592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832771269) (lf 891802896575283236) (lf 14832771269) (lf 14832771269)) (lf 15906676909)) (node (node (lf 99516071190675) (lf 783720896249823267) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460773) (lf 8264916051025648255006) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771093) (lf 1153029265873731592) (lf 134704738771093) (lf 134704738771093)) (lf 1693418338057388088)) (node (node (lf 10330428896601853558792) (lf 954868679756505152) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499763) (lf 864786791201767470) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 7231952421693516349462) (lf 1827037) (lf 1827037)) (lf 3326245)))) (node (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 1286299) (lf 5756068777307456864272) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 963869282075787316) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 118758396592166) (lf 15101304989) (lf 15101304989))) (node (node (lf 1122437) (lf 3441021) (lf 1122437) (lf 1122437)) (node (lf 12416508069) (lf 8265096187314162008080) (lf 12416508069) (lf 12416508069)) (node (lf 12027664488512300269574) (lf 1044920335231418382) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443580645) (lf 7969930279830390702118) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206178758790) (lf 878297595318222876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 8264852999531353325596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 1098979474550980664) (lf 61028197523471) (lf 61028197523471)) (lf 16443662515)) (node (node (lf 7822230220957885309060) (lf 1008900885470511148) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104703966975552176150) (lf 7896071241543333707806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415315) (lf 118756785979406) (lf 135804250415315) (lf 135804250415315)) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 7084252365015470014480) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 8265105220901695832128) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 17181376568) (lf 1826975) (lf 1826975))) (node (node (lf 15944059559947) (lf 878297594512916496) (lf 15944059559947) (lf 15944059559947)) (node (lf 1400875) (lf 7084261376612771282968) (lf 1400875) (lf 1400875)) (node (lf 14564335813) (lf 882790749182656534) (lf 14564335813) (lf 14564335813)) (node (lf 7986798631) (lf 8781695128555888640080) (lf 7986798631) (lf 7986798631))) (node (node (lf 936828446616682632) (lf 963859940924637212) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 6715425576528734748700) (lf 12148170899) (lf 12148170899)) (node (lf 15101206673) (lf 1044949473161969744) (lf 15101206673) (lf 15101206673)) (lf 134706416615636)) (node (node (lf 118208171548823) (lf 864790088797028387) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 7822230229749414133804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 130851816718356) (lf 5973401685) (lf 5973401685)) (lf 3326217))) (node (node (node (lf 2617434119) (lf 3539287) (lf 2617434119) (lf 2617434119)) (node (lf 1351843) (lf 6715389541134645952528) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 972862740790706184) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 118761215164496) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95118293082253) (lf 734172511369134104) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094009381) (lf 783709903281045528) (lf 4094009381) (lf 4094009381)) (node (lf 1663051) (lf 14496235547) (lf 1663051) (lf 1663051)) (lf 1925227)) (node (node (lf 29138736029715) (lf 878307491057238046) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973740197) (lf 963856087936253980) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 82472499068936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986913385)) (node (node (lf 7896026205551422750854) (lf 878307492667850806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 8265105209906579554348) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493337) (lf 91269531746326) (lf 123709622493337) (lf 123709622493337)) (lf 3440925))) (node (node (node (lf 9739988966106397196292) (lf 3309923) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 7822230214356251344912) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 972862741059141644) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 135255500439656) (lf 1892515) (lf 1892515))) (node (node (lf 43432789794823) (lf 107212584894488) (lf 43432789794823) (lf 43432789794823)) (node (lf 1433647) (lf 7896071238244798824472) (lf 1433647) (lf 1433647)) (node (lf 14832771213) (lf 1098968479434702884) (lf 14832771213) (lf 14832771213)) (lf 7449731119)) (node (node (lf 117110136283283) (lf 810742501865848876) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 783713201815928862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 78074720927756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 208914994659388)) (node (node (lf 101715094462613) (lf 1008911880586788928) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 954858784151945262) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1153035863883120662) (lf 1827027) (lf 1827027)) (lf 3309863))))) (node (node (node (node (node (lf 1138821) (lf 3375413) (lf 1138821) (lf 1138821)) (node (lf 119309428007061) (lf 117653516173379) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548443) (lf 8265105211006091182126) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1153051257046138902) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (node (lf 10846928735012479320070) (lf 7822239221555506102288) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940565910645915652) (lf 140747891376140) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990819) (lf 17181802604) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387275) (lf 963877532842246168) (lf 96216999387275) (lf 96216999387275)) (node (lf 25841409253391) (lf 7896161310237346398232) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906611341) (lf 972868789379727398) (lf 15906611341) (lf 15906611341)) (lf 909421)) (node (node (lf 117108257235077) (lf 864785697394393132) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 810734799580200990) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 101164465455116) (lf 1761367) (lf 1761367)) (lf 17248936159))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 10478164980977407000588) (lf 6715299469142098378768) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 7822284278442500816950) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 135251071254566) (lf 6510338135) (lf 6510338135))) (node (node (lf 1138699) (lf 734170311808974864) (lf 1138699) (lf 1138699)) (node (lf 15637733513) (lf 6641530511643681980440) (lf 15637733513) (lf 15637733513)) (node (lf 1035945575395639430) (lf 10403086356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 1153051259327840312) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 819740898585133084) (lf 44531361898505) (lf 44531361898505)) (node (lf 532527) (lf 774704903049543708) (lf 532527) (lf 532527)) (node (lf 100949364644900102929432590) (lf 1071964473856475204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007157)) (node (node (lf 30238650327059) (lf 819750800632234030) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015777091735) (lf 7896161313535881281566) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 135249460641806) (lf 135804250415255) (lf 135804250415255)) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3490127) (lf 13221666949) (lf 13221666949)) (node (lf 122606218043535) (lf 6346391609265000529936) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 698134917183275016) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 130855037943876) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9887652990688889487364) (lf 864780748316999696) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611234443) (lf 6420241640352802766872) (lf 11611234443) (lf 11611234443)) (node (lf 15637979273) (lf 1098963531296833558) (lf 15637979273) (lf 15637979273)) (node (lf 15638257831) (lf 1153051261475323992) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 774708756708950046) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 8264952078723155656732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 140751985139800) (lf 14295916691) (lf 14295916691)) (lf 134705476960436)) (node (node (lf 118208171532435) (lf 98966985883700) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 7896026213243641315372) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 1153011674492731412) (lf 6510288981) (lf 6510288981)) (lf 3244301))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 10773132750418740527108) (lf 8264916043329066860560) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231151800) (lf 140747891343368) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 135253889826896) (lf 843877) (lf 843877))) (node (node (lf 11610988677) (lf 878296495538143256) (lf 11610988677) (lf 11610988677)) (node (lf 130303739125925) (lf 7084360455804573614104) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 16375832692) (lf 15772246155) (lf 15772246155)) (lf 1071986469458493610)) (node (node (lf 29139004465157) (lf 954849988058832926) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322573461) (lf 6420241643651337650206) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771155) (lf 118756383326216) (lf 134704738771155) (lf 134704738771155)) (lf 7852597337)) (node (node (lf 31337759301641) (lf 1008906378532118582) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 7896017207143898185774) (lf 12416639129) (lf 12416639129)) (node (lf 761939) (lf 127553416003606) (lf 761939) (lf 761939)) (lf 3440927)))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 7969822186296669536392) (lf 963886874261880899) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466539) (lf 7896026217641687826484) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 129753378816036) (lf 794717) (lf 794717))) (node (node (lf 10268778631) (lf 3449251) (lf 10268778631) (lf 10268778631)) (node (lf 88859811120685952352403462) (lf 7822284257551779889168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369674949) (lf 738675560569667598) (lf 15369674949) (lf 15369674949)) (node (lf 7047258149) (lf 135256305746036) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911371) (lf 711654507528044572) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 6420178592157042720796) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472298791052) (lf 1107976778201088038) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 7315726417)) (node (node (lf 117110136348821) (lf 107213927071788) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508519) (lf 7084369466302363254814) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 118756651761676) (lf 48934106488855) (lf 48934106488855)) (lf 140753999085790))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 846763051944411276) (lf 7895891089861657165840) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 8265096208204882935862) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 114361557975096) (lf 6376054815) (lf 6376054815))) (node (node (lf 80396297311661228071944203) (lf 878287698908119056) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15637880969) (lf 7822122132363240767512) (lf 15637880969) (lf 15637880969)) (node (lf 13356277897) (lf 882790749048438804) (lf 13356277897) (lf 13356277897)) (node (lf 1892455) (lf 9002947964452679057476) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 864776894858919964) (lf 5435957261) (lf 5435957261)) (node (lf 368657) (lf 6641611578635998052380) (lf 368657) (lf 368657)) (node (lf 53331750412305) (lf 936857584546742342) (lf 53331750412305) (lf 53331750412305)) (lf 958565)) (node (node (lf 47830836371463) (lf 107214061289518) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669463) (lf 7084333445201925619756) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 8781623034677966864398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3482023))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1006706695) (lf 1006706695)) (node (lf 999903581552459918) (lf 7084261372214724771856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581247) (lf 10402988040) (lf 1581247) (lf 1581247)) (node (lf 123710025179345) (lf 114362497499206) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9731940491) (lf 954842291477438480) (lf 9731940491) (lf 9731940491)) (node (lf 8633859947400709554314) (lf 774702704026288152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638143113) (lf 12348489755) (lf 15638143113) (lf 15638143113)) (node (lf 16577781959) (lf 1153055660864077932) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 810737553727979550) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 7896026204447548293148) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 1099009161364930670) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986667575)) (node (node (lf 118209782210711) (lf 954870335466537012) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 7896071249239915102252) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509781) (lf 9002902902068126203924) (lf 123709622509781) (lf 123709622509781)) (lf 3490067))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 12148121765) (lf 783705505234534416) (lf 12148121765) (lf 12148121765)) (node (lf 140750441906360) (lf 10403020812) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925349) (lf 130856380121176) (lf 1925349) (lf 1925349))) (node (node (lf 17043571204107) (lf 810737553325326360) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304812884109) (lf 8264952076524132401176) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906463941) (lf 747687708499165220) (lf 15906463941) (lf 15906463941)) (lf 893029)) (node (node (lf 83417800140907063963435012) (lf 1008895937332641822) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 774706002561171486) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 135249057988616) (lf 121510599237781) (lf 121510599237781)) (lf 1693418338862825560)) (node (node (lf 48929945329673) (lf 105558351306816) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526425) (lf 7822239238048180518958) (lf 12953526425) (lf 12953526425)) (node (lf 778267) (lf 17181098006) (lf 778267) (lf 778267)) (lf 3195173)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 253979) (lf 1008922877850550356) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 7896071253637961613364) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 101166210285606) (lf 761885) (lf 761885))) (node (node (lf 9731907717) (lf 3375485) (lf 9731907717) (lf 9731907717)) (node (lf 12282290311) (lf 963849490866487312) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 891797947900542990) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1153030367264423972) (lf 7852564517) (lf 7852564517))) (node (node (lf 783705509597364358) (lf 878296495806578716) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1071952929991475342) (lf 711654508266242076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806791) (lf 936849887965347896) (lf 61028331806791) (lf 61028331806791)) (lf 1657385143260479568)) (node (node (lf 7822230220957885309074) (lf 954870334929666092) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 8264961087021922041886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 17181016076) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 135255903944894))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 8117414155484147122316) (lf 6420169578360718196752) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 1008911876090347584) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 130854232637496) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624270987) (lf 774708755769425936) (lf 13624270987) (lf 13624270987)) (node (lf 1044936279761125512) (lf 6420178589958019465240) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15638143175) (lf 1071941933398343700) (lf 15638143175) (lf 15638143175)) (node (lf 7449927751) (lf 1153052359779008582) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697059465) (lf 107212853329948) (lf 114908697059465) (lf 114908697059465)) (node (lf 3691421747) (lf 7822203199355556839452) (lf 3691421747) (lf 3691421747)) (node (lf 1843409) (lf 1107994370387132486) (lf 1843409) (lf 1843409)) (lf 7852433461)) (node (node (lf 118207768879251) (lf 1008901980485607470) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322663) (lf 6715425585324827770924) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 114359142055956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 319523) (lf 8264852992934283558928) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 882790748243132424) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 134153707094086) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 86321394720901) (lf 963877532305375248) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315234859) (lf 6641611576436974796824) (lf 7315234859) (lf 7315234859)) (node (lf 1044953874094915720) (lf 13288128539) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 860261)) (node (node (lf 7748434236364146507923) (lf 819741998096760862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 7896071240443822080028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 78074452492296) (lf 64327403610133) (lf 64327403610133)) (lf 16577781943)) (node (node (lf 7896026205551489900690) (lf 1008905279020490804) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543157) (lf 1008900880974069804) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509721) (lf 9003074038853966594068) (lf 123709622509721) (lf 123709622509721)) (lf 3424537))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15369412773) (lf 6715425569931664982032) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 882790748511567884) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 129757942218856) (lf 1925351) (lf 1925351))) (node (node (lf 43433863553039) (lf 864780748853870616) (lf 43433863553039) (lf 43433863553039)) (node (lf 1062952877763674252) (lf 8264961083723387158552) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906513093) (lf 972867689868099620) (lf 15906513093) (lf 15906513093)) (lf 130307833233580)) (node (node (lf 117108257235091) (lf 783720904101576748) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 6641611579735509680158) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206549) (lf 1153035862943596552) (lf 134705007206549) (lf 134705007206549)) (lf 1693417238545760312)) (node (node (lf 10330573028832560988180) (lf 954870336271843392) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499739) (lf 7822284274044454305838) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 7674737329858134196246) (lf 1810643) (lf 1810643)) (lf 3162407)))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 1302683) (lf 5829855753602429288464) (lf 1302683) (lf 1302683)) (node (lf 532541) (lf 1008905279020580916) (lf 532541) (lf 532541)) (node (lf 1810645) (lf 127554489745446) (lf 1810645) (lf 1810645))) (node (node (lf 10268844169) (lf 3506557) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 8265105194513416765456) (lf 11208532105) (lf 11208532105)) (node (lf 12027736546106338197510) (lf 1071941932995690510) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241445) (lf 9076734924254977064998) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 810737553593761820) (lf 1187857) (lf 1187857)) (node (lf 4362461229) (lf 6420241642551826022428) (lf 4362461229) (lf 4362461229)) (node (lf 100949364644900102929465414) (lf 891820488761327684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577880275)) (node (node (lf 1237015) (lf 1008900880973979692) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 8265006123018195828766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 127552879132686) (lf 119311441748119) (lf 119311441748119)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 702640711941718032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 963886874261880910) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 108864805060676) (lf 1843297) (lf 1843297))) (node (node (lf 15944059559941) (lf 810737552788455440) (lf 15944059559941) (lf 15944059559941)) (node (lf 3154485291) (lf 711652309242986520) (lf 3154485291) (lf 3154485291)) (node (lf 15638077637) (lf 891797948437413910) (lf 15638077637) (lf 15638077637)) (node (lf 6912794663) (lf 9003056057440805912656) (lf 6912794663) (lf 6912794663))) (node (node (lf 114358941237388) (lf 963877533110681628) (lf 114358941237388) (lf 114358941237388)) (node (lf 16308936883) (lf 7084360458003596869660) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1071971070926241872) (lf 1728595) (lf 1728595)) (lf 134706416615604)) (node (node (lf 100615582834823) (lf 864790095440904244) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925142) (lf 7896017206044386557996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 134150351650836) (lf 48934106603545) (lf 48934106603545)) (lf 3457291))) (node (node (node (lf 4764917767) (lf 3359067) (lf 4764917767) (lf 4764917767)) (node (lf 1368227) (lf 7084324422609508073488) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 1044920334828765192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 127557308317776) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10537279629) (lf 878287699444989976) (lf 10537279629) (lf 10537279629)) (node (lf 3020201997) (lf 7822203197156533583896) (lf 3020201997) (lf 3020201997)) (node (lf 7181295691) (lf 14496784472) (lf 7181295691) (lf 7181295691)) (lf 16040960235)) (node (node (lf 15944596496389) (lf 89620801503262) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973740181) (lf 1008892084881047580) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 6789077433839769534472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986913369)) (node (node (lf 1253401) (lf 100060793167926) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 6715425586424339398702) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 101165136543766) (lf 14564368537) (lf 14564368537)) (lf 3490077))) (node (node (node (lf 1188959098322862084) (lf 3285391) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8412526040113556504708) (lf 7896017190651223769104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1044920335097200652) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 17181769832) (lf 1990891) (lf 1990891))) (node (node (lf 43433863667727) (lf 954852741401444376) (lf 43433863667727) (lf 43433863667727)) (node (lf 3154468903) (lf 8265006119719660945432) (lf 3154468903) (lf 3154468903)) (node (lf 15906513037) (lf 1107975678689460260) (lf 15906513037) (lf 15906513037)) (lf 16040943791)) (node (node (lf 86321931657349) (lf 810742495423397932) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 7822203200455068467230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 81373255860236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 208914457788476)) (node (node (lf 119307280507029) (lf 1008911876090257472) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584834534455200006170) (lf 963865983540903982) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827019) (lf 9002983967960930648086) (lf 1827019) (lf 1827019)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p35231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22543dc4805910e20127fdc7870c11212e7fa884a9fd311cc24f8fdf80fe20e641c88930f6d3f6e008801702293f6616283129133156c428c89d0ad7223c42843718c7e1e6a177c6a10dee0bbc28285010f0e1e0c3c4856b1fb2226432e85710e8e101c2098ceb0eca0bc41b887151a2d226635086f705de14143c387830f1215ac7ec840708261e6c44c86d50e8e15c47ef4fd98a0214143508fd909121d1a7eccfd90f3619742618ce09fb310cc20988999fb23d121b2c8a3102d0bbe35082ef194e1e247ed86f706ca0b1438186790e7a3fa439f426d84aa3d8413647ab91321eac43786469ff310fc22f4fe99dc63fa2446c89d0ee61eb63d6888c8ef3183c3bc4ff788e212126c0c02f006e36027fac8931071329e2fd86070a150d9617787891fb61a8437b8365194d3fce38a8e0c9fd7095413443658d420bac20a871d06ca1cfa653c2f1086610bc7f4874685df1e1c7ed86a10dee3b7407382ed09e6035428382ef194e18247eb85670e79329e1108feb0d0a1a1c65380209fdf0c4c3814ca78cf21e243c18ff1194e023415883ef0bc21e6a653c41104423fbc3a381951dc60dec3cd83df01220ad425b85d5194d3fbe7f782b3099e0ac27f7cfef01220ad27f8c2930e053fbe2ba82a5055e12dc2ed85d10f360f8c6534fed884a1dea653c221043e075c6758ca7197233346278cd9072a07842c98af49fd7104439e873f0aea0dec1f48fe98bb61e6a7edc6a10dee3b743c387891fb6088420385fb0c0a181c32e850b0f36039c2328ee30e8e15f47f3c3ef03253f7e6758cdf0ec633827edc7890f0e1a8437b8fdb09e6141c17482ef0cba182420a879b0e3611941b0873e9fb71e243c386a10dee3f6c33c871d1fbe186c30f879b1dc61d1a7f2c4710d1a12127f1c7c70fe13f8638a8e6a9fbf1e243c3865d0f3610bc7eec703058a10527edc6a10e7a1cfc30f84330cba142c3cd86030afa0dcc232456b8d4213bc28087870c121c6c2b5873c9fb30dc41784fd78e3618227eacfd5025e048c6cd4fd59afa04a46c64fd3829606527e8c45b04993f3e0de863b04a13f3631e845b0f293bf62298efc9f97187c244850a9f9318e43ac87929f8f085c22281a1047d3f1610b844701fe09027e1c87510ee20a2126c21f04993f0631a8799089e1e527dfc62f042e068c11e8fbd8b3211be7b387e6833b085432385570451065e0cb8009033911b6237840108d91e8e3dc87a180061e8c3d044a780e6129a3ebc88f0fad129e23d85ab0d9e129a7ddc4590f2d3ee634782689f6f11543c84fb5868610527d9c61f0a1d3ec619d83bc9f5f005c0ea4fad829607627d5c47904ba01240104fa98a8618223e9c8950fa53e9e64f8608906b21ac41a4fa5912a1fba7d1c7190eb53e860a684148feb01141bc81988f531ea43fa40b9844602e27b4c0b702291f8e7b487e29f3f1b2c36983149f3b09c401047b38fd619243d988789f3718ac3188bd69f0f3e1c3f14f998a423e5e3d787e89f2b0a6c36686d10f2d3e4e12f829a9f2305440e94f8f8296074a7c6c5370cb91f7e30e87de9f1710dc1194f898c52184429086491087210c7c3c8a310d93e160c6817b00413e0e0bb818700413e0633f873e9eff0b1418c42338c4208ca7bec61f0af93dee3678f7988f6129a7bbcf6b0c913dd61f78f449ee711ec36984a69ecb08747b24f7184be1b4c14d48338c3614dc28540c9819220cc3e3c8870f8d3d8e10e8f6290ff228c42147d590fe1f527b7c7190e7920363d9880c9edb2254418485591462152422c7db10dd1ebe3d788449ed73bbc4374f699146225a7b3c7ad10b13d963118f63886208d27b0c83510d61fca7afc42f1e753b763118edc9ebb202c44787dc9eb7087c11181149eb31ccc212877c9eaf1b7c37b4f559016223c44e4f53858a0c527a8c2c50dea09cc1794f4f85e21054132833506ad3d363d8889e9e9702ec3748f3a9e93064424a858491071ebc4414f17884e3c5a7a3ceef1e6d3d1621784649e6f108c79b4f4387de11927a0c3eb1dc13cfe07282349e7b098413184149e770b1417b47f78fee224c4174f398ebe1d7473547b58f6a203c1cd4f0f887a3c3a79bc6170e661df279ac43d1e053cce784845e9e6320943edc89b0fb5200621982c504de3cbc27f82f28f3f1e7c40082c29e5f09bc796c43305e1093e088824e9e57054c126480991362022794c47d08fe1822793c33706b13c962de85410abd3c8e2a085989e4310cc78fc27905e13c7624a80209e371df40ac87270afd3c6622f8f090efd3c5e30b86f10efd3c5619d8f0c9e271104788c7331e1f117c784877c9e1b0b1421984149e17085430b82289e133bbc4124f07886a060476a4f05846a08c421a81989e070cdc1cd4f0187ce084277fc6170ef93bf610f81bb04993bee3f6811b91261fda08cc119001e046a415c7b3105521ee3cf887b0cd53be604681bf04213bde0a580209deb087c1274ef38a8615fa778c275056d3bbe44d88989ddb208c775c8a30fc53ba605d82f69dcf119420183bc9dcb17a42924ee387d23b8621684649dbf10cc1794edd843a03a43efc43704691ec63d887de9db714b476cc6290c9108ce10e818304653b5e33f8677043e09340de81bb0eb53b5610e82329da70854308841d04513b4610b862b088208fa326c0a50425192e32685e50c95) (ReplayFast.packedGroup 6 0x4366202823487470e8c0ec50d786e615ea86ac8190fb1434e3658f789127016444950d188b6433e31e8ef4a19b186c28450cb870e0762864c17d02ad431e0d284a0a18b0cec1be47ff86021ffa861c4311da943062268248a17f0cf40ab509d94f60f5c54650718c4608c2829c57d0c06142a826c63d0495406e2ff865c9f73139405c4f9599ea18227a4c82308bd3cfe775823e9e6b016484e4f058d6a0a2a451c7d52025226e22883bc912b032c0104893a1761afc18087d4911f3bbc78b48878c6e3bd2420c61d04611ffe081888705151f5642087ff0515000e3ea8002910b1a84838419d8c22067243ec053209921de10e8f04890b11c4242438d80c20e32177c6df05dd21d612f8f9490d7013c84e486980a6419a1cac0610729219e239905290cb053480d486384aa3ee2430c61f1e9108a610a82288477085c11d4241842e090242fc6231e7d099e12a826684d70954135422b842a08aa113c215044d120e2388482905b0f2479a4243842e090a11fc217047d08f610b823c851f095c147428784ae0a1a250c47309410a2e12b828a8513095c144424f88ae093a24ec473093902be41680ae902b20b440a47eb905a1faa3f0c82d0fc1200e43b8802829321dc0a4484790ee21d2410c877108d1ef641087bc8f4f21ac3d3483f90d620fa3e4c86b0f911e9644287a49017223c40547cf91361f3a3dfc89b0f7d20664518818901f228c40747c5912a1f123cec8930f3919ae43e866a8be721a42f9481d90c617ca40dc8650be5206642f85f29007219c2f947cf90c217ca1ffc81d07fd1f0640d83fe8f7f20641ff42c390060b0a0a4c7cf029102be3e080ae8f4b1efc05740038f4a000a3cec79d00051e9e3d380028b6b1a842da50bd8cfe1bda85dc6bf00c2146424f5087843a421a844c05b211142e630e9020a097173c825506b80c241aa81ac25d206909a63498268a02701848094d81806636027e7c21f1f9d3f163188fc4a16f112c7a247df843a1f7a0abc22102ad0b3e13082ce845f08741174231843a08c211bc21d046d09fe12e827e868f098c1a3454f88fe153a125c21f0495094610f82508493087c1244eff88563bfa7e4c4551f913dc603a8f70a16b103c20583bca167150c2d650b18366008217dc10500410bd617a840505f542be0348f78a15b00d482a4f1588a23c52855c34903311ffe41087fea1531394287448580621212853c017022d20c601a84730ff222544188484a073188c81c50a590de213e44d884ea0ab11c43469054a13f11cc84f4f7380ea3dca243c471090d0a3612b828c8243048403f429b80e2097c1dc829aa1471a847b750a1804e07bc040509f8b1e12822fec2570bf921662f98859111e218a84ec6b520cd426e0598608a13301bc7bc5097825601fa84ad00700f515a62b48608a127187c2bf47cb91261f2a842c2052109424600b811ca11f18d433048179146205c1ff508d88660e0a833c25720cd0e362c7838ca1171c0c33f875aa1131adc28e849e907b19fc381438d88e61afc41e838d20d516162278ee28b0316042fb8584a0b71afc030847307a61714835883da0b612823e6c1030f9a20f2843c621046142162d383af03ad0d7e1b5835f0829021612b8084a1070dcc0cb50818cf619f4010507f8746105283ec2fd022d0e56239839520a641ac82dd05b107d41ee28184f10c1141e62d381d8a0cb18e43ca43b780aa41921d9c71d08290e3e1d983b70829021635e838e8107116420a400181060004042507788e200ac24350758dbe1c0a7d6c1fd1f5941ce1488702a0e316d41628f2f0e8141be3ed87e49ffb3ff441845778aee1cf2836c2570d7a0e54146506b84ae1afc146506988b618f43c9500984ae079c1c690090105419e180828aa0cb11cc35d858d0941418e22d90618c7a093282fc573032941767b6883aa0b721ac3fe459f8b42167c30445fd86060a2a2dac6f70cfe1cf22a9c4710d2a154c24345b38b6617f42da50598ba6415e2a185b0a0ab1554243405d872a0172829c6bb0b2612823ddc081078721ac3dd43c1878210241e1405d84ae0172828c44f1e81221e3fd87cd910e1f32827c00503a9413612b828b200e020202ec6b500ba0a321c2c27503220e061c284030701412e30c90498c661972823c1bd0c7616c2822c1830c4215fa821c5370e8d410620f8429177140fe2fa81db88aa1e4a0ebc1db0022075a81ece911c2a0d4c6e1503b8296064a3a3c6190bb619723a0c7470ce21d0281cc01701a63c1281bc5370c36144a81ac6ab04fd40ce05880eaa0631c6439f43a98c3640ba1d2c3a9074a1052817c6350cb940b622883baa0571a1c0104dad82960752557c6fd1b590b962e38aae84d3095401782e504d10d961ff8365112d3cae10f8f2b0c1140a60bd902285371b4414d46638f32198a813c44b1efd40962178665889e11aa331c6650bea198a40fc3ff105a207a409c88f1025408e3108ed4846b087411a50218c6e197280fc5450e4940760588114a0370d7c0c9501984c20b1c0104fe980aa3fa27f3cee31fcd0e3e1c7828ca02f0bf4381501580261a2a809c6bf093f11cc24f501188e60184250500f86761052806c20503a9402e12f86cd0d154026146900782361eda802c14d0325400e15482f09aab04bc0988d54a0031ccc3988a7c9fff01fc3f7c7ef1ffb)) (q (ReplayFast.packedGroup 6 0x49dc25f8510a4ef1c4c70652759fee3ff403f52738446087c938c311023949be315922ca4db1c1c6724305a4da0c141808d0aa4db181c30085fb0c0a32441818fa6a4d7088c10f811ca4d33eac28852678446087c08e8f5b05fa047c88744c1898217ec3038510a4cb1074931c44108bd13069318607044217ec1118fab098104de09b8f5a8983143c25f84c10569498e30382210bf6088c12f802124c311e4288525f80aa01fa92ec221044625e44bb8020a4b7068c11e525985220f9c15c525783120fb41074f198c1e3c62413c813104d49563718608a4a7098412f8312a4a3188405b8608a49f18448ba524d838e0734010524b8a8617442be524986f248823a5c47908fa1422395c74b0e561dca923c4530c76073c126524589b6134c3628f78a4871844914524188a606ec124523f8c7606f4126523d88a6072c124523b8c2248a44228646a47314bc31492378c2248a44228648a46b03d4297824124673e1c325523181ca08da917c6030bfe16c2916c24124573e1c32352138ba6484a914c427018208aa2cec59d0c11489e2a085bf0abd48960c08380a44701bc2db52218d5209fa90fc293056148761f3829705610c6e31c8792862f0c6c2058316a437060c84351f7886a47da90cc5411031485e14883c0a3f71d648fd52158e921e4a909c1830af942d614890b50629484622c8794a41f3bbc8b5520d8c3a3c1a905c0df0461482607a91a8a40f18cc2eb865c88d3113c3cc8468a40b203c40352038c1e3d620abc54b02ad480621891ff88963d0a234c42d07d611a28fed1d7113947ee0e183bea2b317748ac51f98c6a197a8fbc181045d461e0ac9186a3eb112c7a051f386e61cfa0a7c14f0e3f1c7c2a751f1875601c47c751ef885a11a28f6c88d1dfd423e3cc908ea3d73d541ab51558c324552811c431204547a61488314a3cf1014200840305220c543c183bca3cb0cdc1e68356a3c718342e38642a3c3037c7b243fd87fa0b4c1ab51df813e08228eec5bd0e621dca8edc5410b7a16628ecc6350f2d475e2b5855ea3ab0a6481651d38f4e19aa876c44921d94746450916aa39f1ccc8d551cd87c611928e5c337079a46528e4c42f2389471e137833d06f547162278464a37f10cc8df51c38a76186c32e40cd81b203328e0c2c508b20c628dfc33b237b09bc1bd40cd819a00828ddc26f056146e63d78524a36f027c10951b59006227a429c74f105920364068852a3670cdc8d8c737232946be309877322a61df28d6c0e1028546ae19b9195884a46528d4c4450c5e06c43a782430736469e40987e6a2b318d48ac519b886e466a8d2c6350a7619728d1c135205d46862a38156a33f1f84429519d905622428cdc61d229d466644b8f58a32f18c407f8242a32b0d64405889d0ef9464e1f7808d04214646217844f1e85463e21586170dd21dfa8c6c18106fd462e137837ca2c710bc8b151898a8616ba8c3c72706fd406e80d850ea30b06241bf518380c604728c0c89f108e190a8bfc6131eb145f61b987409f2f3e5c292517b8c6e3bf28adc45722b545e62e0864aa2df10bc8b7517781760994178517582c208a28b9ceef1eb145c620582f2a2df113c3cc846aa2db184c398877ca2d71cc477f5169831e3b528b3c44f08d145962b5855aa2c7112c23545678ace18228b0c61d2185457e0d2839aa2bb0cdc40b51558c6645528adc10d110d456630c865ea2af0fbc23651558b9e197a8a9c7ad1139454644e87ad0eed453e06e8234a29b0a44189514b8c3a3d8a8a4c61d04691f0602986bf010220e425043938d3244121c8ca2b144603fc50f42dd83da00d43f780008357095423987b90f6e3e9408d8ff51fd641ac24f84a105ba0b4c1c9839103561f043d084e10f493bde0358ef6a28f04c400051458d7e0a2a8a1d10502563ffa8a0c3c3000144fe0a68346a27b09fc0748196a27701b484f47f58aea1fd2848c06b21220772890c02902563ffc8905139a13e0c440e7811ca26f04ac00051358c6a1e4a82ac02721423ff482a51338082050a898cf6d00563f92897d017051520f633c883ca25b14647f4512b869a099a894c7fd078601fa1a9c69706a601ec3f7826aa1571a6485551278c763bd2892c71d068d448e42b8594a2431a3c882511f8dca0b3a090c025009e048288ec14b06de06622aac6990aa917f635c85fca2370b7c06351198d7221a288bc34f0d2e09aa88ac6991fed444e35b8025025a145c7f446e789c61b9a888c33b077d443e03f9007051501f60279089107201f2886c79d22171f0c063510988923b8a883c063026602c483e5105805e0b7c7f54035806a440e1a6826aa20315ac40e50ff8bea16c279dc4331e7543f60db8156a1f700dc34c8555069a43e641b87a904d515562aa84868fab1f5425050f78d323fac87acf61090d43ce217846508160bda878c18121df10d43118ed4a15700dc243826b0aa242aa289c79b08c21e5a286c50d0bf2144a865c11b20fa41ac00b90ca91471afc03083030a2e228a86fc03521bd41f635f8061023641f4145509f86221b347c942fb82960bec6d6456f8a9a1c840ab45698ade15a202fc05f213d43b61f28464a1d7112423350e98c8e1f3c43747cd80b6422418287cca1cf0cec1bd50e5859a1a2a871c6c120e9438631190c2a1bf155424150dd88aa105286dc7db1da5) (q (ReplayFast.packedGroup 6 0x1f34206831904ba08841118271004204e445e4c4b862a49aa442c025005631da419c4070826012c17886af0446104c206821f023a0a8418a404b8d5e130427b804b098213dc3038413081a20cc29c8c5506321f3444287ff8ffe0c9c1918a5e910b1f34209840d0632101c4428305054a1192447cf810ded221610e8a7514b228dc53786111db621ee447886e8fff29641968a6c8dbb1adc7f4404b8d5e31846238413081a012c62983150d7249ac62480a9024601643ff851d09663162025c6af09821a6c62386f70dba088c11086830d02008443d8c571896088c11084c10d361bdc3418681004219fc150804b110a064439f4c4b806249ac1508c4918a202a409182df0d3244147f180c690f7315c6308c4b0966316435b887a98ab14e47ad487b8542318c34a803108e2314412a91050fda1fcc43d88350e5a121a625cc5718c61a546308413080e10342fd84110c0a314c18a830324d6312402c8d4f008a0aac625858306fe317462a4d4f98a631448828efb0bf931762ac835117c91abe26086df09ee353c62e82a10d5e311c6288c5705be0e4c01787f10f8e49a49398c488d5f130436f8c5d05421abc698c029004a31c2357c223043e130436f8c5d0a72045415084f70d5e01546988cf318ee04ac16f807f192a1ee43e292689a631abc02a84c10dbe31741508223043e132429c81150f9a01fc3dc87b71eda3fd47fb84830cce1a6466485bd19ed1abe26086df09661b0427b8d1f18f234c441b8ff70d3233d415086ae9a6304ac3de8d31024249ac64b4d4f80b633826a6c045249133fe23d8f9c99fb01547ef83b6998f1e0c6a64c5d8d821abe209840d0446087c29c8703022a0c4a1d6c7b900f5016e1108223075a016c67e8c5d1f5633fc012812b0d5e331c3b2805500fe1ee47b6870b1fca349a663c6af075a33f4258870b1a89328e02784b119351d963858d348d5f0eb467e8223044231747d587651a9e016c67f812b004a130465184b1198e1abc3668d0300a6499c03f8c970f6e046c4354cc78d1a1b7c01287031a62331c3dc4d31804a048403f8c9700a60c446814ca389820eb467e8c5d0eca34c411182211f561b546514d318dbe1a9412e8601081a3c7c698847b0d961a2c7bc87510f253c7e2588d389a9f348c2588d1e8ecb016c1d68cfd18ba33fc0958025044608847d586b300aa01fc3db8ff51992161c6a78d230442087c69687831a561d944338d13201a32f26a7c05b075a33f462e8cff025600946a74cff844608847d58c7d19fe31da78ec0551fbe332267fc02b096233fc6a78c7898bb33f402d83ad0982317463e8c71005212c463c8cff1a9e13dc63b4d4f80aa01fc632c7b91eda3f9262eccfd00b60eb462e8c6500aa44846654c5d8962317467b4cff823e3d6c3e64cfd8e2a336a655c2fd24d5319e9418cbc98cb1b5430386010bf618147ca91210e16014c02780511a6a340c64b8cbf213e0eac15d4c5da2421c2c029804f1a8a341c9398c9a989b04c40958c7a8f9b04940958c6880b7016c3858c608d4702a4091851d0f99016e2608c670d46315c1d68c5d188e32ac36a8223043e12c462c86b30f06319467e8cff023a41d462486cd00b6219c2508c4d0b0e49f267fccff00c2016c6298311189133fe110821f10ce1284626858703aa49640ee4cfd80621a3441d8cc79eda3fda351c4c10826088420382230d4532ae38a8c5a875b13042098221080e088c65583ad18ae1a8e3518fab05e21c2c7ab8c6099471304352825d0dbe08842fd84110c0a088c94384d700421b2c022868b0f0615f478f8724875b16e426084130442101c111876d0ece1d8c6638fab05e2328c78e8c831a3a33f4890870b00a6013c6a78d0d19420eb484f4ca3990a33fc890870b00a6013c6a88d0f24e6328a78ed0a30d4611e411082230dee1a0c78e4cc78bf618146898d29198e34aa655c5b9098212043b687670ec632ac2fd860518aa318c6328cc78d42428c38c91f30af932ae3b1876d0056420c655882f02363fd4385913923e2331c8568055199217140404cc7998e1b2c3678d50a3e3014c145832900fd44e6841870b0ec61abc35986b5198e42b669a8d370f0634e2841d1310f71329665287831945332602a84a0998f16e4300860504463de46638d0f0b62354464291390242328a663c4a7198e1e0c64092851989331e6649285190d32ae015868d090242b424385530aa233448f8812b226e01fc0ef8cc700a6087468690831955331e8f8812b00fe015489b81e903be0884111825f053a331c658804b2511331e10e821f198d47c610e8c6b19060dcc0cb81df03fa02040288c6c998f47c40cb8373198d4a2623d8020a0171b7c805528788f211ec26b50d7844208742fd8605032a435c0c9528583d244da941c221043e16940ea4f1f8826101c2da8f1f0e8140ae11082230d0a40aa940c05524ff07cc04050818442088c840527d84421034208821f03aa077410283bca4f71fbc03d526da4da09a2260c4c119c549a60548123018d13062609269189e17ec303803d0a2149a69348c6ea4f30154111821f023a0c4463992778d7e499a934d26924e31c44670526d8fe60f0c89b52698c0e17ec28792690d2644143f983c324da13040118223043e12cc8a1812100aa014c64b92711a0549a630382210bf6088c93486070bf6) (ReplayFast.packedGroup 6 0x1fc3dc87b702363fd465c8ce30dbe219c41f8f0505fa353c89884f71a5520fe68787831a210e566998c7f1a12330c01286bf072a01fc6a587b71a7a353a351cce30dbe00f4042806b00da3ffc351883f1a66342466183951a9e352a41fcfff010a00f4035804d000a012c63487fd078620fc03f8001110a009401381df18f231b46358c470d66017c63e4c699ffe02143518ce30dbe00f4035806d1a9e31a46818cbf00ba34da634c03d010a01ac03687151a0a33041ca8d408d4700f4036804d05fa1a8c6998d0318d23c12351c03d009a012c3518c7f1a12009435f910e8d4700f4026804b0e2a1a8a634c03d009a012c3fe83c300fe009463746a398f6341401291291e0904866368c73072a3212042cfff010a34cc64b8c7919c604843db811b1e6a340c01e8c9d0ec902167ff803d009a012c35186b3010a31a4012807f1fd21ee43db8f6d1fea329463b870b193d31de0388c8b0df21c5463b4ca5807a01c467185190a3a31dc6628c9d8dbe1b347f84c77809a219c7f28c771a7e35043c18d4298ef338c27b8d271a561e0c6964c698d66338c6348fdf0f721edc7b68ff5093e146463d84f7110a3f9463b408599c60214442802518d231cc44984f718f5021603c803d00ee1acc026804b0c0e18042fd8605043e01fc3db811b1fea12842c38c9d192217f48358fa7070e075c652807f0f6e046c67e8085193608146494c9d807a0134025807f0f6e046c3dc8f6d0d663fa428c8ce31e6a341427b8fe51a011a8e01e804d009631fc64e802500fe1edc08d86a3198601c46848cc78d7e21a2351cc9d18fe00f43518d4900960134012807f0f6e3fd44338cc71a95417e647908919f5416e28e8fe8a01b1d642db4fff881a00f4037841300ea0c4c67184c11ffe327c3858c9c9fff3f7c3db811b1fc621ac88c8d489fc734243858d0a820332646608c7b1a0a3f7c01280a9060204027efc12118dd3eae7bb877e9f3b1d641e24f958d9a41d27c0c13300793c7e11082230d021a0c0104d4f8d921c0a69ec2fd02360a2a080c1010f6d33fe110822304be01d40104cd18d3200dc334cfff1fd50a1e029807e8203095c3e5811b05160a1c0808669034e1e72655c005023931c6036811c98c734fc2fe8d0498c334d46628d0b026e351262dc61708561dfa62bceed08bd146e626851b0a3234d262ac6170efd313630386010bf6181464c8fa70a2e325a625c16317f9311e110821d20bd000e001817089831b2c83a413783d2163c3e0404b807a31bc091812b191a018c627403d8982012c01e8c6f024604da260c04b014602742098221080e088c260802104ba0bc462388b6898300f402584b50996130427b80a5014622ac6378cd919be312c14f82a9199a416c6684c4b999633541c9c037072504de09b8c8c80b71c2c640403d8c0e012c02d85fb04be00f42854c47988e31ba02dc05b0096329c2578cd8935b33bc1808c8e807b08841118479007a008202dccdb0096104c110840d0446016c6258313189a31cc63481290a320c044d68a6f012a0082626cc4b0c0e016c66d804b0bf6142c2068413062604bc1108223007a42040108683189a1c0c1824c4d814622ea625c04b01463d6a623c2df19951abe209840d1895016e30385fb08f2142a025c413081a088c10f804b0d5e311c62d8d2f189a016c69f8c55062a341408e8303027a326428e8a6e989349ec895405b89821b7c02d804b0d5e315c3608703188e316c69780551892104c2068c55062649dc6824c55809631546534c5d8d7e3fa2628cd1f00aa145c28c8d27192a1b7c3608703062249dc6804c498442088c6988fab1109311e0258607044217ec1118c5d188e31246284c4798ba311c203841304ca0bc4260805b00961abc62b8c5f8d363d5a62ec04b189a1abc62e8c7900aa08841118c5f18e23eac4428c7700fe1ee47b68ff70e1a199c6408fe90a3249e46344c5f80aa00a403f87b90f6e3db47fa911518ee315463990bb0d7e499c6344c5d8096181c2fd850b18ba317c23c840708260994178804b189a0884111848d0042050c45b4c5f80961abc30386010bf618146308f9500aa0094626807f0f6e3fd46538c5518bd31860258c6298bf01546554c5d98ba1edc7fa82df004a012c3578c5f18c2318c6538c55195733bc85d86bf24ce323a62ac4790442088c62a4c638c0e08842fd82231891318616f8607044217ec1118c4919e9317e025805b0d5e317c62b4c5d85be012c02d86af18ae317462fc05500a6340c1508cf498bb00940258c4d00fd315e30382210bf6088c63f8c5705be317262bcc7f18be34f46998c4d0c0e08842fd822318ae31766248cf898b33ff42414c5780aa0094111821f222601fc8a18d490f72199c3e29269193a499c08e83111a111abe02586070bf6142c111822108f61abc62ac25f091a0082624cfab0a15311e3868c60906701fc80385fc8f9b014c84a85fc8d5f012c30385fb0d5e142a1c9c3931ec24452357c4ad00b608841118c7f18be342435780530256009403f87b90f6e3db408d8ff70cce21a41458cab1939012e02d804b19c11abe6928fab0569012e3578413080e103402582f10f9a311c630883318b20a8418a86a324d63122361c6c30f2d314e6398d0b1a061a8c648483384ba08841118cfe8f9b101c209804b05e21abc41982a1060a)))) (q (q (ReplayFast.packedGroup 6 0x48603e805b044208740908025004e0b744428d3118d6130c1558c7d18ea145c0cd83790729145e02d82dd024200940138c6b110a130c63e8d31055631d42bc83958ed6320a16ecce30d46048667182dd09fe0e5416e8055092e01f402d81210542145c3dd807f0f6e3fd482f85fb189a146c8448d3e8bf7015403f87b91eda338c7f486b70a0a445469345178542097c02a82210446087c036902b203a008408e811f08f201fc3db8ff50d5e145c7f4849d0d6e161c2fd46af80aa01fc3dc8f6d1a42445470645178a2e33922fdc221043e17ec6a88867198a0a440ee45fb8d8e0a443ad412180aa104c206821f062a17ec08c811f00fe1edc08d81208bf71abc24b87bb1fd2313428d86bd1a090e5616e8ce300b61a6c36f86c10dee13fc28282d105da1ea4671850509fe1b0436f870305fa0e5418887bb052617ea3ddc13110c50e56671850509fe01543dd81311a0a0e548a287f722291eee02a807f19a21edc680811b22891ea602a8e0d19e604c403f87b90f6e3db408d8ff70cce3fa428c8703191e0bf4188914519dd17ee02a807f0f723e9424b8ce31fd633443338d2118a23fa228ec01520290b7601e8ce300b60b741a9806b00da1b0436f8055009601fc3db8ff502361c0c17e91451976219c41f43538d821b7c209840d1fde1b0436f8ff100790b7602a804b00fe1edc7fa811b007a016c16e835300e2147433386b71902450c150905e8a3b015403f87b71fea181c30085fb0c0a3fa4250851d1f4e331428c858f1a7e13246a2451d8a2e147464c8c8b0992163c64d42dd80aa012c03f87b71fea046c01e806d00d60b7435784a10f52145c2fe8d05197613242c78d068f5300f4036821f0826103418a811900d6125c03c8c610992050a357c6b70d7e342a1a9c49718a60c148a242dd98ba3fa435b8d0a824333942fe8ccc810b3fdc7b08fea80fb001401e8041007e010c011805b010a04841a986af054a0b7402a87bb0f5207b403e80810dba1edc7fa905e80fb349c64a812500f91ea6002803d007e008c65b87a919121adc82d47bb9a36324c35b87cc8dbb00d40f687bb0fe50b7668f8cb119ea325c68a8699024a0b72357c005007a036c7ad45558a2e1b721a9c05b000a00f42aa8ce2824304840428005007a338c02d869b06a6001468180231a161abc35b8c910f9b049482d4121810a001401e8ce300b61a6c09083530502008c00286af0d7a325c64c88a3193d1af60298281024a01fc3db811b1fea17f463190bb1a69048600284ff00790216002803d00b6048425984b700a61b14020803f0086008c0058005001a338c34d80850d7a32a465981310ecb1d9403f46bd80a6008c35e87b90f6e3db408d85fd1fee010467186990aaa33ea35ec07f214204c469d45558d360d4e36f80e70ded02160298ce3195e33cc6908d23010a04c485087cd06a61edc6938d2902361b7c34587191a561af443492671929048602d84b3199a016c002803d008200fc02184b70aaa04c415281208aab016c002803d0082333425b8043004620cc1528c6703de00043dc8f6d1f4a31b4689855519e131b6002803d008600fc02086050bf615f40118c6d21be33ca636cce3006a44ac88b82d10b6a34a2633cd2319ee3464623c69905b900d634c803490d721ac5128163147121ae0b58165143920ce02d8005007a333401f84b7196a20cc1528cac9067001401e8041007e32a40218caf004607cc00087658f723db488a41219a4232cc7068d1721f634ea042c1ef1a46077c0f08c6680bb0974020802080b7338402d8ce30e2a0174015839480bb1c54042805b19c61d9402e804d00de13fc4358d0480bb1d9438a808500b6338c090805d1a0a014c419405d88261034260805d062520ce35a883290d73264092912910d520ce6718413081a1304933831282431d9438a805b10660c14090804f188e31a6092807e988f1edc08d8f051fc520ce07681208ecb1c54042805b0eca20cc03a8125024120ce03a92731066218e0928c98906713fc67147a9824a32223b2c05b010a11ec67f803f0e2a338c3b284ff19651d96042805b0e2a338c419807500fe000402781ef0eca49cc090c70b02411d960278ca31931048630386010bf618147d3805d1a7d021602d8ce3010a0484351c02b0a0a3352090cce3043a088c35187150eca047c27f80eb0f520b441768837024238323b2c71519c61d9402a807f10671ee47b687a99fca0e523b2cce309fe34ba351cce3000a00fc06d86a31eda3f9438a83948d471a8c110821f0f7220ec03f8081024a077c66c86b30942161c7ad81d51912078464546a38446087c02a8053009e340c64b8311022504863d48862810b016c0428ce302621c2c27f8d3e810b016c090876519c6015403f87b91eda1c2c7f28084872b13fc2828d208243338c015870b010b1414693405d826a3d6a02dc03d010a01b402e8fe3007a0214036805d02420e54012805a872b00f4026804b00fe1edc08d8f05060600f4026804b00fe1ee4209840d00da0c5403c8ce3043e04640a184f72262349a090c03d009a012c63f8d091a920094419405d810a338c36f803d00d601b47ff804d00960e540908c791a0632fc012807f0f6e046c782805d05fa353c69b4121809600f40268fff010a01b40358ce30dbe1a8c1ca8c4702421e0c6434c47804a) (ReplayFast.packedGroup 6 0xb2420a50b1837242c2895c0e9045d44960d991a0a08b174c2a19044a23302ec7d95115888e0902889c221067a3c32882c6170856428c11450fb8bb2084287bc27b08660b14872c6f505e5387e0888e1ea1bf1e6c83450bb8e62172c8d750af831648c2856c0f5186d33360798447199942ae40a88a0a1473d3477f50a1a10247da84fc0e300414256393877ca107122492550819dea02c4688506d830246f2833c63d1df9417e77a80b51a21416e39e837ea07305e40c58020a06b33fc5af502b8e7a0e0280ac6311f8d40261ed83d115ed3ffe20783149fe711041ed8c5710c53fc677682409fdf10fc2208b829fd349341264fe38dbe0bca7efc4e51a213ef643a806d219d3e9e0d281f69f0302ec3d44f618dea1ab2795c26f07013c7e2078405082634c278ccb0b03622b12782c40f080a0df270fc10f004135461268f2b03b1352e57b8c3103462e5a6a4cbd701ea2dd26a2c99d13421a2a6a0ce871d1a1c1473f4d3f867a008269ec4331e1a3cf419f868a99b3341466c4cb38c3e1224659857a9a7710a430b8cad1a733d343bf4d378e4e0e0a69ac18919ed33963ab8ce498f7188c21a8c7b10be3b541278c931a6705e40104d319e7a439420a4d2f888210f45cb4d2d808240ca692c43f1a4934ae77787ba9a5303d46cd4d279c3e389c3ae8e249a4b10f45f94d238a3a1a2c690c01b022d347e19f84149a3719c4336875a994f329c1c14d19882a3cf4164868a99eb10cc67a4d1780e221d268ac6311a27315c7e34d11849a3bd403581169a1f005c0ec4d0586623414684c32f17a134161988d050f363424685c32917f5342667689fd14020f1c22c8f151e1a30ac61b8335067e1bcc37a868b0e0248447e68639173e482461e4d0780c64132682c3310f3633b41948bfb08b21f347864d0389b642bc2684d01816a0b3a67fc0f519f718c41204cf9a0d2353c7e64cf78912177c2c04cf585e60d761ae841499e718f422d879699e3063c11b4cef8e021a2a672c7530d1531ae3108c6a8dcf0b243734ce19056117a66cc331183133461d7824c999b18bc1204cc588820902661c43701d20bda660c1a1047532fe37f86e6997b114c20a4cbb886a31ea65bc1b1196b18bc11f4cb38c061422658c433031e03a411b4caf84ee0aea656c61724511ab624586ac99533c5c30b8f4d2451329e20782f8994b10d476a4ca384de0aea64fc03f2279327610e92509937107c78c4c998c5248d264bc05324fd0ff621083fc992b014c8044c93800e40e241fc627107d324622a91fa991f023490e4c8b8a86484a644c62f24b5321e21a918c990b108c8ba4c838866462a640c03322550e8e0179114843700dc87b421982a20e8a02cc05920cd052610c8148815f086c05747a584361e92161c25905851e7e12c879e8f5310ac3d44c7f80c2451263ec437229d31ee310916898f31134443485f843a217a127c21f049d1abe218823286cf1a94357414d86ce053263bc47b19fd0126024903498eb113491f4c7388b21c0414a8f5298db177432f4c6b9daa08d40588f8498cf10ac30b87db1dde08a48c38efe98c7184c0b1842b04513186148902c83b718d40ed4c5381ba47da628c0df2435313610e8f14935b1e6c7e648858c4e184432348699f7a08fa433c4350465000e054802d0005218e31781a3047d20fe2dd8f22906711448a647f78376114c1dd47cd881e100c13782f28f77107c8b647a98c2e08aa3b2c62304691abe02082ed04fd1a8e27785010c110e7e350900a873b0e7c1fc839c8bf718c47cc823c829b0534892451b80a63c1228bcf6d1f4a42aa206c0370d32121a02ec22104460172042c06b0239016e02d8085189d0c161f782b08243018c7c0408581461abc6718091007a13fc2828085054e146a042c091007a087c80e8091007a1abc67186a30a0a088c10e80eb05a213fc2098221081a0c4c0908085135a22ec45e8020810b338c3578091007a13fc2828223043a03ac16885fb010a12ec28b8d2482430c1404281208bf7088c10e80eb05a202142fd451b99c6088c10e80eb05a21a8c28d8cf91a4a021634c80848d7b068465c46b981462332357c005007200f2351c21d04460bb407545fb9a3e348468088931929146e10e822301d60b4428b868d010a3fca28bc7151a41021601b8084872b1afc030811b225d0d4e01b9114860b34840948c94824338340948c8e820300dc34c8fea80fb01bc7ad405b80b601f4259810080fb01f4080c12119b101f6080807d19c611ec67f8505060a0e547ad811f0a2e335423d8cff04460884010825d06a600ac03f87b91eda499c3338ff68a2f014c666439588f601f467f839500a6013c6484395881a11ec03e8cff08260c4c1118221060a008412e8f1f0202016c67185050d8a1c0c1ca43058202016c671850508f601f467f8413081a0134039806f0f760c4c28b8305072a0bb415585fb005601fc3dc87b71eda046c241851b0aa216d22fdccbd1a02349c68986b92011146e0158ff70cce1a541458d0c8a2f1b1483a43958f760e543868d2118c600ac894439599f60b74693435399de340416ec0290ec90406090807d007a012c16e804d002a34bc67f807300de040216ecca7007a0134025812100b6338c2568c79004a01fc3db811b05ba0d4c036806b1a0632fc69c878320da34da16ec70d1a69)) (q (ReplayFast.packedGroup 6 0xf8c8a791e708c94b161488833062e103c962514f87c611b26a4cd49229d4b6698b8832a29f0cbc5964d49a60a4b9c5ba8d49179209ec5e084451e8e1f948a74d49a5ce4c145ba827b178210ac6a4844126293526973930526362f4414883e308922dd413d8bc11e8e1f9496c8f9b1a923ffe11e819f242e31843c18ffea5b30f8c2248b7508ce100c7cd8d4925b2318298dd305176a4b9c5ba827b17823d1c3f28fc517ad4c66222880f1dd60e5c11d828101da0c4a98bc40f18c107de0fb87dca62b3d1c412931387ae117a97dc42b25f54c261a08c60a5cf4b9c68452f38a8e15141a3511f861a447a973d30925ce4bcc989827b168e1ccc31e86f11dfa2acc1ec8e39111e38d2989d2f3260b32b43f088a11e6e4c12773c291089a3b9a979c27b165a2f0430b8f59113e1ec483392f2a6233f348348ed71a9d4b9e984832f04f62f045e48337165a185c39983cd25ce31d45ee874f23da4654987c5b9261b0564326530b87b20f3457b5309878e0fbc1f1832f25cd223e350888ea5cf09ec5968bc917822b5421192f302c20cdc39992e6a60f0cdc399816106b10a6614c831287630ec4189530584f62d1c6548bc0a6071ba42865301a592180c7e552ff8fc2228479b52fd9e8e1f92972d2e51e6d4bee3ed8eef1e160d4477f52f38c2e4bca97cc4230c2a05ac11451b18c2e05ac8d852f7904a4bd621e845e9e9710ac30b87db1dde3d2a979cc85195a2b521aac7dd0fc2202c45083550efe099437482f2996f111465b52f18cda1cfa977c42b0c2e1f6444b8f4b8f523d2c3bf52ed8fb608a28d3c1b10c5e0e6c8d3823ea5d71a7439f52e98896119a973cf5d06b14b9644f87b119094b8e30b9194a51b185c215928d0f514b862ff850aa5bf11fc23c857a99df1bfc677517587da45d296ec319062a01b480e52db8036003407552b3892a06447be52678c3e14443018582a013402496d427b84f634241f4827b25663422804d00924cd4ace9598ee188b23b8296dd00918554b660cf823ca5af179c2cc52d58946136216dc2db0ef54b4e34f869d070134261988d08a5a306940d08baaa59f19fc33b875aa59b1744965c543259312247be48918d421bda40ac815112109f613e83808da348443c886390da21d6a962c78325894b1e31c8796a4a7045492952c586160ef2961c5430ba2187c244857aa58319dc37b41cb839607140105175867645d295fc44519fd4a8e9518ab2a35f00fc8d74fa98c3e3ea295ec005022d447e05a911ea577172c62250af8c4610d4857515f8e9e457a95cc54b0c114ade21a818b235d4ad63f381f78fae07da699ccbb086a087431190f110be324c69952b3865209ec1978bb49a6734cc65252b1843a188c79452af912e45b2956c37b0d520dfa955c4530779010621a818b070201041174cbd867632f2682c62f0b7e34128e9c42922d907d63f387d703e946363528f56850b06148c64283850a0a0c8e952a98c5a21fc42a85250be21662953cf091dfd4a961988bfb06422f421dfc33b077d4a8e1e98b50a54318540b185cb0ac54a7e2268ef4a53b187c284529b82c6474294cc63b039e094294bc33b19211e8e3d18080a52b428c6565293889a3d02946c7e125194a460cf81f6a51f0f6c48552898c7a3ca2361c6c10d853cc6798845ea4ff1d3c92dc54110d318bc4345213858a0bca872c61521c9475630a841d21cb058c114406780c6019c189509f837e4752683c163244d09ee13d8459066209ec2278d0a99b310ac785427b86924a2466c827b06624a244fe8a011a0e427c14c925aa13f4a241988d0704f6427c5cf8c2b088a30dc67f87e51dba44c45ac509f93fa280410f8f0d0526427c9098b589a0b1504434427ba512341419892891402341c162811f1ea60c4c13d8b9f251e01ac93e8c2b088a4a443f287db1dba2d6487287a91a7a02ec025427b9a0e0b141898f5306624a244fe8a010866087c088810f1a7a444c13d8e1f05e60bc401f86a124fd4a4667f8c36a5130fa494450e5886609ec872528f858a10cc08a8f5b203a006c178827b1a7944c62159130a51342dc683527d86760eea683d2891a0a49f2032c0651a0d427e207833d213d34de2158d36a27310ac30b9138a4e702ec939528d91421e02945c24d00d63bd2944c3e924f94a161818e8aa4631cf41be521384de10cc21592132462320a909c6170856103c3e692131e5d4a0e03281d2a4ff10cc1c0837f04f234fa93ec331086611946854cb18c4232c28e8c42b1e161f848e852798a9e182293bc159041d49ce3d887a8a4d701940ec4f2b88563caa933c3d315fd496e78a91130446012c0738020a13f3cbc068909ea4a311347714d3d88b234f2791c5bf1e450efe0e783bea49306841cd5235833e0932678c62119e148c61bd872702b2428c785521d887a0f3c22f521381761ba489c4d379e163bfc0ac8d36a4131e6c71e4fbd8c7a116c7de51fb883e1df28f9c7590f2d47c620a863d20bd46f60c483809a7b1c0437f8d3ca35f09d41bd518d84ea0e028c5c4590e020c543688cf2a30f116431e8f290d16387c380831ca2eb0a443fb5169808615f2102c2050499453e67f8bd6a29b17dc3018510a28b062419e9124a27b098c69f51398efe3d343d451319dde1f6c30b87a90efe02ec3748f3a9e573bbc3ed8f0b1dfe05643938f2aa25f) (q (ReplayFast.packedGroup 6 0x624685539f84ba4e7a9d7c62b0f6608f29d6d3ad11760c7c45b53ad86560c944bb53ab81b600829d4c33b274f11541dd50c9867a432287ec33d21f948ae315922b04794e965358cb714e515b609281291ac9159e2b68566a7473ff464b4d19886634627f0cfe11cb94e860518140a73f097c158539d878e117a99cc4550ea64ce27bbc62b1eed4e6e09281231aa50da62e68368a7333e1c11f53978c5648ac11f43698b82171c583435d86d20d7286ec33b21b94e562d3824c9b1b4e546c6812b1ac94e5609781311aa54e4e2e085c718714e460de85d90b5d4e3e035806d24f94e3621a821d1a7f3cf469f8414a71718ac40c523184ba098c91853898b9a171c560476581be1d92918c6870cea48c29c3c7bb083e3cca9c2c62b04814e0e3158441270319247c38240a6ff10d410e867f1a02347a9bdc5cd26f54df6223926ea6f7171c57d53798b822b4a916c62b088248b29bbc37f0e32416e956905aa6eb211c32553738b9a1dd29b8c3d1144d16563138594a6df0f4c541536d88522eba687c00f1a1d4dae342867b0eb54da63108c7ca6cf0044002819a860f111c10b83068e871a143398742a6cb027c0a05205a40a0d6296bd2d71eb14d2603885aea5c70f942364c5588561f6c77787a918aa02ec9a447e38fc6218a78cc73325c50c1e775880f102e08ec18383969e171c9c78543a1882a0e841894d09a6ca0d566848edd06a9352e78c8d4aa6cb0d54332c4310cc9204e2228812a6c7113c8f753618e021d6a9afc6a90e7d4c6e399931a9917188464546dd80561b729aec62104694d6e1f183e9068d044e7aa81130d154d6603581d4a5a30ed420a4f19a5a23c629abc6210af94d56071935382fe08ba9a3c3af07e10ed61da9346a57b001c95e53518402093228ec73323d9044e28e801b02254d3e05282b0a42318e4908534782a24d1a9a6c3ed04ea026415853478e420d1a99ecf470fca4afa8d3c445234d4cb610a8217163908c6311817f04614c260da9308a3df0fa48f7532b912e3c5a7f4c63b1fd144ae21b912aa633068498c5323a5e64b22990c16126554c7e31d9056a6371cc461141f583ea08fa856c6f121594c5620c8358905b067c416423181ca08c2985c41f0efd4bfe0b28358a5471d047484fdf8bfe3f7a409c7e710264012924c2bf08421efa856c7330ef5401619b83cb24911e0621287809e1705641ac4d49811a0ada413c7e510120d621aad00506a90e6619b843d25ea209c1cc446784e24cf21aac35508ce35226bac0190026494a6a4c33104f630645ac8b9f186e42b421186311e6e4ca49518897113e30ec77587b1257e08f47858c2b033e05641f385df0419342e2ef864c88cf0cc468590690c7a11641aa827b1832119c6a48d0b043e3f348348355140227f45ac827b18324bfc20193291876108c1688f370e66227444f880b0f621ea4095930718564b9c19b8357043612240528d74a60f0a441f387f6a5ff116416284151ea21c8467752ef88464c52951d2e515fd342e1aa83311a1545de0b58dbea06b187c2448510a00b0d543cd4f558032004c0894f4f8e9e16f43b94cd1802e004408b4467a636334471e43559a9245dc233842f04f63b9c1aa8b4716a22c743998337079a111481a8425100e225c1ab932d1fd90d56773842f04f60d545c68c11260e4bba1aacee7089e10bc1aa8f4f1ea2108c162827b26523cdc44f87b10f523c2c05d8159009610549a283cd19ee30ba7a7c2c50e663cdc44f87b10f5202ec0258f4e86ab4c8419b930b058a4bbc1aa8eeb02c24c7a773c44f2645119e6a49177089e10bc162821f082a0cd431e827b1e86119c7738b4715664a8c399932f1e9e2d8c9798f511ea93b9e162841504f63b9c577929b18464bcc7a893471eab4d14073900526953b9e162930b25fe1ea405d8f5488cf10bc1f1933508ce1e0c773534187960e6a8bbcd49268245dc1948b3a9e9f10947a782f710161ba444e8feca697187c30484f10b0545de8bb827b26954c1e77592bf183d45de2159307042a10bc9a68b8317e61ccc79b8337088a0f3444b889d113e205c40587b1057a45da9a6c42b042a113c21792ff0f5202ec02587331e6e225c44e8eeb10164d342218337079a205c15e8f4ea69b2e5c2238cff18594c1e13d930726970ca45f453078c2e10bc7a18329260d4d2637482f4a2bb110c8ae534788560bdc20a86e90dea4d1462a929b113e308c3d8861f25e63c2c35181590b053e9e2e28fa6a68b1c7439f530795c64c1c7aecf5d19093d5621187331e6e3d547a75343a5fe1ea2983d30b08462b8c9838bf2a683113c9918d48a67f09cc37a82f4a0b31d6482c533d81ce0bc299dc7230a960d1a8bbc7a922ee0d5a973d33b25ce306299dc3d7079a30aa99cc34307794cde19b8356a66b0a442288f528a9b15343925333868a1052998c4dd0c114cbe39b861302ca4652996c6e904ca484a8e6c44923994cae0b28b62a6534be47a6917ea64f0f547988c84a5f74bec67042b384ba097c159532584e2039c17a4f43889a3d0a991c42f23990d56211861706aa3c2a990caf725cb185c97250359dd640d298fcac5257e2c1298ec6bf10f94c6e1eb83d915fd42b68568b9ea62f03d464451f388aa47ca233c44907c6119a982c16b0e6a0d62668ccd107e14b9e1e88c10a533114c94c514f8896) (ReplayFast.packedGroup 6 0x24c41578f4499ab14b449b46018c36194c30094188e97186c3a54a1b8c3a5062300c537043a180433986850e8e4f2439e8ce6940b058c6dc490ba83e336247ec3e127711efe12c825b0f7d1ae622393fa8ca7242c47e8a1b142e194c35c8a0523a2285c33986850ab21cf47324a0591fa286c4858a17265214e494646558caa336c7248e689217242c2ed93f0921723f450285df12164b949468cd5113e1ec43d480bb08fa11e430f85390a15335647e8a050bbe242c972928d08fa11e462d86e90a724a72504c26f05e9281623c847f1efa506c66a48fd8d72185c47e86530d7211e443787db1dde507466c87a91dfe316c0ac80bb0e4e1ba4933850d0a7223446548727140923f632586490c4a18ac313862908f611fc4b18a090b9a23f266ac61f25bd194e35c84791c82194c29c8cd48ca71ae432993030c2e11ec23f87a90fb621bc32486250c56189c314896314124fa447ed39111f9335635c865326064f8c05d926108fa40d44668cd511a1502639893e4a4c302ec35c865326064f8c0609260a7c71ae430b86e918b6227c27d88470c92189431586291e52087c4b152618d72194c98186730d0a196430f873d140b185c930864b0c92171c3148a04a4c310ac30b886f0fb63bbc66c916d1eb205644cb8ca7139d33562e387310c524f9232cc47d24c1194e9f1940908f2194c32c8cd51e514c0e981847b08f2505c29c80a309a5505e30b86730d0a11e446d928d04f64ca47ac873f142e227c2c087b1282b056466c53038d7219cc3429303282a14e446d928d04f61ccc39f94172652177c50b5417844a007c0068479121605840c98dcaa82b1ae49f1c4791c814c0e23c94171c81286e29b94228d734f8ca1286b90a56286ca0a4e498cae19447944a1b8ce61a142a8873d08f21cc472446b98d72185c981886f1116286ca1053038fb63bbc295847926054f8e35c852b0c2e11e4a139425282a4f8ca10c5b90c8e508431485d11409505650b861f2829509ea0e886f1116286e2a886730d0a1cf4a1286b90b72185c94d8a1b0bb2242c323862911f9286e8e881590e624ca435c85b90a56185c23d84792842509c4ec8a1b09aa1b543bb876f078e1d243a7838113d20a8422a8fb0a84350843235427a6524a6c94680a112151ae635c852b08f211ec26982250ce6007c0068685014a028ca1288db04f64a3439f81932652160450b54258a56508e30d9414a51b236c13d89d88d7314ac23c86b927c64a3235cc47b0c5214ac23c84d30a661ae2a10c6290c4e2822508c5c114214a3630b86470a5611e423d84d3251a171c2e68903014223442978a04a51b14ac946541f9e9a316aa0ec7db1dde33642ac8efea7e311e423f861927e215f4a0dc72702b244129f8c47908fe4fc2a0cc6351e51195632d8ced0c9e195479454178cb65022a0ac47d08f21d2c28594138dd2504605d9138a81311e4726528d88fa11e423f861f0af64a7428587270dd202ec946468d8d1a502483b4d6780a2359a863c11b1fea0a36863828c8cd3015401486689acf00a40f380808b23359c0928d9c8b1f10a4378860f0efd121634884848b1b16346f085911cb116362c7858d1bd950063499400a81f186432e4c958d7e04c464a540d90de3b6aa05c0e1027d3cce2158f3318b550267fe8286a21f04ac029910ea20315048809226a80f015401381ed01014476022911ca80b42046c641ff829607fc0ec5403804a04b403f4efb8d7e016477d8100a8030b847f5513f886208ba1b1c363227d4ffe35282eb1ead0ec620783b0a7fb058c0fb90e4a7f714cc07993f6a7f310a43788faaa7ef18ac3079380a7e718ac7d55269885e3d2a6eac3d125e935e60b18cd9108a4fca3fdc637089a0932136c69904d91f1e02c92690f8e1fea6adcdd51af207c46ad4dd583e607b46ea5097804a425a42cc02900fd166e42c859aa0231afc80853f5a2b61c0a9f9c5bb11094fc630c857aa7df10c49ae53ed8c0617e42bd44878c3e15ea136c26d090d4fae07082f4a7d317343254fe9889a3fa29f3c1a1088a4e5a779c6190b9e3bca653c43304de329a9f2c6170c863dac77f53e390de1f6c77793038f52316c05d9302a7c33364837823ea7bf32148378862a30b0cec1f09184a7bb22348fd53db885e43b29ecc4570c7a434412681b31c3d4f5e22f8fc30c954f562968a3ea627106498953d38c4e170432351fda2fe1cdc8fe5309884608a2940c0292501324e10e8c92a24b0f9c984428587da0a1265fc17722490b361668cbea49f108c927454d868a1532203c41300b61ba420382f6a7a300a470641ab80c206aa865c06b21950bee03582fa9f57183c7d54f31883a3cc2999c22126654f3e4378884a6f317349bc53cd88521df29e5c5c716313cc6798822aa1fb05d487e53c98e6224ea9bec0f326f94e962208862a7374e94524511581e644529ccd3990c9135f631587d90fb63bac4378241025219226abd39b1aae04ac6be456d8ada355c0988d9aa78f180c2fc857ea78b109c11453c38302084a9dec25d277933c621a8cf0a193151c8644cbd843e32f29e0d0391da94efe20e822aa77b098417953bb8dd2016a87ec54b21f94ee60e1927ca76f4edc57d85c318714ede2e485bb15f94ed62e085c7174d49e619e833f24f14ece21a913d06fe0df412e9038a763067c9cb4d0b87da))))) (q (q (q (ReplayFast.packedGroup 6 0x194c66a400d88fa4ac40068e6a88fb1a04339847d08f217d4284400da19a0324339847b002a003423c801b1c82393c73190891c1a09fc05183e91dc63b8450d8140a113047c1a98037105e20dc7fa87bd2112366c099925f1ac9142637b8508a19b11e4439850c9a4710c48764a1b889a04724a6c0c91f812516070850a91cf239c45e80f51299239e07f80f71165220e309854102ca47f23c5c44d043e007c34282c5250d1e1e21690ea8e9711e423f8183286d1996a12924e8cab043493040c98ca6195446d80c92882195446d80c90a56335432cc47d08f2251232ac0c90a561d2c374861b00b65062064c8830caa003423e84790036032450d865901d614ec86640c98caa03242dc88db1a46236c06485b90cca192c4378eef24e21e1c44186550ce611f434284790c46142495886250c721e2c26488e70bbe1cf47498e7f0eba3a42473c8db0b1e239a938c655019216e431e927111b64ac4691c64b10de3bbc3298d22a4e3186c94447879106199432a80c90f0e49c432b879aa4e33ca410e927091071954439c6810ce61bda332c66510e614e47344665a88a199432a80c925b616e432c88db12765084325886f1dde194c39893cd122d196630d86810ce61bdc32c48738caa1994a2287990ce61a1439e86810dee236c3c180c90b721be443986f126b521ce742864b10e6220c38b875d1d05511633286550d0219cc37b861f24e14d6e3298916a4e3003423e847900361424288853901d5248e1f783b68ccb4ac43c386648cab3b74491865524e21e6c7345271a4e21164491842f058a007c34290b719b64a1e9ad8414a4e31a0433d8702924714e44915017a4e2016a32ac6550191248e32988af126e1a0433d87030192405c22c80c90b72183c314864310de3bbc7ac892306623b8c49850178caa236a7adc5c70c95121623d8479090939ae340867308f24b6c37b850c928b188c4a24cdf8c424b7a1dbc43108c9032666f90170a720edc95880c90ca622ba064c539002a39ac7ad80c89cd703246468125189d0ede66f90170a7211ec00a801b0c7a1e1c3c581151cea396c6b883b7024a36a266fccdf202d032629c92b101923ca266fc4cd014a337c30088db08f611fc48386390b5a4a1c4814cdf99be39ac3888e6d1cea13ec3c38f28a50f511c30f9288a02f154c340867b202e51122a9c52b0c02236c23d847909a6028ca204485814a134a1dbc60111b611fc23d928728921e1c2d6890703be11e424280010aa61edc1db8e4a890b313c2428f288aa7180446d847f08f61e1c2d689070cf619cc340868500aa00ac03f8cfd0f721edc6758f6d072a3ca42a98e271d1e0a942bb8212a89311ec23c8e931ae2393472d802b19f9511e30088db08f6007c00a847f120e16bc3ac81d2a88b397423d8e4f0c02236c23c84d309a2029448382a70b0e386c3eac6bf00c21f527ecc10d21a13bb69d28eed24c5266e32988de91cf262c473894b1336183c7ec54438346378aa20c52d0a66233292dc95d13f627dc22281b124b550fe3448fc5287b194c48e493b8c22183449d4fd98b863f649d2543387ae1ccc3a493dc9f873f0c22f500d8c7211ec23f81c320194f7e77e9432a513087c94449038b9a171c481528f8ca62442946c6f90a4946568b9886e9fb33e1c3224f25888e4f7a50bcf8727d128062278414920f17342e08906935f090467f80f3135d27a630a87351e49276697c919f0abd25ce1eb8733083e3d648ca88a107f233824a2c0df0a15236e329894511b6107c2128a0123c24a3246dc653128a25cc8f088da93431a04339847d08f2188c06f851118fa1bda46dca0112e6194c4a286851342276421a8a17114220ac6ea88db13d20f1c947833b0302219c82d4a17a2da285c6a2c0df19e1268650089730ca62514340867b0ce61a141eb88db104a3bbc4d08d4501ba11f423c87331eb21dec30589b98dd214424d0ca0107ae236c4128eef215925ce946897313420d2434086730d0a1cfc37b86f10e663a0a4b9c6531dba251246dc6810cf619cc3428ff91baa117c93189b913d210ec4b98331065a236c6a2810d05223f62a1dc3730af950e631180df046d4d5e23c847f26ad43ae1ee90eaa86f18842c15429885a50a2a1ac70319e541e600f8015075e41e2a19c67b0d0a1d6ca18c45b247d482e311920aa85f0cdc1e6874f234d50b60ac90e0a8571f3464149cf8e62273aa14c33b07ba0dfaa13c41f24395096422864aa847237c49f81a312215086329893a939f1ccc4e7541f8a661922a0ec8b3119a3f1445e54179dde45fa9fdc65312614fc608a90269437087450d43b79fea0eda9f1cedd0ded4f6e3cc91f8a7930cdc8d853b98c7216ba893c44d224d4e662258fd8a7234f6c7c953038c3a197a962c5f51da94a7622a92c49c9318e4304426d806e09b2721c62b088a4e62691c58f122d1a263298936890b188c72485390193194c300894519aa182c34486810cf619cc34289370192348c30f86291db624ec9fc886f122e3bbc8bf8801124503263298601128a335423c893709fa187c27d862912764fe42e38e431cda363c6ce8031015203242424e498ca618044a28cd50bea11ec23c84d309a224dc31493f9122e028c4578e491b3603d407b8911123a498622b8ef49c931a24340867b0ce60054342801b022a348c45784570662) (ReplayFast.packedGroup 6 0x8600680208f9b049c896478f8a821e2e30991fc8f0b225c7f6474383e64c72339c69b0ded0e8e1d18ffd2805194e02988588c0314bc76c4553888210743088d7d045512161ea8eec88ff150c2e7857a80bb0b144198451082a318402d806b0dd201741794299801a1144162833b1e2a444c1118407235e00849c7829888f7113c963439b881e10141bd4115801a033c9d54113801a035c44a405d801a017401e40c98056316403f401b8012413a00ac00d267233ba006c01b002a003494740158ca6180446d801b002a0324220862b02265104325886d1dd60904076811511720e6c8e0941c87370054220860111b618ac32981132882192c4368eeb048203b408a88b9019247044d74115865a0052089c60111b600542208653022a044c308841d245a1e146ea845f01da067c1e3839b08f611fc19692d9130911fe00a832d12f111ee00680c9238250f21cdc3270029044e00686530c02236c00a832d122e044c307922c8227003400d80c901da4704488891c801b044c339839b0bea3c1c3008743001a1e6c4e78e9087370e6c300800d01921e6c3c541158c02236c3158653022620a4423864b0c8e184408a8c5119a911e6220841f08bd0e6e08985d90c72044c80686530c02236c00d801508f611fc2d685af0e92067c23c85530f0a2564242843d07a214ac325886d10f2203c415839b07ea117a3c2c6530c02236c3a580148aa7180446d92b1127511e623f847b0c7216bc0cf86530c02236c089801b002a11e464585530afa182c947874b88824e5a2a9c47f08f618e42d786530226006c00a818903fa154c71883d712a5194e30088db0226006c23c86530b82171c4b6896919164a3a329c5b90c02236c089874b1422194c3c2818326ad1e1630088db0b8224fa3a5c60111b618ac2dc8113002a11ec23f86390b5e067c7688eeb10da1214295860f0c91154e30088db002a11fc23d86390b5e067c7688eeb10da18ac30785530c911a160ac8ed2822b180446d89a11275007e20e8dd4803739ac08940158226003400f80150c02236c00d86850c7218f44fd895d0b8204544ee936b03ba06c470085df24b50456300800d019204543cd8fb6822b003434286390c02236c08a878513f617042fa89f10a5a03243c78c7d1cd221cc73a84c91a811a160068684803700344f881150226028423d8479003614e426a401b8f9a003430088db022614b43a4874b13f61d3c4ee8455019233cc4ae8015003613241f390b51356047407f8aae8f9b003430088db02261d243a589fb0e9e277422a85c1019233cc4ae801500360f9c85a89ab023a03fc37e8dae8e97044c23d847f0c7217642d64685a5624fea08ac78f001a232c0898015003619cc4fb8e6b12ba4ac42fa8f0713e204544e1874301ea1cd46d246739976044c33986850e7e1d2a089c1130f991e3e00693fa8227194c089878f0b9a237a3c7c1130b721e3c66f89028f1f044c2dc878f1206063c9ab478f8ce61a1439f4113801a1e3c08988cb0a66192c329893110de3bbc2c78edd13151e3e1988653022622ac457821d0f1e4a2479488b3288218e432588cd11ad1e3e1ed863f001a03242fa862111a2107c85d87490f361e3a41fc749107d241e299864a91cf436c43748cd9f0e4e9245ec41907aa117a3e6c60111b5141e3838e608227028c30088db023e044c3e685870a0e241c73a47cd819211ec23c8e8d1c9a396c6b886b700563c723c5c7950f1e11549b5468988aa1e52283c11f019211ec23c8e8d1c9a396c6b8802b0aaa39a4264870b1cfd11f631c9188871f18e42d641138f3600361c7800d02250e3e4a6860f11b500362278f750019044e4a688db0a0e044c315838f251d044e283838f251e044c4a688db0c9221b4775844f0a0e03244cd85cd27ce1a24076847d0c721e5c3ac865312511a2600680c9204e50fa23ed3af0ca6508a089c113129a236c8f0847c8a0f11340068113085e11944a688db01923f64679863d1cd6093483c838f01921a24a1e899b0dfa173473741138a0e044c006894d11b6032400a801b116651044668115204e22f4473844727ed141e006842f002a006c86881170f1642da089c113071f3b740064113822643440648113089e087c6799289071e0054690438f801a10bc064801f0d0a0b144cb8415071e0d1c79785070f99044e00680c9002a006c9f8894d0226236ca1e899b251e1a242e684471931252e224894a8d030f747d8467b8b9a1992089c113001a10bc8ff800d0cf600549c841139cd603240068997287a032400689970d0219ec33986850226258c0648f531b45258e47380f312c53d4e37e8688932f112c7a94937885e47fa488c91101fe24da4c7c0dd05e1189644f884727d100363298625122e0034295894d11b624dc31493f892970f7488848b9a11222e2312d1e10c4a188c94446258c4a253446d860f001a14ac7ad886d10de3bac77790eb1172252c4cb916d07e633fc4c750eb929a236c006852b0c4a183c8668f5b8c923d6c3158968a19b21bc777858e9303086420a46258ce632ec310800d043a3ca4312852b129a236c342873f25be16e4325886f1dde183c9fc8f591301422607a898e9423171c5084e6b819233cc31e93de94373d642e091808cb3183c284d1810b1d00364a688db001a142432c94408a13253446d800d08fb)) (q (ReplayFast.packedGroup 6 0x11aa6c9c2e11ed1332e1a7826104c6364c20a8d9308ca097410e8675001600743438ccb05c23b8c1828fe721d61cfc7b48dbe9b431ccc8064d9388c64e7a2bbc10d06250d3e02d8f3d1c2210c4216867500160074343834f08c63f9c712873f0aed0d3e341825f00160984343825d00320acc6c992eb0ce603ac0998e351c1e388474183131b420d3c18089a49c4b10c4216800b003a118c7f38e331c4a25f2719c6750d0e1cfc12e903c9c2310c4216825f0016007412e8e3312fa244c15883051fce38444724e33886210b433a825f00160074343825d0562118c7f3873f0aee389683c91388aef09742bb4e118d0619d40b086f71b750c1612f825d0609364e34186730d0e09746c88e351c1e413c975897d069e3a0a6c7c00b0026006410e80eb0079362e1308263085e4ef49dd8414940b17245024d8991de05ac46e4d8582c224e26c0c25f0026007413181d5255607626bfc61b2035354e1e4894c9137097c131889a99cf1bc44894c6f813e4e7a4a6cc5525ed15e68bf85759e1222f215bc16302ca247a144c92d25f227ca116c22d07960f2447b422d91de0f3c4df41fb823e1a0c33a825f0016004c131825d00320a2472b822d0e4e0adc22a83bb0aea0df44a68381085a03ac0fd8d831b0e1bdc6c882e1211115d62ba832f12f915d6399822c8ae314dc85c42b784ba097c72b82b7045a0a241c385711b0636146c38d530d2e0d3c014826b0fda1fcc08d83c320d6362c25b8c971b1d15c608f8e57045a1c9c34186750016004c00c80eb129a1bdc87587330e621bc44e58e351d0e1dac719879b0bb639b2116c455045a395c144811f0cea002c343825d0032339c0758d831b0e1cf42a885790aea15c46bf8d891b021a6487a80348af30a2408f800b003208b467380eb18de098434386751cae098c12f83bb082a1cf46c38d8504ba360c6c785791afe07c432688dd252a23922bcc55106ee15e481d8d8903f600dc34c8d53274641da673c25f1cae098c1de8675001609840098019125240c2116ce570512047c00582610026098c12e80191b26339c71c8e1101d638cc4a68e25082a08b46df834d216225f2712c25f1c4a114c2288f549e7f179479f4e57851219d4343838707be0f8c86d90b50e7e44f4923845304ba384408f800b003203ac130821d04c610541168dbf0066097c712825d1c221a0c33e867500263de472b906b0ff23e94a00900aa27b19d434383df0e7e42d408f801907c6004c89e845124a544f612f8e25023e3d567aa8da5275a0c044d450b587be0f8c85a90eaa25b1224925858113a2176c4ea860f27a5436e33a86870e7e364c86d90eb8e6625f286dc6750d0e1cfc6c990b58e6642c2859c73311dd42c619589be9ed325f4472816112250c767b4831c9ffb11241db4e33843a3ff2144ce330512030405d845500963cf4858891908620cac4d450b186420a22719c451051219d412f826104ba413c7ab83148aef40f448f428985120f8c198898685130a241948976851309742bb8e0b04be385c3418675070e0bf414487f91f4a09a437b8e34851341ac1448e2d0d6a04ac71984bb1ac515de1e3825f0aee09749a750a584c632422bbd07911ca0f1c05d86750d0e098c12e908907b225f4216837b06fa15dc0ac8727046a4414489508991ca0f6c4c35079a03e0974827c2e305be383a81cc82f06a5407e34186750ded406612f8263274d403639889caa0171bdc7414ffd889210c479e4ffb866e4d027f4c09904e20ac27d8c7590c72407c4888fba9f0b236c86846c58d8a42627c1c2911f613d6e2e394089ea714cc2968a2a86330c6445983129e5314b47d54f1fa4d221ba0fbc1f719b13c0e0d883cd0e9e11147814f1d8b7a49fa62bcc57047d387e00780051c3d3c6e30987ce9def18dc4bc4ed988ae221a737c1a30b864e5a735c457021a092270fc637122e04241254e018d3a3dba6d7c44b1dc5368e2e1864690c710c430e914910c63b526becef5251622e26a0c627135534fe2a581c70b6134f600b8011129934ce3aa87510d1534c62e1888490c71fec4f88c789073489c41c88629a4316ec2a08645214a157a68cc6350f32113c3c94d0582b21f6c66c4cef9dd63b42672c4190c2e4c9a66fc637110e00341264cd5a56a08fa63dc3db083e3bb2635c7db1dde3c6c66c4c699dd63f1262cc73307ae4f72557c61d23f1276630a816b13b128460d18d04907315ac3f3428785ce0bac20a409b8d7e332441c8286811f026c047802093f700ac029927493ef0b8c06349f1816200fc00649dd9dea273e20082349387013c63446cb8dbe1b2c34541279cce369c0938d6e935f4fdc1f98faa9357183432349a1912e227c77587b10482000e66c80030f51266e24680e50a15262e20f916d1e12509a4c2c633216525e630d853b0cc125b60da81bf022925a686e875a92c713ac7fd400d801a3bda4aec00d27b125660068fe892a700349e0494d801a4eca49fc00d1a3124ee006913c9263003469f4929801a4e3248ec00d2071072e00681ca922f00348584911801a33ba481c00d1a65237e0068c7a91b7003470f48d7801a34f2468c00d1a6123360068f1e9197003467248b9801a31aa459c00d20150e7e006839e915f003492648ab801a3e0a44ac00d1f09033600680cc85f7003417d4873801a4062345c00d0d15) (q (ReplayFast.packedGroup 6 0x2c00e8687124a24e639f81931de624ca492c3c7083a098c12e875906d61dd46c7845f1e3a209439387db282a0e0a1b5c43306d60db4779832d11ca4a6c4c948e18c2e107412e845f1e3a3ccc798882505c6315487548dd87ae0f444dd446b88d6229e1bb845d114e23844928441087a24e462d889f0f6223743d449398de2402c8bd8946924b107478e832d0e4e43ac9c38d35132523864538617083a098412e88e1270e3c747988f3308be1c9c39980bb0dd2209441482f90fb6211c2198cd91396056430c912c91c323846c788eb84be09741f3934e91c310fc21e917b21a2269c08683311189229e1e38d908cfb10cc456446b86ee11ac3ba867d114e0f5c47784331249229e33e837708d61dd422e88eb216610cc47288e10656229a475c41d1e3a10fc475915b117f0cc4453467d86ee11ac22d87750d0619f434383db25ca24e42198331117e456c85a93f520c2271c4d2875b075e1bf471b493986ee11ac22e83d511c3456c1b2446b803a004c0ea845d08d623841e390190459238630b841d11c222843be82b321661104776932713a1238620e882b0fc2498c66c88e102c2253a235c26104ba11ac3d480bb127a3cb449c493d878e22b421983db124911ae00e801303aa117412f87e11142316c49e83c7275222b4219846a927b1f844508c5b0dd2098412e8edf127324e4220893c92731074492845f104a3bbc49c8eed127b0cb44a349399e2e2662499cda1056e4412492c32d11c9247e1ef8f8292331c9c4128d050701243629d8d7e91bb1a0c33a825d0dee0f541b2915b209e251a456c26304ba0df61be941b06f515d6131825d21610dde2ba893d115a395c492843d0eea087c49986350af623741ed8ccb0b9e18642a186090016007424492c927da0ddc0c948ad8aea24f449986350af623741ed841f121a110466585cf0a8624e493188231dd6110462b8fc7033e24943ac85b08aeb15ec46e841f0aea3fcc486457588b6087c33e86750d0e098c2ba893f065a244a2bac9190eea15ec46e845d123e10e43998575083e09743bd86e906624fac4564919926610fc48c915b066222b2499c57b11ba0f6c20f867d0cea1a1c13189410c1e24cc49e8ff327a624344378879043e116c777882b1eb2117c48f843f127e24644898577065622b2499c57b128223741ed841f04be098c49989251cae11543ac890d078a11040cf90a4926715ec46e89410b9a183ca138829108e191c3148932927318c4499457b9aea249421e83d11996339ca188ce70a86174c31c89391aea24941e886750d0e2434806873f123e1ccc8448d1d128218642bd860909d240ba806cce71d53174c86d4ce79aea24941e889390cfa1a1c3ad893d0e9e3aa412e8263201a0624673837a9d5319d4343873f123e1ccc75449399aea249420f867d0cea1a1c49c893d0eb61d3c6ea88231dd632dc486877519ce1cfc48f87331d1d339e219901f19ce3a1287ac6130e6216f49ee50b58d0619f48ad9434927335d449283d1087a107c49c819f037a243485a85e518ad42d620f8d75124a10f41e88939033e06f448690a5128207f41e8843d083e375466588251de63bbc84a50a58c56315a49cc93912820fb448f90892862243249cc6750d0e175c85a8613214a24e439f90db83124b2a85ac3ed1aea249420f891f1eb222844158dd49aeb0f9c6ba50a58bae18cc30586131272462423f84a9240d35d66ba90a5127942c61bd8189246142263078f13883e0f5c7894d7584be098c6ba890d0fee45ec0dd845307c225041e2891f0c1e1704a194d7587ce35d283cc5dd234941de3078f5520373dac9e94d75a032067c3178441083e35d448f83d718ad35d633a868704ba35d449c873d0c2615043dd87310b7a0e0444e815923ad35d6131825d03120dec2008433122608e418f8c6f1aea2462806c925127a24e433e86750d0e1cf43ad83d10e9e1cc4754500b8de2260a6c8c25d04be4d3a235c6f108d5360e8278d9105c6360a7f3c43d087e363c2bb89a69b070b846c145798af20fe49974f9d866e4cba7b4c62b1f8d3d5630791fa9e3b4a9c22f4f098b8a1d3c3b94775843e1dd2766c1b11e39395e229825f04c6073c7ce4e338b9a389631486469c23171c4d54ddb8c56184422f8f31104620a405d8eeb108e090432480ed0a5604f26c9ceef2405363e220843d12a9362631585cd1b0b183c3234d0d82b23bca665d387127132862e593fc8aef097c13084570aed25f620c841b12f9276e475924f123123fe2e489aa8eeb116c79e42b7856e362447f42b7856e36144e546bda73e00f405183d488db117c8ce877487ab0f54198832d116d0f56463832f130d08b611683d488d7261c47283cf13050f564dd89db07aa23ca1b2c36512ee0cb44d4436586460c9c4c3434f8c564452182c2bf06c900f6227803c85671ccc4a740eb8a7a1d1a01ec34f0de203ac1308013003a098c01e83eb221210b44728983082a087c4a381d30d7900f60758305069e19d412f800b04c2004c34382630566105401e8d8f0e7e04cc189925d21d634341808ca08567118c33a86870e7e43ac38882af1d9903ae182834f0dd2002c00c846508620acc05184c7099a03ac2864305869e332c235846d086210b433a800b003a1a1c12e83051fce1cfc6c990eb05c238526c9c25d1d36364c6ed446b9996) (ReplayFast.packedGroup 6 0xd4c46f48e18726237e2638e4a91bb3db41a945fd8ca6401c2fe476d8eda39ca466c76d1c75231e1d186dd1b2a27c46e048c5843a18e42a1907b191522363078733111a3d6245fc3d90e66454415b48bb849609242fa89ce916f002400281d8914f11643c946e78c721b9a452c7e51dd63bbc436930b0e26192244dc41d1046209477587db1da20794114439988320e62440c62313351fde2228ecc890b1064242477582d627a21d8c40907611c5e02990968dcf070c82c45fd80a617f2368c63b1a7d1af621792e88d3b002469e468188921a020fec1fd223916a634e90308af7102c46645778de61b9a23fc21f230d0a0e12b828288234a2c6a843a188a20e821ddd0f111bd0e661e48398870711643684377886a254a1b5c41124f10ade21090ac85670f4c8af428987a63e9a017c02f2285098e222900484a718e4699879283f71e6c7e441339f86191a00ccc6910d9004e00c8013024310bc9de86e900b6017613082631401004e00c826104ba004c9de82f51dbe10dc05d82b306d60acc05d934306ed004e009801900ba1ba40908327070622ea090c25d04c20c0446e843305660c9c12e826106020adc1bb89b518b61af444f89a70f6207ec4ed405d80320174374813280bb0064130825d05e2006421b892d0dd210cc4df932913e6316c44f87b119b2056430b8c8511ee19d4343873f19ed004e00c826104ba004c02e812104a60c0449683bb0dd203841788c550c2e316c219886f113e26fc3d8828913da187c76d907913f90eee12e93ea84a7098412e8253277a0bd476f8437017626fc1b5d3431259094e46386e904be098412e813305e2100421b8315125a1be462a8c5b1102227c3d887a9025e1c5c116c6d5014a0ad2099c0bb01d244e449641218776006202ec0130032098412e805d077623dc09087e11142316c3748edf25ca26fa090c61704c209743d48c8501763cb44df405d80320eec009801904c20974496843700b9004e00c825302420894009845d04c2097430b81330dd2316c44f87b10f5202ec17884330566321445f413384c2089422e82b70016007412e82f51dbe02ec0c982b30f521f844508eff0e4e1e6c81e41219dba0dda02ec0e905e1004e130825d06020ddc12e841d002601749318c551049017612e8261060215dc15b896f18aa185c23f4013878e097413083010aee117433a825f0016004c00e8263273e017411681931066226c816836b0266048481881d50b4e16042a182f50b521a8a02ec3c704c610cc02e88f284a700643ba825304ba0984180857a84a709741308775060215dc12f8c5511ba229c3f2840108660c4c12980ed0d7a23ac7f388a48eeb097476e857b083a36441e3894d06620f9c46246bd883a354a2bac3ed0ae90c0621b898e83f70f9c63740198d7a238401e898704c200644c183df03f625f445b8301106615dc0768947131a110493186311fe10c0601e8364803323bc47288e1007a261c12f8013003a00641c3843d07e21fdc4bb8775128e074c0d08ddd060204746cc477580160984009801908b61dd44948417131a244c22f82b71052185c4ce88471c651fde47288e1007a261c21e800b04c2004c00c845907aa24a42bb87f7128e34544c648ef807a261c12f826107ce0fb44c1897d087a37544118eeb11de0d942bb894708b20c4c0768cfb131923be01e83d491c300f44c383c707a223844c188e503f631bc45b48e187b600f44c348dd84c20974456c0e105e122964aa938513c91fde20d841d12251d1629e85e1204119f61e48337262911fe4378edb12bd11ae315834f0a661eca1ddc44b1b150e0e198832913510ace4df825386ee094c46e89bb087a2382129c37706d6154415b89d504a60eec15983e721650ace1bb82b713aa0acc22e825d0b9a395c1c143bb86ee0adc4ea82b308a6117412f826304ba1fdc1dd88ef039e17341c1c9d10eea221421c8c5510dd0ace1bb836b0aa20adc4ea82530c220acc2208383078e1dac9d8901887070adc4ea837706d6154412982b308822382129c611114a107412991051eaa225c44f88a11dd6211c41593d31baa27444dd8e57129e11043158d8904823b4402b814713410dae15b8377083a36841b589d5139618447aa889f1142211c41593d31c2237544e8862b1376395c4a7436b803a002c0cd82b706ee0dac9948a1286d7368433a86870e8a45dc1eb8611083a3cdc8448f1d113e259421e884713c24f4c72b8a0c856f002c00e846b114e0dac2e7819507060adc2e78da10cea1a1c39e8dbe87070ddc453846b06d6173c1c1893286d7229c235837706d619f4492825f04c624e4456847f04ba246419689829233107421e92f512323c7249cc93911e70f6c1e888f29273097c13188ad08ff100423f49338cea002c00e868704ba06548154925914e11ac1bb86750016007434389388cfb229c23583770cea002c00e868712720dac33e837688ff1d641de436b914e11ac1bb867500160074343893908d60dac3a48633124a18642a18985281e12a4a1d847e924b229c2358377070719d4005801d0d0e098c12e81950e7a0e0a1b5c8a708d60ddc33a800b003a1a1c49c837708d6229c499843b124a0dac6758f3c92670f1c20e826304ba117c78e88250e4e1f6c66c81591de624cc1c1c36b070524f63938d0c924b229c23583770cea)))) (q (q (ReplayFast.packedGroup 6 0x81c2f14081a7fe196c3528789231a1e6c143846506c24d1202cc0251cfa0204713802f1c26016473384cb0a2902060128e7d19d61c2c38887151d163a147338e93099639cc3b38e8f073e1c6c27d896280db13fc6ca4059804a237a01ac4bb004b009409b8d6e804b0094713858b05fe00947138053001a392c01580351c2601643fc87fd1eda0f0c64b80811ce6077c0f681e71b8237b40a587f51d1e017e34a8ff680b300947138053001a392c0158059105e20dc7fa87bd192e020403f8e7303be079c08f805f1bda12dc72c90110b0e432a02cc0251c4e014c0068e4b005601b4333869105160164742406d801a3fdc725405f824a369a02cc2fd004a389c8719284806b00347258035004a389c029800d1c961b746e083c7005601e464b8d67010201fc7398ded03be052c25b8e590992399c09388c70016360428b85871076404201ac8dd0f7100960068e4b054e35bc01582a51c760a8470980250f723db47d2840d2802040488b85511d0a0b444724025804a37040068e4b054e35bc01582a51c760a84709825f1386359c6d38ded13e20e4c6ca4025801a392c1538d6f054a38ec1508e13006a1fcc1e194071cb212cc6238e67026235ba006c00d1ade01b473e8025054e389a012c06d1cfa00340948d6e801b066c73e81ab00b2066c73e805f1c260aac71d8047020637b41508e2700a6095c2618e7303e609740ac8ce908e607f46d389f1001a36540538025226e1e8c3a187c10f721edc2c487c5023641ac1c58389029212fc733812d018a031c21382bf07fd07f602f8e13033639f41508e27098639cc1558e3b03e6331c09291410ff9040e0cd8e7d098639cc02f8e13055638ec0818e59071a0a847134103833612b473e405f833639f40d5819b1cfa130c7398055092e00a40178e27020637b42c681e901021ee43db8fa51fea017c24e86b71d1607f46d38519055a399a0fec31121c650047424103805e389c12f8059033639f42618e7300aa00a403c804702960a940388e3b00424a0405387b90f6e1f147d287cb097e399c0fe8da7024e14643e681030cce0c8c7f541fd84be27c46ca8d552235066e3298059097a13e427b8e731b2a3a140cd8e1324da077c27a419b83361404713419b80b21ad417184e90f721edc7d28ff50912066c25e84a909f213dc7398e591b2a3a1402f82691bda07f4709419b891213a43db811b0a360bf4171807900b2011c0178e1306de012476e91ad1e6a066c9b390a71b4d13a6274858b805e384a27ac1e91bda052c023848909f213d443b8fd289d30b8c02c86ab06de1c5c6ca848909f2327c73381df228d0b8e36a807905c6365415c84e91cb2015489085011c2513a603a84e88a03016467586ab053a38ec2808e8b0e223a1445987691d1e353438e871b0d461e3414345018b161db2274c4a91cce13a43848e8a89d312ac73984e90952399c3698ceb0d4e1c3c74288b30a0213bc7eb86391ef1162e25e87091ccd145673982a9119913a63b38e8e89830c447ca405980b239f4036c06d09ee194a25dc7111cf90b8e282806d8e223a1202cc1ab00b2369c6e0806d1cce13e46ca802d055b0ab471384f91b2a02a409184f71d0a27dc3e487f3054209a470942ad89f2365435f84f71d0a0b8c3e3406d80da04de1538e27025300bc1568e1280db370402c8da7025214646b7802718ba389c1528e3b280e1f343dc86671f4a0a941508e3b2206384a02cc05900d6018c037806d1bda35bc72c8e27005e384c09b82ff855638ea09bcc95097e399a02cc059095a396425d8e13055a35bc1508e271b8207bc01380530b7233a409b87c11bda161c2c5858901021edc08d8c7f20d60bf41c39091048a091c17f8e67055613d4274821308210bfe02980810f6e3fd4809811b20d60e1c63f82fd2122091c12282ff08e6095c076852b0a2a0aac10981d9219605140a187a3017613c43d284110c16206a25dcdc1005e389c2608e6709f212cc6ca8e5905be00cc1538d6f025601541528e3b09763122260c059005e389c2dc8dc1098200cc26384ad1ade396409881ef228e15543dc8e8b1f4a0c44152864d1c76288c1918c808983047c29582a71ade050c28284ad1d0a396434982e10cd112ee0f98059898639ca017c0591ade00bc72c84c11cce1c5425d8e7c898301646b7802f096a396202cc0591cfa17f47258699005e39642598e67026227ea02cc02f1cb21c4402c870b1d0a0bf42608e8a8bfb00bc72c85fd1cfa12a4329c7151ccd17f601781ab895a396202cc0530a36046c3f6402f835600bc6b78893099a399a017c1ab0d7e018401486531cce01646ca802f0256443c34985fd05fa3a148718e8a8ca700a40d586bf00c2228c0988e8b0ca61b043dc87b71f4a046ca00828b1d0a0bf483a405989f2392c81c86bf00c2046c145805905fa369c09a80b1023241f403590628357018473e868f11c235bc38a802f0356399a470ce7d1126399c47087111d0a13dc1c98e4a91c339f40d5cd950d1e1afc0308ce911c235bc01487ed0236331c28d8da705fa04d4058811700d637b486381ab01011fb6014868f0f6e1fb403f832f1fd5238634788e10fda20bc3888e8509ee392c01b8101081a09ac16885510e6a23962da8e8e91c3046c8838f351b4d224e44988df8e2a39f2449c8931b4e23846ca9107105e) (ReplayFast.packedGroup 6 0x18841248ef5038a17fc089839f0fe91fe6084923c8fd711dc23a821721d113d620f83fa895713d4313847708ea183c25590e88ceb183c80d8f5887f711dc23a813307f643a22c6c74321a113d62c68501128628543fc89710cea18bc0d184f513fe21743f591e111b208f407a8a0a8ff3140431e845b05c610dc4cf87df065a27fa3fac05d210d1fb62ff839e8e8704243a147df8862113417144ab88e211cc66e8cd70956334a3e6c15924151f1e10389d68b1b1634280847708e61f344a187c7121d1f3630985510b0e140423b84750e12178c3e68cdd0c4e43a23e6c50113ae10d4280827b0eca23623e5c5010a3627fa3e3c627135621b442a85970f8b067c83144ad82ca12b2345c5dd0a76503a327c47708e61a2a2b4c64f0c3a430c8a5821d09da15a23e0c53b2041145e23884770a2d1ef627180208f4b336430b90d48b1311dc2398588895b1cd425647a3904a37523c6c01f11e91db68788cbb12011d9e462921a8e87041402e920a8e3b3bbc3ed8cd9127a3bfa38dc0cd003a12542be446f836232dc23785968e2f1d94384843513a51c26238847722fe1cdc44c460b81ea182a345c47f224519d631784f508de4e92333c61d086e1f7c0688ed501c6116c17545598dd22822280c6350cce14f42ac85010e8e1c244b3851b0b7a172c4b5868b0ce91c26333853d0c6a1d1c32a85750b72156428d832713611b7631a85d50ae9199e29b86668d97187421b87df0d6f0e2476a46b58922492a355c1cf0eb24c7a354c73513b11a9e10389cc8d471f6c7c046678cce0cc42ac469599b21ea477f8c5b0d270564348c0bb0d1b1c9c3748ca68d17259c3dd9329253622844a888e31056007c4ab868786760f84648468389120ffc3938cb327da1ba4a088fca8ceb243c09588e28cd30f449c346678a0222c431b85590e8e233c28d85cb0b7a22a4a1888d48b1311fc42b85968ab3162429b865d0cce24bc23884770b72176c2f089f511f218542ac46678a0214dc32e895b0c3a42e401a85b90bb61784868906313f227d447c8883138210d465283892291197e8cf90e48cbb186c84745598e62156463146538bb6197a305c47308ea18c47cc82408b1b18bc10b847708ea16fc78d858c8bfb085c23b84750be61fac11f45c9842e11dc23a862f0b8a1f3c2c6c85709e9162e1ed93868a0314042c4c6350ae915e640c92ae8aeb186c7c64563883e085c23b84751032208c44b92630ed647ea2b0c79922a915668b287dc8a3711c423b87310c2622643dd4515883e11048fd876108bd140610b85b90baa176c2f08515120a240431786130a0114562ea85db0a2a213c28d85b90c5e13d442e87eb274a156430585630ac227d22b1c21708ee11d478d45618a6e423a2acc62f042e11fa28dc5b908e211dc50785178e62184c2ad45158bb617542dc88570a2a179427a8613141d14562ed85d50a2a18c43178a068a2b215c2dc821709ea283c280c47108ee11d439884f7a2ca207227ac47708e6068c2cb44e98c76462225dc42d201d12b62b085e70ac512a60d58250893b0f5c2bc447f88ea11dc3e7440d88563eaa1ffc61f220a3bfc0ac889f24e6414a1eac5c922fe1e2c44f85ed108e23fa1ddc3d107a60f3457343b3883e3c3a1cfc11321b202e21c9c63703960932009c03700250e361a487330e8238e21c5cc630b925092129c01d03260664068935c8017002c1294389801627c21bbc00b1c3d0d960058fb0811f002c0474361801625b217fc00b0d950bee0058d3285d7002c66f42e780163e12171c00b1af90b8600588628533002c14c41138016044a08ac00b022900560058014855b002c4ae428780162562134c00b06ed0986005891c8397002c0e5425f8016245a12ec00b1221081e005890283fb002c1dd41ab8016236a0cdc00b11950526005847e825b002c45c4121801622ba066c00b11550176005889480b3002c066403d80160bea010c00b0d15007600580208027103434c90f8801700f409080590a7600f409080df007a004c09080590c3a18d432e86750d06098412e83010dee002c00e884110ee15cc2864059807a098412e81210602017402c412180ba3b741ea40598d0619d437b879b0259004e01e801300ba097c1308edd0f3618741b283d508b204842f091a30625004e0098f8b0cea1a0c37b812c802719d434380590e7e1a0c12e8da11dba1bdc76780131d3504de29c8142825b09747438e1500270b84009412b8c3a481a01ec03d025604b449686830cea09744c386f70de2413c89c4121813e14f40a1403d824200f2096c2d1002504ae1968012825314b49f94127908e3b6a081c4350ec904063078600818b14cc9fc40818c1e46048bf406d8866437202ec431043a017202cc4350ae900d62ea9048805f051c02b879c804b4b14126400d805e389c0128e7d0e163a2c36680351d0a1b7c00683110e0500360128e7d001a392c02c8d6f0056369c63289c2805f003472580591ade009473e8ceb00a61c54017870b1cce384c745825d00da39642588e7320aa1d9c6e08e8f1a9a1aa43888e851d261b2c17582e70f120eca036c0591ade009473e87151cce1c447428081025601b2040c0251cfa33ac02c8d6f001a392c01587151cce00bc709870b1d16125c26b87111d0a3a4c0408e8f0ed238ec32d868d013615442ac85871b82)) (q (ReplayFast.packedGroup 6 0x6342c78f7f1229147e296851e81cb034c072801c8a17122429c93ed0a15073631081cd0242017435a418d840e1a9c27b86210b9a06342e090831209063627b8cbb0c1e16e423b847511e217047ac8905112e06344718217271513de2e684f68a3f3b6c421851e8d4f081c3e386a6903718ac3f6c62912c11a9e38494310d4e18ac3b6c5c712cd1a9ea1881df0c1e11dc23a85c70eda27344b386a71eb11c262e087088f8f3e2c357921b0f8e26244628c5113f223243e5c62701891f1e11984170306183c2dc847708ea1f1c10b862b088217f440c819f10464e7410647c78ece1f1a2cbc6270b2d1f1e1198401243608c406985c112d618f412f824c8e6f08cc90d84030802035c065881a8e2f482c06f8623046205cc3f647098b8e283a1e4c3c907651a9e10b91b489d3060487e91f702260704043820a831b18ec2a1817b031a182c64e8121003a1294274460b8c76150c310821d0496277484d812089ef171c480446f8e4e50a2103c4f708de081a2c6c3e71921148628083c707a20f5c1ed89e713ae4a5c484451782420fee2e8931e85c70e2412642078a020b8c50c860f07f627e4227852112d618f43ef928b141e1c2410389d287f7140450c860f0a420cc438b42e38b1a14842c682e307f6418c86885170162039409045178d4e145c3059087119d1a9e31c845b2516434483185170712182c4678543193a0172305c5170a363d944644517a862418c0e781cd038e43440898105103a1fd43078517227e08bc21a83f10c1624044e683d90719182e28d87091381145e238847302b2011c0c587410a2e1cc475885a51d59145e48089e3139a0f648e743fb8c1e22c428b895b083e146c4b38c5112c2238c31483db07f5145e8f088b085c7163419882e30a66182c4a88cbb12ce145c2b5889d0b1e3b744a4460b8c1e3d641fbd375113d0b8e30782e31eb2227c423890685c7116c31c860b07ee10c4171928b0d4d0fde3078639043a11dc23a89c113ea150c0c78cf113de18a430090e910de0fdc77790952695182e28b884f10de241a1dfc45b0eb20efa2fdd2c31405163628085fb13fe1f2c50a860b12e2163419888d88c1714042fd860b141617944ff841f08821f1c46c873712120f6c62b81a103f6279a3e3c4410a0203d413d824113ae3bac1eb8f488c1714042fd87cb142a27fc20f860b12e211043e388d904f6275c1eb8f108f8f14042fd89ff0c42140463e832d133d182e28085fb0f9628542a186390c16236483181cd038e43440898c9d0fe9182e28089ff04f6275c62c874921bd17ee22786390a0211cc23a87c712e220dc3098a1523c22364505853101ea182c2fd8445033e279c3ac885b8ba2415a41bc5010c72113c3e38971042e11dc23a8837142a32ec4eb884d9eb220ee44b87eb8fd6206241bc5010a2e1cc42b5889d279a3b744cf47c788621404171928b142a184c38487c68fd718c450547378a02314487887368e2f25ac46a858d0e2e283a2cbc629140d147e23984750c52147a2cac54b038e05e485f44f7906e14044a184f7121e157631587ea8a4318ac2ae44f7926a13dc280852d128513de28089430c9621b443f90d101da12ac49a44f5883e3752255c47308ea18a4290446f8a0211dc23984ab09ee250c313883b08de24bc2ca890f089a418c0cf859709ea215c1fb8eef0efa1ccc7a089208b2b13dc237892f089e085c41d85011286189c255847708ea13d40cf81b1124e0f9432788190e92225c8888f59124113d627b883b0a02250c313858888df13dc28089430c4e216c237892710761154220847708e64e5c32384f5033e21b41e388550b2a1d24426485b89ee243c28084f71286189c23b847308ea418c8688935033e03b42cb885b0f5e14b4290484da2220f5c490483b89ee20de280860f12851cde39b8a14837f06d40df8112903732fc40e825f04911cde40d89d68bff207445d4529903a434227bc4ab0a02188c2948c5101be3c1c905823102e61fb439b89710bfe28544eb821709ed1cde0ac88370e6d1fb611a8401103a09244ee81b90fda097a40ec109020a007239bc47712ce1e2c4a8452989561cdc31385290abb085c40e45298aba3e2c357883b0a52256c1958948907722c4294c2310a52486a2aec55d119e43c440d88c08abb20ec311855d12ce3b741188995065627d42948f628abb1cdc41d860f0c4e188c238847708e611d476e90f10462213440d89c112a2430c7b1815901a615744e4484d8c1e1c24195897e8abb157412f852f109a430443f80ed0a4120ee41b873688df11dc239846e906f085c313881d88ea11dc30790e88e6f140446c85ff0e6e25c410b881d142a13dc87889d6903b14043578f8b13fe0cac4cf47378bfe140487882310e6e275a40dc6130e111cde280847708e618f422d9063055a067c84085972436215ca0b8a148bff14043168a0a89ef11c423b84750c261cdc27b452981a6097c83144ab89561404484860f0a02242423984770a521d242ca8f6710e2189c321852d11f514a62c3881d11ea17fc0cf81d708b614a22ffc5011212189c23b84731036165c0d885fe903b1404484862708aa14a43e287eb11c5206e23b847510ae1f3c10b85ffa0c6238a294c5011212189c23b847308ea165c2c4885b042e1ebc471863d19e63bd437c80ed0a5223ea1cfc7f908a6) (q (ReplayFast.packedGroup 6 0x5fe1e881b3103a05fc1d987270e660a1460e418d8d92422a0bfc06b0366207408681d1031a13d441283d11dde05fc21e8f310f763ccc1d98f370e4e11cc2388285184911ce1428c2088e31ba405d85dd121905fe1e887bb07663d64393817f16ca2d845a285dd10c105fe089817f1082486c62241d190f220ac00f8dd5082e06740899352833b0c9c59c418d8c52024c32386490b7214ac2469244801f11d4239800f031a067423885b90b82074438485c9140e11fc07684e71f122354295810901421224922447fa1a206720e8c4710b72067423f86ab031a173422d81d1001e1844239847509ee18a428d8f890c9203b443c8fcf10561e3447c451b831a14b427bc18d08e217340ce845b247e23ea273c18d001e11cc23a84e688ff0634238819d08b6166a23bc6cf0b1111c6007818d0c22085423b847521d206740e8800f031a1844314847113de10ac28d8a0308fe277c6ea83d1087a20944148c9b07663cc43ed88470dd21c9c05d8cd90c96056429592671f66124c24a84e309ca0bec28b44e78a5e3e2223fd247033911c62cb818c833b06740c6847108fe17044b5447f88e206740e8895b031a003c23f876d0b9a007c47186e712ad11fe0ce800f031a184441488471db62582238c00f033a0634308821508ee11d43f690e883a30744007818d0c22085423b847508e243a4313862908fe31d4503447f831a003c308847708ea0854238881b21d111c60e8819d031a16e42388c750eda150c4b086290a420564964447188fe113c0ce800f031a18444b5863d08e21e5c37c851f140d11c623f818d033a25ac384844f0c7a09342388473094e122471f447f8b8206320e8c00f031a184410a81d10c5211fca0641d183a206342e688fa83a307440c6800f0c2211dc23a821521d218a4501929b11f507460c6800f0c2211dc23a821521d215440e8864b10de3bbc77f8727031a18a431385fb140d07460c686290c4e003c29581d1140d0676007818d0c2215740c6862b001e184410a847708ea17f421585f3100611fc3f0889f10de08ac77f86490176067427b852b031a14cc27388ce8bfb003c10a847508ee0634308862b1006227c32785fd0e4e3bfa327c18d0c56056429045fd801e10ac007821508ea11dc0c686110c56200c44f918f001e0634308862b08ea11dc10a85f30fc208ac05d85b9278e11fc43786490a563eca27bc4f7031917260c685cd0b8224122cdd23f09ed16267bc84a70ac701bc82645238596072a290c00f042a11dc23a87a48a2b107497a4501883a06c43178c56841b11543a98796839b0cdc1e691b0831b003c2808617031a27fc106845b039a2864290923f12124a6c50a879b1f92279c1d98727258507362808a0b039a08362808971141618c4007861708ea11dc10a8819112e208c280818d13fe10ac2b192630a2a14843278a18831b003c30b8501031a286410689090b9225c450581cd8c5a1f140e6420d8a02063450c8523041a279a291c501031a2864833897108ea11dc00782150c2e18bc3e787e510321f641f285010a4623649148ccd133e42dc4db452387ca003c30b821508ee11d440c8897039a067c29187490c9e16e405082108a47003c30b850112963d644eb41cd801e185c23a8477042a206444b842b039a16243af877c841b1d3c10689710c5e06c40e6420d8a02418c505819f0c5a07360078617042a11dc23984750b350636280818d142a073448486e713ce31d44b884450ba6003c30b821508ee11d45058631103217f43ec8897033e33647ac815913ae0fac10644e78142050a0e6c501039a1c9c0c692c31429073600790a30399081e0b083d91e4d0736280818d142a18e4007842b0c2e11cc23a8c8513ae09ec46c877d112e21fc0e689710caa43444db8a0b01da1bf4291852b03a3174434141cd8a02003c30b842b0efa225c23a8477042a1faa0c6c00f085614042388731031a2424872919f25410636398800f0856185c280847108ee4414994916d02b2275c44e83eb04f615ac46c855b0b7246da007c501031a07344ff818d0a02003c50a82070b9624244a185b903a2275c0c083eb0c990746280818d001e285430982070b7a28642e58909286225c410b847708ea21320e6c501031a003c50a8613040e16f450c85cb121250c44b8821708ee11d441d87ba801f14040c68943040e003c50c85c512121abc628835511b1003e280818d12861d9c0c685010c72250c10e86210a86182410385b9039a25c40078759245e282c0cf863103a227fc2208521083e315a0e8c501031a081c2dc8543001e1d6431c8943043a1884304922f03a2139c272805c801f14040c681cd12e2085c10389090c72250c10e86210a8618242dc89e7088a06841e9800f0862113c2738159031e275c19b8733084a0d64403880f102e3fec15e8749082a48bc2d684a51f21139e0c685012046250a007c18d0a02250c31090830a02063448481cd12e2279c1e981a1040e18e44a1821d0c42150c30485b908e211cc0c783f1001e01742528e2c801f18e400784e71f1e415c6fa848f05f507360c685010c72250c10e86210a86182435381cd000e02dc30546a78c723f42171c44d0c760b8c89344ab8a724c020c6c60f031a24d4296818d0a3e3b6c37c86fd10da21bc48d887f1dde116425580ed0d4d1ad620c8dd48d4f) (ReplayFast.packedGroup 6 0x1f7c6498d1086430c8401686a70c1e1ca4314852f02020e2c436886f10fe1f6c777924f0f52316c1a886fd184202ec37480f7206a1d7e26e85248d4f183c2f785330c490c8601686a7005a1ca4080886f0fb63bbc3d48c6319b23bfc62d80bb02b21c9c37483210742300a190c02d020221bc7778eff18b61ba439387db19b205643d480bb194e0c82394c02d0a664fa494d886f187e1c263ed8eef0f52336477f8c5b0e0b02ec376c1590e4e1ba41d0c48924cd0c8601686cb0c5214bc19080f7020221b437e840d10fe1ba429284dd07411b2e6548bd48d4f0ca459c464f8ede1c143bc46078b9a0f6444645fd9a3e25a21d0c02d17aa040443787db0f52318c05d903517b1030601683a101822c2c61e8bab04f6309422088bd10463bac67f8c42818300b419880c0825f0f3c68940c1805a0e8409785fd0c56183c57e80c1179e14cc324886d10de3bac3ed8fc7185230d407a8cff135e0fcc3748edd16ae493c11590e5182e02ec61c8f150c0e40d2060c62b085203045ab85c90c56183c4378eef08ea3d6461c8cbb182d17f61988b9c8aa718a45d1412f8aa600b4198812e8b93040461a4553805a2e741928b80825f1ae45fc41238aa6048c09793828183030491d92370aa616e49db859b8a561a0a1d0c3a108dd15761978bdc88df00b4585827b184a11bc5ee92e51dba2d92237c32f00590e86016846f0b9217f476e862b005a1574016860f0bfa0874315844b076e166c06283a1178d17f631585fd085e183c299864910de3bbc7a58f59168a2ac4884859b169d17f6315855d0c1e18ac0628b2b0a661924436886f1dd61f6c7e38c85178e44245df45ef9eb22d122e4c02d08de2b0c307853327d236bc4379173171511be016852108de3b742f7446f8b9218ac30786b9167214cc215864910da21bc77587db1dde3f1c1148c851dfe2fc40ac846f17cd14861948b80874318ac29980c508620f7429082c5074203b44d785fb8dd2330a2f9c291253a03b47ff45ef8c561ae40628bb28b931ae4570459b834214cc7214597869e14cc50b45898b9a4f9a2b4c5cd24dd15760628ad28a432efc239c60f232a36221a8cf5917cd053e8b0914b0c3a087431a8d190f32423c55784ed0ad2053c30442e18c3a452476a803f0587114c1c980b1110d05fe22483e3076d029e4098fc6805b05fc52a82e11522029c517845b058617bc2f2821f083e0d445218473005a2992239c2e108e50d460bf8a5505c22a44290835086fb10cc137833b06f9146e2f18e7485c305fc52a835105c2290c3cc8fc10aba2994378851b227115768b7835185862a7c3148a96858705fc52a8351153e0b0c52182e11522148683190d10d960cb4532451f9dde0ada161c17f14aa087c10a86170856147c548832d14ca116c0538a2f005b0c9c53983db25ca29fc78a8f0d15120cd400f843d104620947998f31102e1f6c37580ab058633643e4802d018d147e1a88a9f22de0d4454f8a650de244e43cc8fc10a373a1c8c682df1c290e660a8839889ef0f6c0994351952e0d440e88edd14c911d68b68f6b1c210e6603881d886a3183c521847514ca2a5c1a88edb0a5a29fc437840d0fb63bbc3748cd90f523bfc0ac80bb0e4e329a1a8ca430c1e2a5c19ccedb048f3d1c43741d18a5a4fe20bfc1d10672091c54f835102fe45bc5484351948613dc548832714e62a5c220833906a2090411f8057033e10ac16888d3073203ec3a48283104a117c00f83c7242e2a221a8c42b0fca3bac3ed8eef104633643d48eff18b6117c1a880bb0dd23cec53f439986720b1422c8441048203b4189883305022a241cc8a7f086609bc7979413242513de19c879909ee458c53944f79486185c19c84f5145e13dc3f287db1dde33643d48c851dfe316c0ac80bb0d1a29fa27ac79922ad091e19c82471dba290a123c3390c1e0b444698247152211044528ed104822a5c02b860f1db603ec141886e848f13d4539860f067210bc7a5886f048e192227bcfc5152d0a0e3ed828289eb2a5c273c4470a5a03fc9fb433994ca0ce4239447f904621b444b845f1b0a1dac7aa43398672299437884e7153e18ac23f44e78c3a452c3cc908f09fe3a1a23fca6508eb1bc42148fab0a5a2a5a19cca65067211ce1968a908673290c532861703a20ce453f93291536187c78b889f0f6232145178473153e18d43cc8c6c86730ce452144739e2e227c42386171db62a5a238c1191b510ce6216861706463c5c539889f07d24ba44238799153e4fe4123c6471c2214ac1234283801e10ac30b8cd90456051c016910c848f16e43418a9a83a318c454b417f82fe29fc9068a2f08820f6c9c38cb1153505fe20f83d724c6208c4128eeb10123bbc21b84250e663fb437480e92256056454b835b1f8a099453982c505f1029e053832714e5029e156817f0c7a3bf454490d1014e418a0bfc6170462290a053c43d07a206cc035817f014e29cc08782e709ea2094777841f270e3d6454d8a7f019a32ec5218f31017610f41e8938707661dfc54d87270dd2030e24a9266814f05fc12381bb00d6091417e81171f7a420405381d10186208a0e8c01f1baa290c20c91f714fd030e007843d07a22094777841f270e0ecc3bf8f5915361c9c39787290dd229fc65d8189194e0fb45218a65199e385c6c386ed057e030c40b83390505)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ac2af855b106a05b47fb486398662d4c30692f90fb621bc43186470e6a17b44ec48f586623b7459f88eb11e923ce0cf88f291eb0cc460a8331182614bc76e88ef167d23ce31c84968d0b1a1441248f182b24b3224bc75923e6125c2d946858fb61a1496648efa2d6171c1fb48eba586506c96644978df2125c29348e5967e2d4c9018f6b0201048e308812291c72e6c5c292f9162923860798bf491bf169c83148dd832e21ac92383f1077636ca46dd2471691236639a8a38919b2a3c53e88cd14a5234e5478a41003e2a1a44ac2212571035644a80d5003921ae4358a41145a058453e48cb91aa232c323886d10de21e47758eef105622e446983d108f12356315862914a1234e5368fc51519020e1628082919f2a0c53b8a4d119b110498948cb950a2a0c5358a4d01fe48b2464d3711451231e1ed936e8cdf19b4338866f068e3f72462c62b270122f61dd83f11c5d0eee46283bb117923161dd83db07ae2b92460c62908e922f657883d9181122ee3998731182917de2fb90fe9173294c3dd8a4e9167171c52948b18b8e173451643d5945629ec1ea8a94915f1bd43798020912b225400e48ab858a0bc2454c7310abd134625186d909a112a622b84a887ab05941ea48a3a4aa15da44cc493090d22564398fb88bf317e405c48938a921c9243bc3ed04de023490f41b790f220ac98940e3838206da068c0d101c5218e2e38c3290c317342e38b0090bb102c9458872909b18ec22b8ef5049a071c0d548418a5a29420dbc1b7003920ee2f6878a906f0f2c7ce47fd886e41b23f5c25d25b91db61b492bb16151b2e1fc91b087330e6418945ef8d7a1ff228dc3690a351726297864a8a43171c5ec40e381c6007227ad03b1b650d4639a81652629030601680c106a2148427a832f107514861a8916f0a420d44060802d066215745ce8edd16ae17243f28c350c6203d495f823d1852067c99a829107ce005463084031ea117267778f4b1e6e10cc60b455d8c6e200a290c83700590d4601683510aba00b42e483510a421b2c2e4802d06a21fac290c329065e2eca1a8c5c9018200b41a88329126e301a1a8cedd0b92030401683510ff647d421785ee86a300b406085c91dba1fec30785330eda1484315864910da21bc7758eef18aa44541a84025836605cc01245c9805a0cc401685c9106d20ee1988bce906f0ca41988bf890371f2415648198ce242f2409c6e92299200e2f085748ff710bc7a147ed8bba503a3f5d20101811f3e246850c8f9310dc9aa47c584620ab2365c60f005a1b2c30087c5247221bc7778f591b5e2efa2a9c62b0aa517be299860f0bde3d2c43781010c9218ac5d145ef8c1e2c6c7bb85ee8f8f1af433547c58c52074459547a7a32a18022e4cc3d005a1e6c3d38c3d005a14cc30785c9173a18ac324886f1dde3d6476e8c1722622d5a2e4cedd16ae1f1460b8f37113e211c2e447c5858a10cc22b821f1a3e3f3483490dd26c11ece3008f87257d1e9e5e780c50c5230d23d2c5df0d050d4613783508f4341bc921479d885211d23c6c62b0f660d3a3bcc44f12451dbe33c867f28691db659c86b9163503060608148805f066c834400f801e00ba001c00f00051b3e007879c8cd7003c33546bd801e1e9a1d2c00f0f410d8e24885808643110421f8b80829302d4016814915fa0c841b1832f15a50d8e0a78ab1085e0b141b18ac31e961f943cc8d190d7a2c0c29b8531257e350c1d28af486c70b14217844b043e31e43fd8111130242da190c149005a0ca4570414982920d8c05a86cf0eda0c8232ec5370cb91db6225879922c600b49728ca923de2efa330c44b085e0b1483f90b688e33bac9954321816a19843cc802d0a420c8423846618c3618dc3cc85370cc11b3e05a802d0f320cbc8128b2a86c705245ab8363016911be22281a102c64f821b1c6352536410c61c4149816a053c0a4432181e603d45ff4149829200b217cc4d10d9e340a0a4cedd02910b8621a82e082930cbc5e740e98c2e321205ac46f016a0306198802c816b0c8405a80c1005a30d4314852f0ede1db45e782c501d2305c21285fb1f5503a622b9113058a10dc10f8d1f00da105431e80e92256188c65890af06c60dac0d582f909ca138c82686f5126201c40a4476f805a0ca45fc476d8c520312190c0b5005a0c841988afc864302d401680c1043e18f422d906325160c843b68331186a32a40808bcf10de1f6c9278c1722263c540ec476d86622d5a353c19b19e507f63148b5c816b0304016844d016a2c2c31e81fd16ca1f7c831928b188a178c2e587311dc605fc1db8c250e823eb40b28dd284a71d0473841fd84f64b9461240b58182087c01680b50c7a1a9c299825315621f7c5818b0706d218a404081fd15d9094e12987298c522c0a353c6a70d6f10c486890631eca188c35b46a7805a1db421786a70e523d2c43781008d4f36bc353476d805a14cc3658629020203144378b2b26f21f6c206838b27ca1ea466c86e917b21c9c3b5c0bb0ecf05641d046cb8d962d72129c5330c1e32a43248f1f15a502d6060876715c21dac55890d10c7a113494590630862087c0168d1121020cbc0038017016a343c89f8ad321ba094a3b5c02d085614cc3078b030c523b6c07b86fd081a11d4436886f0dd22c1c43f87db0a4a1ea426e80bb20691d9e31e844d0642) (ReplayFast.packedGroup 6 0x4b0c966837303250c6e04e80e7891a1352025c16d0096409203ec2c91fc501de6a7831a80cf0b1423382c51ea20a4c12e933301a9012e0b68077126e05b4773863902da01dc22582c5085e16441a282230c0a088402592dd01ce1e0c00e8067189e0494646807d00d616da1a2c42f089642dc2c882c5068a33d41ae8d1f0dea1fac1784345885e020c22585910c720b1433d8f5108ce0ce423d825d068a19bc27f85b70b6201bc25884b9203a3632337d399052603522c8c2c508ce21322afcf51067113fe0358f9089fb1cc45c444a38f0620f425144eba6ee252a268c4eb09da0bd2266c63923e501de0b6842f00ee4712262ce5f096b1c2c73142e987363cba14dc7a915490a1e7ac8b2e83cb0a6c2d7407783ca17440f282e902da132c23082870232355c27f86390c7e132c6ab84ed01ce13f4264846107d20f8c217889501aa01dc3a08513067209cc3564077912a132425884cb202e167c304866f00ee1b342af4287885e18ec893928b049a071c84092bd10e60a1c27d82f6869f36940928d6c85d305b4230842f05d24af408c8cd10c764a2c840887320063632174c1e505a215b415182a9097213142998d9b1c3638347278efb1c81079676e816d08c20fa41f781e50a864b241748119257a18ec81d824c85d305b41f781e505d2150c96483e3224e0d3c04884b51f1e4ee21a7c5432592187c2448d5709da039c86b8e4885d307942a1816d08c20f8c1f7842f10c604647ea856d0122027415792c309124b2406a814d09a2435c89787030da20ba4299872a83cb079408c81e5113205b423083e907c610bc10f863b1a22420416380b70cf60bdc27d860883cb22642958edd02da0fa41f7912703ca024404e84cd096a0aa406a854b0c7216b43a08f610671079630785911aae4e2405d862b0f1a1924436886f1dd61f6c1a7822b044e0fcc211823f03ca2b5a431c42f0c76218a44cc16d08c218e444c811902da0fbc2b682af1fc24e24430852f1a5122662178863a24e09340e39405013a0aa442e812101620bc241ad2830ad9200631c88751ee24d22143c44d0c76087c1268287016e167a3c0c6050cf51cae36b8ebb0e163b0236bc7070e223af2368c2211f411b2e1378f051e5d03de07980f7157d1a9617b86a505e11ac67da88ae8cf74cec20a455f8a924cec8978020843728f45418a8f039a29e20e0d1eb0f0105b633d816d1dba086c2af816d1dba070410dca3d151e2a3429688ee83830dc40b681c10d62086c73a46b18b8e0ca45fb41c1823207046d446ab8c7606f425445f791fe2114631401980323b6a2d9c1191b3607060e088e11731070607a80f716f505b61b881c1242207041b8816d19da43dc46b41c183820cc430783710ba216e47e488cb0437237c83441c1843650c408c816d043643f41f6864d014a061410881c101a9086e198816d05a20dc473a88b10b8e12241378e4d04363852251c5f7245e16cc2d88895094a128c06a88af01ce12348a6417d82fa4b2219cc78306711a1639d88988cf7150c2a8816d06920b4431f879b25861224726826d0ba24b241bc8e148aef029492b455f8c7e05b4299879b100239a226fc5ed1c21125e3dd8ba0869f171c58c834f166d0d462e38b5a867315dc17d416d9dba05b4307835114f228f419c8a8c86a305b41a8855f0832137c33d849710de21e43ed882b249e1ad446783d724c61b9c50f44978c1e3b6c24b467b89be157c24b816d1dba28cc22093131052211c33d44df89be157c24b83510ba205b476e867b10f220ac35a86ab1475157e0b68edd1472137e4758350892f0d4476e816d14f628fc20c909d092e29443429262892f05b476e8a3f14f60d442e885430c1e4b943998a2b0792411c3ac8a8486a305b476e84df0c52157c1a884970d6221bc43c87db10564be446646b19dba05b433d84de892f3b740b684df0c52157c1a8863b11ba17640de867b10da21bc43c887f0fb620ac97c88d321a203b424b467b8c1e3b6a1a8c4190c1e290446c867b07ae3844099886f10e20fe4220843d087e20243d68351146628ec51b83570eee287431e90d123e61d64087831104ca1b542ec86d1011e0ad233dc5c7148119967b58eda8abf3b740b684df0c52183c51c8a7d083a157c52584410b8e48b4099939701da03fc1e383d1033e29a496c8a768abf05b476e8a3914fa137c314863b11ba17640de8e1110da21e443f882b003e29dc86880ed0c52125e296849689bf28fc54a8a7b25f21f6c412909d0d964c4a0b6cedd066223d40b684df0cca2394308860110de1f6c2af466597322d4c31586110abe1f6c437941e8abf23c498444df91ea157c26f8edd066223922afc533066223d476e8b530cf650c457c416d91ea0cc476e816d0abe14bc35885b90bb2192c436886f1dd61f6c40488e319fe0fcc1fc86d70cca4be457d46d796aa2aac39a83d925fd1ac6314852f0d621844300886d10de3bac43f87db25f2238c07a92bf275e23cc61346b18c5214bc5aa8b150c1a03d430088c5275e21b4222819f0c7221fc24b8b488abf30cc5cc8b5325f218ac3ed886f1c2105b647a83311dba218c0b684df8c22091c300416d9dba0cc447a88630c5214bc5aa860d23c6171c436886f10e221fc42787ad21a203b446d873512560f3439587730eee1d243588cf30df2149436b85f109be)) (q (ReplayFast.packedGroup 6 0x6fa18ac57b06291c6e30f871a85b7208c41288171dde0b6a286d0750cda3d5a285c4891f96138c28688910a15255e374911892ab188c63e495381f6015c141424b8e86092a4a8c6130af11ef62868fb309261ef24a7ce6d1ad207bc6dd408580d63ebc0424007800e32aa045c09701160072154d31b1d5504e615480850271253620582c90015250645b903a91cf077c4a042d78e06239a0bbc34102ee468216ac89502290b4e16a82d705a6361c71a83671c1524f608a893c929702842ef8212929314e49d04947813e3c023dac0a30a7204f21fac3f50f69250e0d083d3194125062e2876c825f10f4097480d8eea203449b493f907a083249ec50d0a1e1254272801c927318bc3188c42926b0fd48d34931991e0b1c0c2433f814243ea18cc40f067e0c62497c105013e061410447c9926a24ca1aec3e1126105d61f68174845f10dc3e480dd045e24bc0b981f0837f06fc104417586ba05d433d493788464c1249ace6b021a06cc0dc8059125d1a7604f869c92671e6c499469d87ce0a4492c93350db60052020d1f70d3a4f0c02080cb010f021c00e49338c7a116c988493190ce0cec7838181086a4ddc81f435d858a0d72495c16b125524be04f8138925b0f5c7fc43ad874a0eb20c2c175030a0072495c7350cf9249e0cf927686bb21dc1ae42e984de0fb4174425b87a2140212cc25904b6205a07bc0f715ba03d455b4925884a10ac55348a98a8222a22bcc5410af109e613c801c8feb150c2e786190c6e093c76c810f109a01748b487f4924318b490c491f864e0c8c56641218c7604822bfc6190afd24762158c6a8d9709bc79786cb28360e6a0cdc19b03b5044e21a8ca502f2044c11a491b865a0cc45104763801a3ce473887631cf524663868e788b3b2aac57d816b15cd0bce1798ada829f1e6468c8635043a18748a5814f2606423c276859c922f0f7c6334147828e000a48ac21d086e020a14cc29907ae2892472d2a910d90b3e47282ce922721a42f393e6911b1d3c446418ba0c61fe486881c50226062c40e49118c1e4c2a487c60f0ffd24361f188f28f8f41a43a4871126e5126624c849b0f8d238e19d826f0866238a434c4450e9e21a2484c7d910aa3c8a483c261046d0e7e0d281a3171d04b63fc839f020a04b43fa805d0806035c08981cb23411ffe3138da286730ce43ff490587be49f2481c32d16cd2406313843f0a291a066a787030d9a1a0247fc63d08b6417a47dcd1111f30b1c0368d0e91ef10bc13783dd21cd23d6217826f07ba4312472d11f11c923ce22785f325d1146e31f851a91cf3e8c67948e5a59e33ca471ceef0fb634da470c6c90bf91ab616586ac91bf170c09948dd81ba0f7c1378f2f07360b1c1308089052e46ea46dc40f080a0dfa291c52319792366777841f1eaa1dfc09987270dd20f1ca1548d7834a1d3c2cc48d3888e39ba0f5c62b0a29078e20e86110c5611040f586470266078c9cb441b8a5a106a467c533246d23368668d889197364c437489b887a0f3c67048998146050a441c3e925d11ab6228900e83e3041c085801c83d710740f886ad24c61f640f58cee83e33b4c20e86ad03e2498a43ac32d1641123e247858090e70f74770486388c610523fec2c702391916314864487ef14cc1fb858e8fd718a43ce478d8b9a171c568427d8e76064413e46d78606386a0f2c1e50b591b469ca8e7483c7078c4734501888a1402285c61f0a151ab6308889a8b2314cc2c8457d8c4e15f219cc33106711a3e38986d6840f108c103467b8866471a337c3ed0ff9182e2dd8d4083a318a40e844ad8b9612b2302c68f04d512ee22484ba8727114c1c945ff8b7e220a2fcc04b018116de228891e8b2b107478e45918c5626ba2bec60d1a4115a62208c568abf0f4c784429988660a6228ac41f0c1e13de2e684f689ff184420e813289a30f3c28a44c581fe15a2258c52d16a5128e3148b7c88c318a43158b98883717341ed93d68827106c6ea43fb82c63052090c12104990f56399873115d50d7602c8f2e8497188431d860b01ae27720b6c63b0b2a05b406b80cb103a0484125416d8c7616540c585ff024220740b6418b886a062c117433986520cbc5d742f387a22b620b6cef5081617e44ee409d885608aa025c16d013a458c0b6809d126e012a0c9c1cf0eb20fea025c2f3009605b404e82c5085e42dc76e807d08ce3f6c0c942f3809605b404e861f043e150c162842f1c920a76272855f08ce145a025c16d013a36bc025816d013a22c421783d50c5214b476e860f0c8e21bc7a5841284e710ac3158474813b05b4812809d02da0a742178272853b05b404e8461023205b41f483ef1dba18ec12681c7257a0a72139c465089a046204ec16d085e4734139809d0122035411080a502da10bc76e8639089e119477182a9055e0d743a092cd0ba23ea481d84a309a23f8426285cd1ea509ce1398edd02da10bc31c844f10ea11947ba8ee30022001414ec35d03261d02139c16d085e113c232816d085e0bcc1f483ef0c720d743a085430c3e228c13982b50db216a4381847a84e70fa4139935f06720a721aecedd00964b0c435819706b9104e51c808114810bce209805b0dd20bcc155901686bb40046df429d907a11ea03ec42f058a119c7a8844b204e4e6433786cd053a4ccc03e8020868b187c249857c8327) (q (ReplayFast.packedGroup 6 0x183c3ff886d10de21c442a87db109e3bbc3eb87ad0d2a18f4216844d043e1a9c59b82890d022cc2353c5411152235c0ac88f716611a0619d88f5225e1cec34086a68513187c46b82890abe14fc0ac872712c6182216bc63f016a0b5c52c860f219a4f4a16bc63f016a170c313860f05ae1ffc6bc923b10de1c245d8430380960b8c2e689670a66192c43787db05ae490c1c588eb17610b5e1fb8b1e84e303540368a6d17c22b6c2e682d70182189c1388b33247623ec5d7427185ae03043138adb14da14cc9f4886f109e09c216bcadb14da173402583f7175d09c62e6860f19762fdc23a88a911be4db206ac0d512fa092683181b321a2041412f809302db18f422d928b022a04da06ac97d01aa418c0cf90d101da05b48f08271085e04843a1824915d21ca42968f5b15d6473416b424981aa09c421791cd02da03544be90d101da418c0cf91e104e210bc09087430c7e3ef44a082d70bc60da45028e1d0606308460d8c0d0a5a1d3c1244743954e2d045a286290dfa14b430785cd0c8621b48e692a90e9e2cf2090c0e121a2041422d88e5024109c606a897d23c2434408280ed20c605b44c4890f04e21d0c30f82d70396036c24a8611130618a42968843081a13744dc4983977630742c78f6b0ffd0b5e30f90630c7a116c4a0841102f6138c16b867925e11d0e138863f032e178c3a1490f92fa4344082845b121e0482421c6290dfa14b476d88430a49243e06d88e5812a04da3a1ca0506462ef2138c3231591092648785c311c905ee31e845b0c3e258c20840d592fa05b4036863f15ce261476e8b3f0c22304c76d886f02f63b7459f863d043e1e6c94d8c5519f23f348348c1504e21b8c967861f0c121fe42a3881d01a905ee76e8b3f0c7a116c10f879b25363f3403b8c14827704b43a1817b049249ac09d497d82da01b44c1897d06521fec53c46598c4e2c842e085330cb126261918b20930f0cbc5dc498586462ee2391c723068d260e0b6897d1dba0ca4512860f147217e431387ff0bee21bc3848a7c92fb05b4194892f94b6074453d48e3a472304a167c0bb074105b60b688e3059d11de23b90d319e5238e49790d11f7a418c082934d04bd1b26868863d08b6340488f8ed719e50b3e22d8ee3059e05b4a1886c8859f05b4949833882db116c03688e31dc605b416786c9886618fc3cd86c892e3038450442cf88b63b8c167416d82da116c771891e831b0c8c551416d88b63b8c0b6906321a218fc3cd8fcd031a1434130c1c5021105b60b6897121a2041422d863d251609820b6d251077e05b431f89710f360632167c63f0f360b3a0c6c63d08b6087c7e6906900ee06324b8c97112fa18a419185f7179925fe30f87db1dde33643d48eff18b6056405d87270dd2143c4b1c60312c525f694d8c328fd72d4c59287eb16a925c61918b248d47183c299840d0c921ba443786a32299204e3d48c5b0176204a4b7c53311dd238e92888e292c7187c2448582927b0c8c51a48ff885a116c23248f9a5362a5225dc42d0c7a116c10f90d105c6418c94588ff19a212ec0ec48e38c7a116c10f90631a22238c19c46c988b6087c7e690691a9e1b2416485fc91c7012c47c4821951a03145e547c7908e208477286428acb163c51a42e38c46430c171823480db238c03683270aca419c868906317be3ef45f1810504be1f1c38b8b2e8f8f184420e8edb065a21e45d6882b1fd20f1c97a456580da0c9c2b28b2f0f7b3b744af456580da0c9c56b861117c618a42968edb10e21eb41ed845d0c7e1e6c3e3840c8a230f444b1406d91c60c9c4b7806c89ef18fc499406d820601b4552860f083e13dc59c862727a60f3c23a886f16622cdc77789690c3e244437487f90a7224f227bc41f0c1e0efc598843d09ee18a459a42f38b9a1704570406d85e6107422e821f0c7e1e6c7e690690d9212fc1b4883d1a9e25f43ad86e510de1f6c7778ed312e201b43dd897e897f3f3483486c90c7a184410f861f12ee20f46a7907512fa1b8c92a886f0fb608ac05d87bd0a2212fc2b28ec30e223b1a179c3bf08b618ec22e821f0c7e1e6c7e69069059e01dc3a489832536171c39882f323d9260e4bf8bfc93030744563497f83a22ec24bec6110c8e22143148bfe92ef14e42dc868292e3312c56e496f8c7e1174499493b8a5a2d6a172c5cd05c90b3e07090691f9a1b243a888af141109860c582610c7a116c9459063116e24ec868843519764dfc167905a92db17042e38b60925f49041f081bb0ff224ba03bcfa909c601da4b5c5390d051f3e1968bd2821314e4084881d022a1f3a394c6270e5125a60e290c8877f0f7c1df48e3864e238c1988a6891c70c9c198845b0c7a25a402580c10b8225ac51190a1146e2214437887911c620ac00f8a6a92d7189c20f860f079e1ffc23a8a6b10de29c465d88e3146d25a6198832712cf29640e88a6e92cb17e452d49638e9e43d24b0c5c1018123ee10f88fa8aef06f42e9857691f7116c31e88fb20c5257e5d681d117c525761968bba8afb09bc219837b19060564393857c91bf056489546458a5e19121e7c627087a107c30783cf11bd0b3e10f8219059e10524adc35706b209940ac82bb04261b542dc877691171ccc3b988891116215477792d692b3111c8cb42db866e108441282db10124cda0dfcf03102a3d3a0c1d21b0306) (ReplayFast.packedGroup 6 0x18ac0af47058a5a2182043c093010d051e2ec81470a72028409b81410d930e2410846a7961a25bc5b8469587ee28ca099c58502651a461f486ca8d03074455f466f8b8e2f4a0f2cf7103c9193e215862b24de4e5c3238645908a03522e4c42b08e915f652f879d151d145600f8687172113fe315860f245a191c18f80ff10de34ac5e944f78c1e111c315926f0c8e4e5c07f886f16a627ac3ed842b01a912ee619879d179511fe2e38b70864320944148eef108e22e42e4849685e704fc8c1814285af10a4230847485072a8478b8ab484e3225c44f8eeb0f6208fc4938cd88267000c1908103026609c41938b570c22006461a40f98c22111c315939724de191c02b80f910de3bbc1414271800604cc1908103064e000c138829b0c2200642e388eb18650a6e2738b5284e3000c223862b023e07ac1388611272e49bc323805701f221bc77789eb05073c5c141427196a607ae7e2852d246504ce01280030642040c1938b1508c204cc191840d16da1ba44b841a7864e0c8c5b641338a5a2e6203bc5331081000e01280b516ee18ac4d1807703d6047c13882d1000610bc8768bdf02662cbc215847517ca23ac5f385c1015104ce05a87bc800707ac05a802516ee18ac4d1807703be2f84220860f083e11fc23a8eeb17ca3b441208057034e2f9c2e093d3196e06a4099886f17be0f1c3ed8003013e060c59741a780ae2f9420f89a303be1b9c5ef8dd507a2069c41283b30fb61c9c0019045165d09c605a895e83d702d40128b770c5601dc53481eb175a17e42e08edd165e1844138886f0fb63bbc29993e519b245ac393815919ee2f920f5c0b5004a2ddc315807706562f84214847517ca1abc597923b246e16e42cd4137814204da0d6c09f237502a6222862b0c1e191c9cb926f10de06b43ed828301521ea205ac07720a202d20afd0cd0c8d051e2ec91b681ab015c0a38228816b009403b80b505ae03540af85b90b82171c0f58ea912d62ce20f5cc030d0e07aa0afc11f0c56183c323886f0fb6057c14d844111b10a6e3078b3308560a6a0afc62b0c1e191c4378eef0b1e1f6c0af8b1f12ea107c916874b0456015c174c0a9050502d616b80d50c56219c62980b5083e11d41968bb085af035417984bb0c56183c323886d1dd621bc19c84330bf20b5c17483e1230a3cac393907716650ba62fc8cb700962cc49cd812317d50b5e315860f0c8e21b477583390bf232dc025886f05ae0cec1f08f2b05d10b5e16b8bea85e7035417984bb8b820c862fc833885e718ac307864710de3bbc2c78edd0c56057c1988a5881ab2dec25d84bf161e035417985c111d62e02179c4bf161e0bcc5b3843306422de419d868707c22e0463393ce86430f4421e832081ab2dfc06a88ee897f10d40c0943889772dec1988a4889470cec3374347830a084a16bc2d701810ba651b8b370a6615f216bc2d70246096c53542d7966e1fdc598429b845208ac0ac80bb05d107ae2e38bf717de2cdc22083d1014210746ed415b8b860b5a03bc07715ae00945bb834717ce23340f58bac81f703ec0ad41eb80ee2b5c0f5842f004a2ddc14d91cd17bd0d1e03b8ad703d600945bb862b0b0e23345d685f923c22cbc2fb88eb17c907ae03b8ad7004a2ddc0f58be085af0b5c98b4321894613fa0afc60f0f56163c5d740778b0a01da0adc15b02be1b3c88542f383a22df216bcf870c890a6e0d185cd122501de01280770c7e1e6c08f829b05a2038416b82f31962365c1908ab711d22a9431584410c1e2294768824100ae02a4141886f12ee3612190c1eb07b638f42518515087a0f7c5bc42f385e62adc56f862b0607107c23a42f383d62dfc20f83db131611d49c38b791f92189c19042d7853610cc5bd8adb0b9a183c6c493e710de2fac19d82d71962245c59942d795b62dec2e6860f27ce2fac14d8bf725362374599429b8536351416b89030512078c4668b1e85af2dec56d88cd175d0a6e05a8903051207ae22081ea816b2dec31580b485130cb4563426d865a2c7a06ac52d16f902d65fb936d08e901de19c804b0c7e09bc3cd851b1c2a154400984891c9901b6726826d04de3852012c077004a418c868810504be01b406a80b517c231d45f3906717be1d3c0cf80ed0b822f8c314852d0c1e190c436886f10e221549548eef0f5a476c3278be50e4e061c2ef8362850f1f1c44f40b5a4a213da012c0d500da01dc05a8be10ff601b406a8077016a2f8463a8be714d22eb40128b2f0c22490c3ed886f04e317043228be2804b01b406a8077016a2f84218844d004a2eb463a8be7043e419c83186c917be10543a783b5068e1bc440c8e84816b4a4c8788b33085629b430880b5175e17e431393d308ea21bc5fb87db1dde06243d48eff0d22316a05ad23917e901de06a806d016a01dc56b8be123c22cbc5f1852d0c5217349f4886f0fb63bbc2c7929b081a4f943d48cd9175a2f9437487270176056409090f307c605ea03bd25115b6040c599863f0f3610ac94d8bf7043e116c31e8fcd00ee12fa05ac0d5016a29a4307853315ae17349f483f710de2eb43ed8eef1dba0a1c8b58c5b1dfe10ac11487a90e0a2f9205ac27101aa02d4511853309762a944778ca915be2b1c02585f905e6189c8bc840d27ca21bc37487270fb60a6c3b58cd8816b10b431f8303016a189c2e184bb05ae)))) (q (q (ReplayFast.packedGroup 6 0x83c22e86390026116431580230c7e183c3cd864724221e4c43786ff1dde0bec8fd872707da09dc912409b8c5636bc2be84bb1932111404d420f80261a1c31580230302183c323886d10de3bac777920b040b18ac6d78204811b023410742e9818a15f2139c5c10a41057e228833c804701940af827316e2019401180650b922c3216bc6fb0a4d09ce315815f002609cc59491f506062c92139c15f05ae183c18c8057088210ac31583490026077c33782731322229476d8ed10c8a090202bc441085618ac10b8647245a4e5c43780570fb61efc174822a8633057c009831923ea05f218cc62b02be183c009864710de3bbc8fa831882bf01940af8347163210a44608b16868f004c032815f23ea055c213852f002645b423a88a10c4e154c314882b0a29057e1a3860f02bd0d1e1a380650b8e14be0e88ba086bf0744546435183a230ca1a3c01323ea074431584bb0b8e1f3a16bc2d7068e047c307801306a2170429780c108960cf41af43518a8e07441a845478a8e0d1e03282d708fe32a49e542d787ee0b5a19ec29111f90b5e30782d70c56191c4378eef067a2ca48b683f319322c9a19ec34900260cf416b860f0c56191c4368eeb10de3bbc21683ed03be0d1c222862b0c8e21bc10b842b08ea1efc32743478c5623cc1a3456f96e2125e586842b004611d219ec60f092e18ac323886f1dde15bc195833c8adf183c315864710de3bbc18c841f024611d4594449780ca15bc314846116de2c5c92187e11142125a2b7c60f0c8e21bc3ed8eef0ade15dc91d8303162915de8b58b0c819f0cec2db80cf18c115be58c8cad16e1151e31588ce8a5f05f4091851b8b8e2ca2253c8850c162ca21bcc1d115290d7e1af8445044619ba1afc5c717890d1e5e2916b16450cf618c923b279a1cc45aa4319979a45ac592431797361e745b642d780ca0fdc35342959dfe4f34586428597861ecc5e542238a5e03d44624205897615f464c92bf07e645b46134203923a21ba0e4c33b213e061404cc2230d5901968688013040a019404c82d680cb08140328013021e061431f8daf21be080c31e845726a245d404c8d1b04be06ac0e4856f1ede1d6c46d918a8407080c831420580260fb4009820521a2043c0888346840b004c833863f1b5e437c31e84570026081418b82ad050a1c643ad86c305290c5e2bb82d7050a3dbc7008cae861f0a8418b42d7a1fa1aaa0e4d14504be0074046925682fb171c5e6406d88b2444c21980e102fa101c041401386921a4c31f87bd0f36004c22c911308660b44676808302fa012c28d84890aa201b20bec433058a038405c874b05ee1a9418c801c82af2db416b8b9a819f067c41f409b818a1e32011c62916dd004e42080130a7239a41a48693017211ec01185b90e0a151c0be40239082004c29c8e691cea008c26787151cfd008e1a48693002602e423d8011108214e4734811f00460bf46b881410136114414885b7120a0f7c71484a7039236b471e8e5b1b8607b435f802710f9026e73a80230c7e026c2f181d72191026e6b88e7506921a4c2c38157019e130c25b8e4d1cb600ac2aa809b1d1a0c4471441579cea37bc2d385a1114d033e73f833d19da067c0ab80cf056a0aec187830906bd033e1b783791c7a1da474840b98596041c27280cf017111ee29c808b0282050c0858114873f14e47e5431982160c62141c6270aa500de0e88b16802b1c043aa847a80270d24349803708b2210400985b90b82030483285430dfe1a140054013908200dc2448e4d1cea17441a4869308b232ec2a880230f56004c70a827705060a442db83df267200543ab8314850703040eb82831bde0e7c0d281a3066229321cacd1b0ded0a0e3a1886d10de3bac7778283196e0e52265d2c306e64b3225ecfdb26b100de1a486931082116428d90650c721bfc3c9800b23de00dc3408e74806f122c726851b0b0e0d2434985a31cb61b0436d827704d239fc70a84cb0d6600dc25e8e688f1b074454242698c46324c13446c18b0e0bf414984a51c521f5472d468191624dec195878c8bfb1a0455a430b86160a4c4944483a5da21ba18bc31706261b042bd439595e6289c5549239159500c66e181ed1ae1008e1a4869310824344088810d0046161c7e684770bfa1bfc3808311086a10cc28d8e5b1c5212242a883951c9a20bc00984831c2a00c46968d9690871b6436d80208bfb115c10f8fcd20d20c3438085fc908318fc3de879a905322dc83147c78e9247b21ccc40f0731132e2658f528047008c3dec3491b5e1a4a14ac2951de11eae21688828e970b1479046d180e611da2d2c2cb1f71008e01183491fb21a4a172c8b10f1a218491c82e480471eac1a48693018218fc426802308ae012c7a9879b1cd216942dc85c70f7a1d2c57d45a58c7609343688e75001a169472d86bb09791eae1a48693018218fc3cd87aa8f7b150c95944cb8a5a14cc47c8a3e897b132425e84cb1cfe39346b88fe520ba33223d5c63b08ae41a42e686d08723170407c40f781ee0e42320ccb703623bac436917927a6179c32088688e873d4c8bc46938b0a04cc00180250e861a4c1938abd09ce2be2349c9011dba183c46987ff162a21bc21587db1dde08a4115877f0d261df23a1c133000600943a1891e8e970cb45684743834e1cee30788d28e1329043ce8a3482bf) (ReplayFast.packedGroup 6 0xe41569033206a14346798ed7072900e62a28187092a1604975888f007245320dec5df05f506e617d82490c7a116c12f8023037206f4868425fa4361f1484041b985f6008c0dc83710a5618fc24485df05f226b42d48c5f196506ee1af8a5e837306e41b8802308720924831845b043e0ed48f841b986e2008c21c82fb08b612ec831821f037606e41da8d1b082a40c416580cd06c6097a25dc023049203041b8860f0c4e0bec2dc90d10c86043c088886d019a215483187490c3e067c0dd825f0b32346c24a853f2062160a01cc03909ad0dc61b8906888af187c30484e50e3506f622b85d30a8618ec0de85af00de045c96184e50162223c81a44578ba6150c31d81bd0b5e115c7e7806f021e12ea26fc2e9169512fe3078627143628e218cc53306310536979814d1ef912ee06692c8894f008c32c8a3888f7189c50d441387de252a17dc63f05f6418c0d9845b0c7a4a2ca18821f0e2e188c3e28fdf01ca18247b1871f21bd0cf60ac878a85f70bec124802308260cf45e6847b17790cf6011824905f6104c25384bb018231d419e8b548977008c12482fb08261f2c253ca7d151e11ee63a84758cea030222fcd931049104e17d824906bb0cc4190c32d14c50bee12482fb06ba104c1908427a5f21f6c43785c7084d104e1ae82490662104a213c4df0d51104e20e841325f21f743ed880b104a0f5c22f83f9126d104e01183eb865a296a1aec2fb18ea1fac124834786620cb451a42fb84920bec060860b241e21ba17dc60d049225b417d80c086071cd4181433da47230ca190c02318ea29e44718bb885d31704174431780460c5c8c083198a5a29ea18bcf1714b50c2e299850885f70bec31380230c8621bc777856501021962181c3cd1e9d0bee29993d485d30f344464295879a46ca139c5bb0f1d09b619b83cd101907f631381fc846f0c9c13642059fb2009205ac0b908f5026e299852d14c1008e04d82050692008c01280b50c1e04cc9e9886f1dde0a5439380131a6a026a05ac349004604cc2e080b4840b219c00940b58c1e026c00988670692008c09986270c8e21bc3ed80b5088e4e5c436926f01fe081404d85510026077c11b84470692004c0ef8b270856033a11bc31f09ed08161a4802302661704307834900260fac04d8023016a111c0c49397033e477c1a480230266189c323886f1dde02d4223937d002610b404d86af0aa2077c10291850e4e4f3451a88b50c9d0816223939703624df413988c30c9d026e1a48023004a004c0998627046e026c8788b190f3a2c3204dc349004604cc30785c1040a026c1a48023016a08dc09986270026191c4378eef097e0ba418f87ea85d32ca43dd8b24840b0d2401181330b0e183c4b083490026008c05a8133013608141f0833b046e189c9be87090afa321c393907681370d2401181330b82026c1a480130c1e008c05a8447046e04cc3138647272e21bc0cf884f1dde0ba40ac81810b1e22a4594409b8692183c01181330136161c4b0409b8692004c1f58023016a111c11b81330c4e4df43848181014a026a102c2050c1a19045438331184d0816223939726fa08140d8831f150509ce223939726fa06c451d42378692008c09986270b0e009405a8237276a22144378eef04e60c7c2c2831684e745ac5b842378692008c09985c104e60d2401180b5088e08dc30881330c4e004c9378885272e03fc437819f0fb64f1418f815905d212ea139c349004602d422386110266189c2c3827324de03fc17d84ff09750bee1128349004604cc2c38273094e21bc3ed80b5088e18449cb819f046e004ca0a82e987d6477a11bc2250692008c09986270b0e009411b93b505d2109c91d847514a50ba61a48023004a15ba11bc6110692008c09986270b0e02d40098447046e0cec1f082e905f62584442939710de067c3ed93c5063e05642be842d09d50bee3d08ccc85d31844112858704e6129c9be886f241e298a11bc4470c22161c11b8961110a4e5c43781b11dde45ac54342378c22083e2e0937c840b111c2c3827326fa4e5c0d88a5c81ab225c44f8eeb0f6203520afc7db019d035611f80cf9dd6085c120825901a902361f6833b0522449484f934d003a041c16588328083297c307941e8047004c6858013004612fc02040658e2239fa020c0650082183c04693b50182189c323886f1dde033c2c78156811b033c02080650026057c0468157040a0fdc526408d80260fb401185b9011908160328041019e11740ab8321082505f61f684350676449404c909f256e00720abc331148d033e02080651b5e055a04dc213041216e49d8408da1fa060421a90af0c4608dc06980e501c60232020c013004618fc22c809b0b72033c22e879b02fa3c1c274835d0bea1e4c68d8f6f07da01020bec0230136033c22e863f0f36258400983ed08b2060421a90fd0c7248443c986ff215e188c17d823704ee4b4c06980e506163522067c09b0b7218ac0118013019e05f48fa84e9272505f66d782e8819f36bc0be409b81360cb404d845d041e18ac01180130c7e183c3cd864710da21bc7758eef06ba033c65b87bb17b1033e3dd8bc48137004c01181812416033c0098023030210d404d83ed06764ddc2db40cf841e004c0118181241618ac307864710de3bbc43688551dd6004c060820507da36bc0678bcc841f)) (q (ReplayFast.packedGroup 6 0x118423584470c1e11c422f818d23c23d4c07b88c488e300dc011847e88bf1184235803708f6117c994847111d62c0223fc01915d111ee01b84e7159d11c62388fc488d700dc4c08adc88c300dc2fe445f806e033c33a832315a5115e39d8a4a8843183c50e87a715590fee2238aed098a30721cacac91776183c0ad418d831a2a921bcc59d07f605960b0816516a9081633a820482771d94200920b01be04ea1a8d0891541033e33a8ae080af21bc3ed8ed310da3bac7688eef08821074315861106a23bfc02b8557019d015e3088056830b005c0c2437181c202e405087b486c3484437f800a86a3108c43792fb10f10d1e01b833d81c204da187c7830b61057e0af88248617117c989418587da061433d42fb8c56110430788a5048203b41628b411db621e4415847910660f4459e42f9813e0fb4651425f8e2e097a0e4c3e103910b8e34f830e8597171446b42ad8c2622a2134ccbb04d106b61f681ac850b18546834273883224b2123c43105c5080e3158938837f000c5f4415583be004a099c3490d2502061a4813280ef0554391406788b217ca020c31100cd00e608f85b2806f00dc31580410c2201dc30f87a50912177c295864910de1f6c7778080806f06fc020861100ee187c01c8037148e23ac24487a50bbe030429586270c921a8c10142318cea2da2020c037008201dc35780231642480c44f8847037a28d40808b26806f01dc01b82310bbe18ac2cd93f8814302842ef8489055a134c36284da846306fc01b80c5008201dc3578023147202941f787330b1e22743d6880b085228fc29684bf0182091c3738a3a837f010403b81bd8bbe14e428583ef050a25220c3c3cd066e209c95f40819026247201bc077010200dc0c3862711d603020c3c18727f100de02080770d5e00e401b4081808201dc35780390046177c1f7864d02b202040e88733220a2c5a040c96b162101de03b802301022ef43078f59113e211c76d8bd282e718ac0de4081837e05cc03b8231265205cc31580770a360be404042318c56008c0dec5c9164105ce01c807700462da40208173086206f4523853308fe0b2a0dec04123c205ce01c849700ef0cbc0de8379067a01da071c4310c4608c47b28ed501a605cc00e80e3232501de01c8041037a01dc01187310c1a163c44f884704e60d1c3a085330de20c2c2ec85c705f63ae4762815909f6430a185c0c1276a189c1854347886247fc1918a4884e718342e3827280ef01dc19ec62b0f3901de0de8039004601dc19e932927961a5219ecca9162101de5198a4b116605ac03b82fb90760202165c0810c4617b419e8ed4852b50b43c5428581421b248db41bd80821de402081bd050a0a5416582fb0b721ccc8828159067f0fbc8db42fb8842480c39980a1113a202c3d683ef048e0cfc0e18b4c8597171c0de4295850a06f42dc804112da1ccc88283ef26190a160de80230b8e074460d41bd837a01041f7814684e738945c342498c56120c3234247879a0cdc4ad420b82d60a520dec0410ef206f20dfc779008106f6011860f008200e40de820b0c5606fc1238646837f00e40208023037a082c315860f037e2d8449d8a1a837f00e40208023037a082c31581bf010214b45ae41bf8072010401181bd041609241f2809f0c56183c50d82730a5605640df81428493183c23d852d09bd082e1058ba705d22e4c8ab91cd07de479c1918b7e8417109c58d8b1904e60ba40ac8b1307ca027c09b81bf86c208220dec60f037a18ac0df887b0c8d06fe3078b43085245b444f88471c4a2d020decb1117162e243138f5b037714b45c340c58c5603120dcc6a10e7d06d639a83cd037d023e0e18f008083023c0dc81b500722db431580231772232c02041b98072023c0da81bb219a183c3008461104106d6198832d011e00e40118a472112296a0d3c6751711055e46a93f8811f023c091c0df026d03361a290312125023e047803908c20334308802302ae4ca40918187048e19220c3c52b0f49055e5dc81d11825048e1a88bcc819b023c592803905f62c52047c32d030e055c315808f01da11041208eeb1046048c06680232626296a0abc0cd065a00e40ab40cd830e023c066862b01da110412087e50fb63b4c0ac86111dd6208c9df80bb10da0cb49898023059638445de41778a5a2eea083c1b502ed03360c3808f0072069c30880390046041c085832d16d22dbc76d886f03721f6c06693bf01760b2a0dbc1d1170d061e0c3862b011e03b422082411dd6208c011931310e9026e0118b6924722e1a047c039037a008c0db82490c220dc41a38a5f17722f2c142809b08d63b6c07a8423175e21bc9d787db033e4be41158229179a02ec0ac85df02ee1694047820a868f00e42308395247206ea124c1b7164a07445a941b7837a008c1a3861104921104091832d14c206dc52d43b5866228d21cac8cf15190dc65b68b992472293a1b1c8cb0c910d7e19b83cd235103f607e81af24550bee31584b127f10ab605084890a724b3426984a5019906de0db8eda84930cb43088039055a092217cc52d164d0b2e2ef84aa855b21bc77780390046480c5b442499db62dba0d3c1a7120506f629c9364837321bc3ed92f9065a2dc20c3c039065a2c3201cc1b920c606cc31e845b251643448338c7505f6092412f821f00461b440de84570c06) (q (ReplayFast.packedGroup 6 0x2a4308809d0006083c05486110136006201bc09d013602042fc803715cd02a604e8003004a026c054829b162902a604e80251dba069a00cca6d00322a3204ec09d0b9a480c44f88470c961ccc1ec889d0f5a1c543bb409d813a3b7405480f9019e19d404e80e1084a183c04d863f0e66480c789830b07ae0f2444e843b07f2202c1ab826505ea1e6c37a86f300162b0c0178af4819f026c0678aaa81f30d1c054c2e9013b02a4307809d01f21f344b940f9806e026c56681d115f102a63078037013618fc33a8733018202a41e481fb15960cac51340a9a406227c4238037013628a40808af8813b00dc04d863f0c1e0274555867501522ac439983d721be1d641d98aa8813b00dc307809b084a033c01b873324060f5c977889d113e0fe440587b1108e0d5c04e82df038d033e9948afb0cea23ac57e40a986a22aaa04dc0cf01360d1c7ec91e1015210bc07082c500da0bdc37480f901f6183c07e81271e962c442c48b3c824f1f944378edb170e3da460540fd95722ba431589251e5103ee07d80a9019e026c07082c5085e0bdc37491e11fb203f430784250efe19941cf40fd8152033c04d80e1058a10bc17b86e90c22108c69c924e81f7033c04d80a901c203e4203842f089e0b1420a833505e2099417b86e923c20d1c30780fb15520f3421280fc81f7026c1a380cf01523f6407082c5085e0bdc37480f9080e113c20a833505e2099421180fb079a108c30780fd8e66070207dcaf302522aea07cc44f024d03de0118bbf03a23072054c023013603dc0678fd9068e06dc05481bb119a05da054c09b068e033c07b81b7004647843078fd9023e4fa44378eef0b1e2c8407c838b0856008c067809b1fb2047c2e693e910de1f6c77787a904523c5c3bf877d017605644bd8b69177a2efc374872724ce02a400a82cd09262edc010834306c903e621580230c4e170c3ff93f910da21bc1188bbb12f63bac3ed824901fa322407d87a881ef026c06791e11fb20d1c07b80f90a5a4b941cf40f98cea03e42968aad11d6109c58040f781ee026c0678fd903f903e656981d11605026e04d804b019e03e4217821f010618f422790632516063485b40f9819e36bc07c83190136012c06081730b86192c437886d1dd6189c0678edd048d05ce07c83190136033c162817305061de455c8ae901ea17ec2c84283819e03e404d831900960304313860f0c9221b44378eeb048f10bc7a58b11196e243459e4173809603042178a4b144a19048bc8a7710de348c7a584be8137026c01180f902e6091c35b83190c1e0a0c5908bbb27d210ac1c585cd0c5221bc7d58bbd27ca1f6c37487270f521dac114428383a232a45a04247806e06de0118ac903a22ba20b9c02301f224ba0abc1b716d1026e04d843101f2069c0ab860f0046033c1238b690c5636242e6886d27ce3bac4868bb6813703e4011809b02ae091c5b48b2102e623ac5de4247818a06da0abc0230632055c52d409b834e008c307803701820a0c25385c3062e026c6548394834f00dc0118ac9144a031455c418d8ff6086207cc0f9031a069a07cc2e9034e03e401b86750182091c3078421006e3cdc399889f252a211c0e3cedb159d069e07c81a70cea030412392e527aa03da0d3c2e9038d049e63981a681f3049c07c420587c6479c8e640f981f23b740e3853303fb07f4315846083fb183c1b141c7806e28840e88a2a81f30ba407c81c71542287c6548ab4838f03e431586750182183c2108f530c9221bc3ed92f926120564966834910d60b941fb8ad0834f0b142178f5f080e1ac207cc2e9006d033e06781df026608148f081c7004a000c07c8b1109ce2d0207cc60f03be069c0fe811f0b9a4a6c1438b87138a03e2143c01911d62e220fec3fb1715069e4698d791a62069c437853912fd071e1b48675019e08148f0839120c6434407681fd0242071c303874919e6143408441fd96722d740fe85cd240614b437e828687230da4067820523c20e441cfc473162d0e4629680f686d34b940674205819e0814012818d040a033c01286750bf2030412392e5127a28da102c2050006033c0ef81330652292c22b88cd12c90ba60258474840b033c093c127031b14cc07b41278c1e1734901889f108e36247128a5081ef189490140cf8c7e03dc0678025031a049c76e820501c24344076812115c22ac43948b0324061ccc29686fd112e4f9443f876d0ebe0e7a093c0f70096033c09385330c1e03043138a1b0049049e0c680cf004a03dc02580c1085e0ba48e68a26819f03dc0c6812723c2012c1b480cf00050da607b812723c2012c0608627031a04cc30783690d7214cc50d8ab886d3478450f84e71455049e0c6860f06d2000c901889f024e2b721b4c18d026603dc1b4811f0bf21ae433a8ab886d3063409980f70c1e0da42fc80e107222ae42738ae88723480c3998897113e3bac4238edb157e3b6c3158447047e19243238241033e14ac2dc80ed027a21841c8863923122ab425783fe87231a0c55843698cea2a9c55c88ed072106368c880f781ee009431e8037004618fc0c682470fbe178c3a083690e6639c20c6c46b006e008c49280f7004a117c102818d042a4ca42388ad311d62b42238c2050b1e0afc0e8889722ba2c0c9238af288bf117c01b83291441117e0e88037031a32a451540f7806e) (ReplayFast.packedGroup 6 0x185c10a841f02fa2e2409985410b7a45b444b889d0ad6156c2408b87124213740b9417d84b605f439885bd0bc239c20becc0d064e1a745f24177964218d40bb8b1122f62cf4288868b168505de20f868b16861cc4309916d024e227426e856b0a7615042de855b090205ce30d894482bf110430b841d24ca15a40af882282b7300c9e48bf082af14ec8d64155813e46b209dc003178245fc5ed41338e6613f204ec099018202742eb86330ae9040605f81008263000c3a082a8825304a400192a48253000c5498a67063e29d2080c00315020f5c54940fd8c720c3a061ce65026235b205bc00301862a02054c0031a11026605480b7013210d48ff40b78152483404c817d086a08cc05f80b6815303f40a781011dba0cc405483ea820302a40808a78823303d41af40a98152053c07e4107866e0f349028f02815302a407e86350bba15d2054c0fd020e046409480a906620264529881b064102a630e80990a2202a40ac8ed5086e0cb43e28b6a825304a476e835c825311041eb93868233041c04c811902521f145cd4129884a02648b6889d0f5a0c0c3e28b8e823304646138edd1e062f3428f8810823306d45418edd065e2f0a083c0fd020e04641eb83e70719046639980fd02322abc2ee92a2823303f4083873301fa1d0476e81190de218d404c845122f618742c3821d224a0a441f393390a9e18240948403080a0ef484f8783063904a68a484f31d05049e317821712a1046630e8bcd015205640938ed4820f177408381192435049e20184050c6a0264228917b0c3a161c10e912505220f9c99c83bd213e153c3c1831d0c1104661f38ef901c903f604c9201013b0204001879b1a120cb476e8a6681031e6c0404099813a053c04c809d01fa48345f08a691dba0cac5d640fd813a053c07e8331023103ce2de80f30f75046607e809d241a0264080cedd130d03f604e920d013229e476e831f14b503ee2de80f390a20ab204ec003013202740df80f914e902de0018a9301e62a7204ec09d0d6e43c4001809d08b618f404c906718224b9c60c874f21ea097c611409d8006026404e80b70d5e43c461140b7800602da07cc00304f502de05b827b01ef000c65d8a9c816f000c60c800306622a0204ec09d013243c40018bc1065e2a0204ec099016e0272079c0030a222a2a05bc00308aa128c05b8923183102de00183251501027604e800304f6295c3fb8a8a813b000c60887f7171902662c38099016e0272061d17f1539027604e80990186031635b80be8187000c35b8a92816f418c0d9845b21a2187431b821d2102344490d80b70c121c7c3b7854e817f000c1aa4099813202f631a88028133026404ec00308ba1e6c684832714e9026e00180f501e6300204cc099029e3b7419c40998006026c5fd86af0132301204dc003013634243cd86af013a02645d440a98a8216f43c5409d80060d24684879b0d5e1d0439980f30232369204dc00315261abc54e80998a8216f414a4081800634245494057800630da025c82509a101062f18db880474b3478592c28033092c09d40138e4e05ea001c0030032008c22c91130026009404d834700960b14219863f0082087c68f80568083006400983470006008c162843308b221dc79792dd203a010418940578f36437c9b08fcc806f347c219826f18e622bc909402588660f8404c81c90676439c84f8278803300dc04e809b0c1e00641a38025208206dc02b895d1db6074443c889b176d015e0018037013a03143078019004a0d1c0db8057021a413405c87f9253207140e580f7022a1ffc43787db1dde24447aa858f0dd21c9c590817707163b4c5de81590185015e0ab832d017d009600c800301c2009408687b4804b006400180e105a20d1c08f809d018a183c01b841f004a015c5888b87037618a476d838b1f5621bc5c486e90fb63bbc76980811ea9015e0f182fa804b2ae45538ae900ae3b6a00cc0370152027401b80030bf2189c18c80250032418c868810f083e3eac1e786e9066229dc99281ca8033027401b8019006e0274062860f00060c640128331083e17e43138fab0dd2192443c882b013a02f42018dd5260e29da012c09d006e00942fc862705a20274062860f006e110473783311472015c18c8648818b000c04e80c512aa03e47ec815681f3027404d80c5068e255482081b7006e110420d895c819f153c99840c59dba02a401b40bf9592078c59040a9866202a205ec2c50bf228e430793d310de1f6c77493be815302741f540378006027404d8037170a18f432a809d013629e42998c130c52040443787db1dde02a459f840d0f523bfc66c86e901761c9c0ac80bd07420de205ec15901361c9c67b88ba8153027404d8c1303a23b745dc4037813a026c315860f006e0d1c5738c130a5a074476d8bb910de03843ed8eef12aa2cfc2fb840d1dfe33643768c1481031c9c3b34037813a026c307862b137a29e429980c50c922ee4436886f0bf23bac43f87db1dde304c11180f502b60fcc11e85910efa06bc0d486ef0dd63b7459f87a919b202fc05e86bd0d9e1f440b8872d0cd6126416b40258662292a00cc3311449000e04e8003064e02740018025013600641a38133170a2b9c2e681eb1825006604e8003004a026c00c8155170a165c53c4019813a000c012809b00320ca45274019806e))))) (q (q (q (ReplayFast.packedGroup 6 0xfd60d9853b20c6434431b845b251618b42c38551010e456c30d817d011610440ff84dd24160fd42888b3087eb107c30982150af106ce30d81b30aa20dde22988870c6e0934923915b0a76022a0d9cef70366456c5f5808715b618dc22d928b07a6172c398817d0cae044c59991ed0e9e17545fc41b3a2b62fac5f0808722b620dc56d4087a0c606cc8688105010e0ddc29d811502850f065fa851117d90ed6398861327b9092685d83f5111108de12482370f3211d412483c1161a18dc11b879908fe2ca468c8749084a0ed423d8c7521762a8a23fc6190ca511ee59583b5049208dc68c87491652184c8ee91531eb10ed61e08b0d04920f641e68aa322f62c8a11bcb25076a0f045868249164a456c11b43c187822a8c05e824888eb4d8c59043fb8f32109a1e0c3fb164a09243cc83c108ea2cac23d85cb22aa2ca223dc3fb164a09243cc8e7488eb0fec59282491a321e640ef82390b0e068c2e28e0303ae0ebc75183d90f0e2c821e0c3fb164a092468c87490f3217542ed8b2b165218bc0d18f2310ae3bbc8b683f307810fee63d8b2b049218d41ed8441270e11e459488230b9e3baca0782490a7628d467f8b268783092450887f70e92076c59143858e661cc45de40b7816e3c5c3578228853f4b9407c81be84fb34ec0e842538cda4b02027c04f00aa36aa0e1c1c303c610c476e828305ca10941cf83370d6e0c2c2228217056e225c8ff8817057e0e520e1c39f05ca0f2c35b830b0342109419b84450e66070c0ac835923563cfc40341c385ca20dc8118350820f1ccc1e58425066e0d6408388070182203c31c921504c506461b28837037d062e2de8346820738d46b481ed1b7504062f188e7081a094a064c1b5062e03fc0df402f804a00bc17d83d705ae040c01782fb07ae0b5c01283c7050e032419683bc819303843654025805e009406482fa804b02040c5810101f206448928025065a0a0a0c8c3270729062e1ff818b01f20da20c5c3ff07a203e41cf40c983c60f5c07c82d680630cec04c8181086a32ec06090e726ee070c1e0829f041100be0ef83fb07b60f6415483c708aa03e423a879b1f920c7c017830f034600c47db87530eae015c0c580a30191062e14883b903821bf470440c9878e46ec12f80c906460702064d1e9056209dc2bd40318f363f2418f85c503be00c42f1833d1a8e1cc476480c911ba10d412f90dd0de21b944488ec681934a6c12340319f920c7c18781a301f215440ef8def1cea028c0188d710ae636b4726804d019100be0ef83fb07b60f6415480f908ea062c123879b25360cf44b489ad0a5218f410f83c7012a09f40c88385005e356c371856688eb0f6c1b444738d1e1cac38687151d9511c6378825e88d707047e2805688c3115412e91e888bf06fc0e0838d090a0e4222bc7491a3110de20e8ff2884f18d44bc400380063fba210c0032641106e0018d4a881b000c98d440780064cb21ffc00325cd0fee001900887f3000c69743f7800634921f5c00318610f3e0018ac4877b000c56a439f80062a2a1cac00314e90e4e0018bb48723000c5c1438d80062b8a1c5c00313650dc6001853486d3000c549436580062fca1b1c00316a10d760018c1086ab000c615435180062a721a5c00317510d1e0018b088687000c617433d800630ea195c00318090c960018bdc8643000c5b2431f800630f218ec00316390c660018b96862f000c5c6430f80062e7a185c00314ad0bee0018afe85d3000c5e042e580062a0216bc00315dd0b360018c22855b000c61242a98006306214dc00316150a560018af6850f000c55942838006299a13dc003179109e60018b7484e7000c5eb425f80062f42125c00317b509260018b2c848f000c5ac423380062d1a118c00316c508a60018a448447000c5af420f800631020fec003185907ae0018a9883c7000c51841d180062cea0e4c003180d071e0018c008383000c5fd41bb80062c120dbc003174906d60018c1e835f135432d84d6821f043c0e54031806238f2084c10f0725039e73f87151cd1022e08286d1043e24fc0e281cb0a9e022c08480e70c121b8442141a98c5e068c2df8a1110721d8466a41a784de10cc797893121cd059e30e8ca4818f000c049833d17a20c8c5fd40ab8c2e107c9328f310b2a3ccc41188250dd61f6c66c81670696205c05580c70f860c9c3cf419d92a608fa0bec61b0f81024e196809282b701bc86940938006024c1eb81a702b62d9479b817d11422eac415926482b7024c0d381a922b645ec1eb819d064e056c30c874483530f5c0d48f37114220ac9328b730c6a06bc3458ba6835f0f5c450882b24ca09cc5c0889d101624ac34e8b9483532cac29d8154834f024c05e817d034e3cdc44e856b0eea14e400183d71e6e2284415926504e62e0c5ba83711751069e001833d165905f67ec893282ef418c3a7882c8127000c0498bbf184a18d40bb8b8b22b60c9c5f341778006309422081770d1630820bbd387064e0f445f3869d181d024e001809317822d1c0bb87c9171905de0018bc104b60c9c608869d037d024e0bb817d0a7618dc8bd83770fda418c86881b3103a024c0d38bbd0a222eda0d3c059028505f629d841f0c6a1fb43a0817d16d22ef4220862f04b61cc48b68327176e4e1c7488897175a0f1c0c6ceeb00cd05f631a87ed0e82) (ReplayFast.packedGroup 6 0x5ea033c0671dce08dc0e6c2e925ca0ef2033c0a9023e46441f2823705d20e4c9948f370496225c3738eeb018218bc03341c381f208dc174827b267a09ca0bdc27919520c720bbc1c3016d041e1198363285e0c72066cfc503f902de0e780b726c608a40bb80b7039e05ec0f5830b073e0b9408380cd03c5041e0b0844f020d03361cf82e5039a0d442a185d3089e18e43c982e50e66185c0e68351079a46ac0ac80cc83d705ec05b8fc882f700b40bb830b045207e417281eb073e32dc3f287db1dde05ea0fcc02d039e02dc0bb830b045250bc1cf92e525c6078a0f5c1cf016e1e1a0e7c0b702ee0c2c1148369004a073c016841d1c7a3bb412d81e307ce0e7a0e7c0b71f920e7c1148369083a05dc1858441004a4bbc9c381eb0c6204bc0af40b7816e1e6a0c6d38706a102de0bb830b045202dc1cf81cf072a07e4172849b031907e605b9109073d063618592e51e6e078c44b83e50319073e0bb830b0452073c1728f3709ae225a0e7c0b7073e0cec1ee842d02ee0c2c1148c670fca0e6a05bc229016e085421581cf05ca1ccc79b8897113a227c8ae880b0f620af415f91e50f520a0c13280bb085e0bc20e7c177061602dc26f8229016e1ea405d869106460a0a0bdccd902b21ea405d842b0c2e3c5c3be8c5b0d1a0a0a05bc22902ee0c2c1ca80b70452078c6d781f8816f10ac1ca8445042a02dc0bd82e5066e0f343998f37112e227444f881710161ec41ab87a904ca02ec16c88ab050505ee8fa8394816f10bc216828305ca02dc19b83cd0e662274450881f10160ff20bbc1cf02ee00949044177839e0da4116839f045205dc20e802507da078c831819f19420d4400f88250fb610f42ca8cd90e4e0564265817a82ef073c116822907e250c41b4839f05ca007c411880f02ee00b2116c22907ce0f7c0f181f9a5ca0b920e7c1cf07d223fc0e7c229045a078c172842302c20f6430b8f370e6622748d587d710161eb4831839f06b6067c0e78265005a17143bb81f90daa01e41f182ba845b418c0cf863d1dfa0e7c63a802d045a4a4c172422d88561d3c1e68f370e66225c44e880f10161eb41ce93370ee20a04132822c89bf1f6426bceeb07350d160ac834489a73f1411144d18c62088a262c41f0852097a24dc63103d51246831806b21a1106620c82a9083a08ca20cc4190846091a1dcc365079a06fa1cdcfc503d5081e7ae820686f709e435b8236862b0c5c35b8232851f077c112816109e906062228217102e0af498c40cb830210d48fb837b0736082406580d7081201c4494411188b2097418a405980b21b2a087c44f076d0436086810f248e419c060820501521e1c834822903c60b943a483d90b8a1472087c0bf02220434923847703d608a48339063021e418c0cf81e30c2e0da420e80c1070e0bf401290df19421d241dc83af0b8a0d4470b8e2d03ee4f7424d86bf0e5e0a3c24888311c5512fe2298cbd049a071442e44bb8e6216f48f6403187c200c2258c70d0a0d025604a9132895f37840f08db4895b1bc417444ab832e1d042108dbe894f239c2f18dfe89334b941e74497912615340ea43798e7223420b2c37902ca2cfa0c8c38d03220caa226c16305990206040841380123f6400981b283970c9c0e8412187be46fa082c5391131025e0b0890a8027028c0b640098012126404b844d1dc6129c31e928b20c61adc10f842b020a10bc7ba8f45024208641e38941082a0af40e582d7055a0d742e2874f217647b400982cc8397418c0cf842b042a3cdc44b889d22ba1f5c1f582950b8a05840fc807902db14e48d64105889a3b8c13d82e9066e3cdc399889d10160f341038f1923620ef40ac841304950026868810520c600240e54097894e1adc04b8323046d025e35b844d1dc608cc1119063033e10bc7ba8f450242473414383c706420d8c31685c5092d0026004809702d9129e25586d51fb2113477181bf094e491c83391cd03920e3421785c5117e0e4a255cfd90d6e0744868810520c618f42268ee3037e1ccc2539067127e072c1f1838d012a0aec0b083d926be01146e444a79fb212641c9844d085e11941e383650d6e074419b8f1902c23d0c1c644999fb21adc19181d106ca3c5c24c889d066e202c39983cd126e3c64103832b02b2104c1c644a38dd24faa24cd2511fb20c8c0df41738a7605ca24bc74f1115125629d83a889272bf41938ae0890737a46b481e11b7512066f581e11b7911fe0f98de481ff03fc7cb895888f7186c97091c2822f150c319845b0fea221c9458c9d022d0dde30d837688eb150c2a5819888db1e647e44167886a45240b390d10712418a0d9c1b304be0fd6193839287830e3419183bc83670c8c19681c080f7015403d41138f323bda045cef70f32021e089915b010e022c0be8bf6810f044c043915b0c6e410c56f408b811605f631b80ea8117044c0d9915b18062ff4831819f21a203b431b845b2516186c29d817d0b72022c20f83db03fe2fbc905843d0e9e2cdc268846d1e66208c385870f255106ce30d853b0069044e1e081b30a7a044c0d7c61b0069044e31b845b2516418c043915b15c21b441ed85cb076a1eec3988749113a227c83480a30ad61eb43d8877723aa1b5459c81af0c3a044c24084ad17cd0f060d9808722b60fd456e85ff07821eec3988be3113a0b842b582851669)) (q (ReplayFast.packedGroup 6 0xce01981be81df0ca407740818472157419783310102464463a929306f60a7c17483ef23fe100c983827b066e1d3c39983cd1e324c3c8f6429f823e030214ec84b06e10a2e05f80248513045c38e823684eb38dc6b581e71bd503ee0b180fa84b3358c71881e91bbd0906316910082d3400443587411b7d055e03b8314815b1d046b64089815a2e6c0448b7122de0d2a044c089065e294a056c0890662294a044c08916e20d2c0568799065a2e6a056c427069502261a5916f1736466c58c808917123cdc97288a1158220ac04f809304ea023c35a8b92811302242c28b9a81130d2c29d832d16e201b407081571e5e04fc04487fc801f18bc2208217083e45ac07d8127112e227c0b48eeb04b21ec465a82410f5202b4007910a81f703ec8b6428388d60c3a140c25f04f60c9413c8501046d09f62158429046d09d62eb809284d323843ca413ba3220ba479b813b0d5e08da0c6cf9f0319098e29d847a81ff18c407f41a787da069a094c1290b390926204824881271174049410982123b6200ccc510031021e0438412830b00440c241138226104a045c08b0825035630b80d484930ec41cc40a18a72028211dc317079e339418e422d85520d5419e93c9048d08ae30986170461026e04d81be845310ac1828f16800f001c00b8194844302a4012421580d6488a103c3cf063a09e478b889d1016227c3d882071dc60c5a103c61704f210a439983d902c208ac16f835a840314e429b802483f30b14217844b082907ae48f828883cb1b4c03a86331ef1074e2408d6a831f074c0c741e38e2a399200bc017002204720e9c715096906ae0d58e610e2a39da0d5c7110e26397a0c7c9191cbd06367b99099062505de0d8831e82cb1034255407780ee02fc19480f9229e06fa03bc0bf031a10bc0b2843b01f2077c1ae844508860c5c0df821f0c7a0b14041918b00ee4a6c16684671ea2187c30488a309ca00849998721095206ac28b839882cb03e40b280f902ee0c5c10f80bf044a0bf40c682d1085e0b140548f4b1022019c31e808306ba0cd494d82b3059a0ab414e8fa8831b03e465482e882ef03e40da80bf01f233fc3f28ca905d210bc7a58165865206fa094c1df02c903de0b08163177902de46388c8806303e4012c0f702ee00c40bb802507be03da012c1d3004a0da40bb80b702520c2c2208cbb031904a605b8177086a03dc19d818f21ce074c13781e503c6318409441e584ea05da0f1c17701ee02dc21a81d30a4604a20c7c1e3016e05dc0c783510b96056407b845503a600941b487bb076a22743a487d725224442018c031016d03de0bb80b701ee074c1b4839f087a00949c341d382ee0fa408780b68293172c0a4417782ee3b7405b4177850605dc196836882ef05dc1f180b71ffa05da0e4c435120d071e30f861708561f6c777891d0456316c3018956833b24248724191865a208c4128eeb0c6211040ce8cc483070f7c1be417b82f60a1c16b816b068d05ee210844d046505763cc915882930f4c39882490ee500de1628433006d04c609883ab029205ec151815c82f718e40388fbd03ca054c0e9415d82f601c40a4818304d20ea40ae4183875604c431c82a522763eec2d584d882f705240988639075605ec2278d170cc6060c10f865521a205dc89d8309015233cc23192d083070eac2278d1700e23e440e98221030644ec18488630f29060e0a0856d02ed05ee0a483ab07e105260988639054a0eac038820102920fbc1f684d90b563eec89d8141013a057482587410ec505760a0856d016d052696a8f9282633dcc15282a309b103c622c91d881370d24019809b01e2117c0e481fb026103c60788131806607041fb836501360e3497281d107ae1ccc212921d079220942f5880905b619f446f839281e3491c01981c101360e3497281d10e6607242ff832b026204b4078413186ca0fdc19b855f102a0aca04dc03303820f5c39983490292026c8fd889d11421eb4415815d026250c4833873703920d94181832a826305241a4803303820f5c399809b23f62284415815d112e203c04f839102f60724781836507ce060c3cd813082f700cc0e081490136000c1c882170e6647ec44e880b112e0f5c212817b07260ff440b8335066e16341b2417b82920d2401981c107ae1ccc04d91fb114220ac76e815d83820744049926528620e420a4c03301e302fc1ca409b8c2e026c0e840ef865e0e4a019c0ef00664b948f081d0806703c41b2844f08ba1ccc0a486b7072250bc0e48639006505260e88617040d03c60bd80ef83d60e3204dc61318a20caa019c39501f206fc3998425053e074410e81df07160d940c88445034250bc31081490a86182426e80331eb2179411f80a7038e026c3f487490a621ebc94687968067068419b844507b2225c44e8eeb101e202c11d8263072e4cdc1ac80f101de1d34145803302ba17ba0f5c44f23220fbc1db83930de207ac13e80b683d70fbc22783b703a246441c98f17113a202c44b880f0c2e00247718391037e1ccc0f5836507723c0c19b91ab126e07240ac832b0ba60cfa0f5c44f1dc606fc1f7846508060edc0e8919107263c5c44e856b192207243ba832b232206f20bdc17f25ca0742033c0a900ce05ec0f5820503a107ae05481eb25ca08140df41eb840a0e320e7c31709320c720bdd19120ce) (q (ReplayFast.packedGroup 6 0x1adc18480410326419c08c80770c7a4a7c83183d9004a00c40e38076821b031435b863d021a4a7a062c041011a04b4111404188260094062906700fa419c20980310d6e065c0bd9247031601020e8c1d105e508ee03784d48317239c0c5876c84670fe49774231867a0d5418f874f097500ee3cc9166803314ec06f876500321c5c90581430802324c01d82ea844703140124107820e002a0e8c61b2151072e28182d4838310048b841ad805249eca0041a78e0e398a075c32d03220b4413e8b570c6a3c5c44f87b103222d5c40180eb15fa439461c419181be04120c2c327011505d631b8453110e098412640f7979a2b3407d8bce818f09a43c940a181ee08da036c78700d9016603e80bf004a002c1f380a1035a061414b8058814301f405f8025014207ec049408d8516028403e80c703f6023404940c780fa028406380e103f6069c04940c781420fd419680a1851605d4154807d001607ec06381fb063e3cdc44e856b0eea0cf422a809f05220f9c92c80b926720ac405082e282eb01f4046807d038205d4191825e82eb03840d3407d851600bc0ba807d0016047c7ec81cf0f360afc1488e2904ae064417d92e5055106460c8926482eb00bc0ba41a184f231ec19241758f360f7c71e407d80fa104c14f8024820f058403b407d80da002c0fd807d061e000c11d407d8c2e01f4193809a80fb0bec0e082a91e4a0c7a036c00b030606ca005c07d048e041c11b81a1083e088c11f831d02ea01b40e8800b1f8a3bac411802f24c5002e0058175020e08dc16581a682eb01f40d0800b047e0c7411981fb0461002e03e879b00fa091c0e5807d048e068420f8363044608fc18e8631025e0a1c083823702ea024c22c92110dfe0b2c99f800a85a705d404942cb8342041c0708236847f104c0d0c1a1004908c61a4807d048e0c840498485050d068603e8331048d041e03e832d048d01f61a3836300fa0094083823704fa0b6c0e88fd9063a0b4c11991f5050e068411f88970de208c211fc4451dd6134411f4231a3a61dec3bf82310e4e17942f38fc70fce3d9c16592c306410b4e1a38363066e01f401282db03a23f6418e844b020e09f411b83cd05a60a1c0c08897056d0b4e1a3836300fa0094083827d05b607447ec831d079a0cdc1a48445080e08dc15b889707de0b4c40b42db868e0d8c2c28233066e041c11b844305b6101c18e92490fca134a16dc07d0491041e03e802508260d1c1b19191050e0f4c217807d004a0c74227810703a20b140368233066e1ccc19f93190f09041e1a39191050e0b6c18e836307a601f4012810704660cdc2128733060e201c44b93370ef60994251410787d2472203ec0f90466047c185831506964644212834706c60cdc14383cb058a0c742259319112e201c2178465020e3d6439983210bca4cdc31c8781014e01f41328749042a4074455434b843e0c2c225811f062a10bc8c880830c7a1194126928b008a08621a3c347229e07421a3c44907c60c8c7a28236867f1ba407082f6862b0cbc11b43098612002401283e30616043494e430b86520742184c00904410c162f2919886070cbc13c42e5804a03e40e740cd88260b6c06682e525360222172c41305b6077c475841a819b068420982db019a058c1a1815903be4b3420d40cd8342104c16d80cd25ca0d72066c90b0de209ec37480e119b21f647758f3b019a0d9216dc36303420c72166c07704650afe0dd822325ca06d20a6c74102f6065c2068dc8808b18f422d804521020a2c6d7823905160094a18825102ae01148689063071203149668164808b50c401280c50c7a116c10f803105363ea47ef9431004a031431e845b043e0a2c0228fa91dc60a6a022c4e32862009422d8ee3109a123492380c50472087c14d92c3259a17440a6804503f222446c188eb06f50a6e3a0817b032e10346df428f8da2158c23b425188b6104c01280bf01fe1adc143825103260a541368ee305ad09b630b8733079a23c48d542518826009405f86b701fe116c92382951dc60d1c39882870c2e0b5c0bd91ca8493104c01241198cba03fe124829502320ef414d80ff0de20c8c1c69063079e0acc01291e1050e316c44b880f1e0636bc16b424982320ef48a78323071902a610280a882330b4414d81bb0c5a03fc16680250062046412483cf051e0afa124c44f0d6e18f4128810d0491046614a874f004a10bc16b8733066e0f3408c83cf043e1adc143826d23da3c6412483470b7205649918082859b06ec14d91e108260a1c1e78ee7052a106c16682d71e6e0b668558f02859b104c1e780e100da0e344ac87e51dde156462d42bf9dba0a1a147c22505ae019e147806681ff197407f81ba851f4bf488a424f8a7602140a040ff851e03fc166821f0c7a0afc0fc8151049e19840ec42cd851e09260128329071903fe0128531033e0f3c124838d12b21bf407f87e50bd23bbc7ac803105ad092601284bd03ae0bf412482bf05a224544398066857f0094159c32f07790a3e209853903ae453c042838d0646502c1de41eb923e07ac56d41c7a57a0a3a0e1c91b14520cbc56640ef838e1f92040c0bf232202040778329065e112c13c83ef1e820edc03383ef076e46440e142a3862e32dc1ae41bf81320302056c40d015902062ae8081037e464414fc331065207020dfc08101dd) (ReplayFast.packedGroup 6 0x3e940b8816f190210ac196830f063e015c270812681a3317c40c8382819302cc0d940c78db602cc05f81b2818b00c41968280817f1e6c06140b38012009410081548007002401280a3000502b637882df227102061de808104bd01de018828104be0f4413d4003800601dc053c0090123478401240778006024405380ad23220f8c1f4829b0556002c01880b3039e315497287e506ba032403b40b3a32203fc14a826d05ad02b600580a906460fa41f781cc81530fa404d4003814e06cc04880a7078e00c405486e9015a002c62d88971dd60a0c01880031e6502b634d82ab015902a6004802505564faa053c0910012009405982ab014e0bd40e082c524260c4c21781350151029e04880b30012009405f80a70f3636bc1f782e9077a4b948f0800a818711641b040a78012009429c80a6817f02cc3788e870012009437886db012211643cd84630db2044405f9333016902fe36d8091001200943cd86d9022236bc20780bf0a9218e43a887250a261d0488f85d1028212cc2d640bf812202cc3cd83ef229e00c420d81d71bd102ce34d8009004a004c061409181221a6c05980bf0187094c06140bf8012009415880bf0121030e40c81108167002401282b1012202cc05fc2ed020902ce0d98009004a0ac4048858506ce0412056c009004a4f8c164830081230ac400480250122038410081428123002401280910a721614054c79b014f3a1c3898e68812b1e6c0178e3c81231a7c004802504fe080404a4083a59e1e42040c0310341007e00f8efe80cf0024012832d04f608bc169405d801225240124045806209e4097827a80630924004c00901020acc0408009017e06ec02283cf0c6200c41a482d100ba0a5476e8067050d01760228081001200c43998425079e06ec95f81870fca0564777912b1e6e0a1a022c08100120942018c0f90012020416b4009817e047c0188107008a03e4166805d065e0ca400581df05ca00cc10f800900e6029c0fc882905ce0544831405d80ba03e408f822106520814019405d83be00c408f82390442011406081a301f20b34083800b03ae32e46d880731bbe0cbc1948463014e00cc04182c508ce2192018c0f9023e0114060803102fe0174317832f0d6e077c20d81d71aba10c408080730c4240a49f790c302b202440fa80d1088a09ea02ec04503be1adc0bf841b01f2047c060815706320f2c2e2874f111618b40db4045808a01740ef811f05ca3b741814045823e0112053c27b0c2e473a02ec0bf01f20174194803280bb02a40ef80f900ba002c16688eb02c9017631181df01f202fc22783b7006210c410e8639046a3b5401f84750c1213cc02e840d0e8202b474182af0e2239ea02ec0f9023e08840ef8239017e10c422783b71daa08d401f84750c72087430480b3065200cc197902900ba0a4c053878309da030c10a8834814f01cc28989970e92029c13d40c38c7202f63c1885a814f0ba42128337014e0604182403182fe053c35b80311dba03e4092811f01820cbc174827b06be09e2039c3d907a60d72018c11f029e00c403985d1017a053c03c840d0e820d3a05ec14f010210c442f814f01f2438408f86b7017a3f6c0cc40bd8ba201ce0bf814f00f210c435b8edd1eca438442f80e301863e3c0388073018a11d405e9221056a16a41c740c5829e03e2061c10f07d2038c218885f21c23d940a786b701a602f43a0805d094a11f43a040bd88ea01e408f80bd069e3f6c0cc848709f2030a05ed2c30819026603c825903ce11fa047c29d093d012e2ec80a5011d00ee18b816b0111007e7a68226801f003c016803b14be012c510809d046e107c04c8a6322da4ca44508a5b10561a1c00f8a5c813300ec52f804b1442027420f8237001e00b401286e714ba1c743d1404b813200ec52f800f005a0f6c05e8543004a173c20f804b148e11e44118eeb14c240543188a5d0ad213340cf80fc8097009408b8193051208dc0258a5c817b107c1ed8a6322da2284415898b093a498c52e8a5b077e291a04cc00f005a009404c915514c5026601d8a5f083e003c016916d114220ac04c8a21013a08dc7e48a5d07a24994a188a4681330f6c85d8749004a3f2489a8a5d087619a201dc00f005a00ec5318099148e009405e846d14b902f63098025029e08dc13e8943144211a41058a5a8133009435b924718ea09f452e8a2107a6115c85d403b804a003c2b0802c801f003c52f803b14c6026452d8025029e11a411b8a2104fa03ea01dc00f14be026452d842d0b0e009431a844f0f323f0401d821f18f2447c063403b801e297c012809914b611a45108619085a291c0d18d190f324f6c01d90851bdd003e012845d018a296c20f80bd148e18bc63d8441025a288452e809d07c208dc00780d514c63bfc2ee81890e4e15fc8de88db0a8a09dc2308338817b031452d80bd083e00940b38237144203ec0868a62817b02f4012412d8e9e0f4422e825b0c5e08dc04e8a21126a04ba062c099018a027451085ff14c60094086c6352085031601286350132297c11b80c51e6e297444b825b101e291c429845b24690266012810d1442026411b8f37113a15ac3ba815d14c504361ec85c50e6600940a78d190f8e08da062c237018a4b9451040c5804a45ec523844125dd01de2228cc0808318c40af4009818a0f8c004810d004a)))) (q (q (ReplayFast.packedGroup 6 0x1ec40118017006203a415182ac8007000c6f3870b1bd5008e00a8009004a0384797840b1dc60054004802501c23cbc99f8023002a005c0ef8003006200243cd894d0836075c70282010e2a37f2011c0150012009446e808c803f000c6f340158082008c019914f0896007c005802f00b6005c0ef827d18b6242c94d889702b23bac02282bf03fa083c21683d303023f1c1f4833504064ab41bf801506f101160198023001200948a7801f001600bc62d88971dd644e405d801700820334318823d01da1ed2020c01f0066005c005802f03be00c40e7890b2536056404483e9008100ce0018009004a1e6c29c80e6803f002401291e10012009406f8623004602e4018801f061e015c318825f002e1ed4076810b03920aa415b88971dd63f1c644835503f60c7a017c01f0012009401791e108e100be3788017006209e47cd800b00460024012801f04be453c13d846f04963f1c3f28eef1dfe1c9c066844527c2056437487db059e1ea2011c033002e008c378802f00164a6c195890b02b206cc05480418006002401282010146122496682b900773dcc26a40338646008a017c0a70365008e1c98273003e097c01882790012005c0128fc50fca47843ed8eef001609f43d48c5b1dfe336487280bb0dd21c9c0ac83a10495007e22e801700620cb413c84c5003e3e6c022401f865a117400b81df03f6020200bc017003e00244aa8024803f008c1de801f065a0bea011c0170012048c012401f8012024400bc03b003e16140188017079e008c0178447006500ee00b801f0b0a0b5c1e383cd23920a541de914f064600ca017c01f002e16140118033005e0a547738017078100be00480170016007c2c282d71e6e227440588970e6610ac0188407004a0cdc8ae91e504520af413283bd085e22b2011c017003e03fc005858505ae3cdc44e880b0856453c14a829b066e008a00fc031002e0f3c005800305f600bc3cd844100ca3cca00bc01720a2005c00f8009004a4644001809f07de47fc15d84050092112c0018009004a051c100818d09a9007e00b8009004a000c019801f013e0fbc15d8265089e119420b8323232209ec174813b066e1ccc1e691ea803f005c0258033001600c48c8832304f20c94174813b112e2274775856b0eea092c00f819f12b209ca00fc009004a177c4a34017811a007c004800b0062101c0d9801707fe00ec05f804107f20cb413c80ab05d101060058355055208b430b85d30a860d148e7403b802e002c0188009004a024c03b830f06aa0aa418f82d91e2d005e0d98017017e000c0048025013e0fb46574017802e002c0628d0b0461005e00480250f3606cc005800300620f1c04f8caf0186005c03b83d11e2e0c3c02b831f112e111431881b11dd6090c076805c803f023401d801f00620fe4005804125de06d2020c00b00620fe41ff82d1008208cc18b40418062101c005800901564e1c020401f80760ffc20c879b0062101c005830f06aa0aa400f822d0c2e11143998f37066e473c44b889d102e0564407880b057a3c0c8f2831f04ca18e42e982f505e210043c987950eaa1d4483a825d0372123a01dc009004a000c17c401f80120384012401780ce0d52001c003054a0a84018801f002e01640eb841b009e00ec08c80731be20a9c6af80290012113c1db800b0d8e1174056806d0fe21fcc40283c3066601fc17e804d1f2501b6a00809704cd0166001803b009e007c15280170062113c1db829b0ba2150c400829300b23e3c96640598db600ec2278003002e013c15283b7053618e442d90312585013e2c2803b80060a9400b8094803f007c884801f00060a4400480250f3601b446e81b2803f000c148801f03663b7402c801f9dce000c148809b02fe002c22480170062081c223803b003e174408c804f02c212b415687e318b5013e48591050e6612b200fc003099212dc26182a1054e005c0cb817b081a1d046ac8dcf1ba2372c00f8dc500aa0e8a01dc003054e0a9400b803b029a065c0bd840d0e8235646e981f3078100ee005800912d6009200bc00300760a4401d8003052e00c40048025020a252400b811480770024012813700f6000c0048025009e113c7a082a5124646440de8009004a051c004840d0176067c0058031004a25240768eff003e225c44e803b1dd615ac1018243088a0fac1a1877506b901ee001804f001200942278923054a3d0415382090422056426485df0286103405d801f801608ac00f404f80060a9c0ef80310012009405986db054a0a8406380c9052603443cd804f1ee635cc6f98e951d2e07740a2814b1b8e009c03d87b90fa60ffc1a480cb070205c403b85510de21cf440c8e98809f02cc06380d10192116400186db054e077c0048f73009e35846fc8055035a020c70340d180620344196830f02ee0d52068c03104f209ec0d88324809f000c1538009004a013c0688d7b0e2614e46bb40d18192116406386db0166020a027c003018e03247b98459054a1b6c05981df0012013c7508055035a020c753404f8062000c0648293018e07740a5814508b21b6c05981df0012013c02a80d3035a3764041cc5f01061bda027c003018e03247b982a501660a9c0ef80d1009e0c4475b870d1d66132410940d1800600240d680d11d69034e1a6802904aa077c018800900aa01ec1d687b90fa6) (q (ReplayFast.packedGroup 6 0x50c1c48048802f00c400b80c703ce38ba013d12920d5005e03c8031002e4f44013802905561362014c07900ae03140188db706de00a200bc0c7006207a472e80790062005c0a140ad9fea046c35f828c802f078405580311b6e015408f807f0f723e9401880ad002e14141b38e4105ba3832056c03106920dcc1b78e0d0c0a09ac34c86971d7e130c75740ab8062393a054c7130e1a3a02050c0510231026e011868880c7018c11d408b80461822041c65f050902061888c7080bb18bc07a93171f7e1fa42f891b880a7008c041405180a2014c00f915680a700340384051801a02a2023c1910181010e011807c8083013c00b800d09e201040eb83df05720a440554041806201040568141048a104201fc089016a293a01ed3871481009604d81be803b010c0239070802f028c00b801d00621c4c6b2401d808a000400b805700620094014801d05561c4c024401d804a00c40a0803d003a135201ec04f0062056c23940298062050c06f8196804b00c40a08143002e013c022811f004a00fc01e87130e223834014805100aa37ec25b8df6804b01140008017009e01740188141023e1c4c38880251c1a069c72f8029054a056c02980551c3101760188141023e1c4c70681a70052056c02a8dcc805300a4a0087ef10b101266db802583da38ba00ec16d0091006e08f84b7017d005e00b804500ae06440cb40178186028c01881430036009402b87410146338c027804500620504081848301620fc49a3806b043200741d38081092e054c743801700ba18243cb86e321a6210c83d84d48037036406b80a3009e011404581130035022e02b87410146013c02280a11bae22ec193808b0037006c24140c3808a0002050c129065a028205fce5302b202fc06182ab0205030e00082ab008a084a05fc0c3017e031e00080c5808a005205fc7b91eda02fc2618e4506a6383a061c055004e01fa05fc159129d02f65248a6d14e211042c540b98a622e6205aca4d016710f433440038cce000a056c1750005006600c80028157093c00140a9a7b6000a053c6dd0005027e0cd8002813704ac001409785c2000a04ac1af0005024e1d48002812305f4001408f82ce000a046c109000502160b980028107200c00140818586000a03ec575000500d601a800280f73bdc00140778ae2000a03ad16f000501ce0ed800280e3423c001406fa172000a036d04b000501a6821800280cf40dc0014065a042000a02fc74700050176328800280b3173c00140578bb6000a027c5d5000501162f08002808318dc00140338f32000a018c53b000500be29b8002803f196c00140178cae000a009c61d0005003630d80028003000c36e8119000203ac0098ad28003000c24a8003000214ec0738003000214ec0c7802f0dba013402080170f0600342c98045000614ec000818f0dba01340208783001a1aec00f82ef1a4e0184018875d03c500c600180010a76063c2ed80330dba0134020811f1cbe023c28c8031010a367a019c377000500be001853b0002063c36e804d0082005c30d802312f21e243c1800d0b2601140eb841109e6041200bc0030dba0464000853b031e00bc019802312f21e0c006804d0082164c02281d71fb2005c082404d8972012e0ad81408067000c017853b00021b7408c817501ce00c400b81d0805f0004051802e8063000c000853b031e1b7405a801121a60d042289017003e186c3288783078a054c30480a3020a13c426a401f8006000429d861b003e17547b98031006619440c790170d9a1e0c0068041009605d40268593008a01c40ea815324aa41ca026c1190522124a025c0030a76000400f85d51ee600cc020818f0f06003436690170ca2046430d84c120ea04fc05a80e109e618240a980450b2603ac56940459bc61c546f340419ca21c5472740338006000429d80e680630004001853b031e44ec4a440238c6a000a010c0f10005007e0518003000214ec26d84d9091a122c0f286d31ee601d463b801f004220f42a4831120f61ed2010c0030a76186c17f80210dc6072c287401f80063dcc0f280010a76186c239850509de04f444a81f1099a3dc2000c003092a000c011853b023e133c2ed84c3003e03840198e631aca390425885b5000200ac73280310f7100ce38687131c8e35ac740802b000216d43dc8e8900633db402f4023803e000c29d85d50232133c0a0800301c2037c06d80310dfe116431a81f1061a0c4401189788063000c36e801f0232005a017c0030a76050c0a084d92386136c03786330a0a434c239402587f6000a011c78310864ccc2a6843906ea0db4158401f800614ec0a184cf098e098a00bc0e103d5005624a8002801701a48694009829e000e004801703be000c03e8015085e47340014009800605fc0018023002e077c3cd81fb00121d0420685e311ce3b22004c009004a4da400a40038046005c0ef807300060fc49044003802a113c7a2844f003e005400b81df0046002401280a705360334001800b0dd2038400a842f006200240128f5f05ee0bd416381388017008c00b81df0062002c0e78c5b1216225c0b08eeb06ba3f1c31882be800718e400a9025017a000a00fc023002a005c0ef80310012009420d81d7003e03741db913f26d245f420684a6803f00c400b81df03ae106c00f800b0e22316c44b889f1dd6) (ReplayFast.packedGroup 6 0x6940084005803a0014053800125360094044845b007a17149728c15043e003413781830052309c1e981a50e9e07dc8f681590e4e4234024803a800b0094015801d25362f32000c005002e001c0ef8027047200bc0538d9b007a0004a214007803a014c00c800b0012001411280070472005c012802f0086029c00a8cdb007216e401e8f1500aa007a005c005002e00bc73440098016002400e80531556006605380a08017029c01e81df000a17140d1800b002e007a005c0050346009c0ef82391bde00046d44009803200d402380090b8a068c022805b0016007e002802704720164000801e80b7005c0024045806a011c00280090346171400c823903ae37bc00b8058801300640048044803f367400f8d9a80b3379400f8de280ab068c0d8801d15e1011676e804a806b004c0178034801700147e480730136011c3a486f90b8a002a002c045000a01440048045003a00845e54051804208da022c0051dba01145568051003a2d4a022c0051dba01d45a98c7b014e00f2002c04300620114016804f007a015c0188005086e30ca016c01d15f1001e5558acd000e00b2005c05d0015013605c800a8003000425e404b8002070a011c023097d01260008fde807300e400540418002334201fc001257900f600080c08077008c1b5402d9a76002a015cca90015009e07a800a80430cbc005401d8662002a00bc5310017008c005807c801f0004011845b008a324c68880030922418c92381c5011a0a3c0728021003a009c271867300cd002e02b8001002e00b40078edd001601140158a1d145a474405981590242289a005c001008a002a015c001002e0f6c015802d001e3b7410f803b007a10fc0148a3680770004016800f002e0f6c94d80010c2e060c543843d284e0ecc7998f31104a1c9c37480bb0fb65054653402d865a005a015c001002e00ac196800e8057000400b845d005600b401d8057011200fc94d849d14663134525403b805a005c0008c7b009e0302016c001002e00ac0228a1f088200b402b8a2c805b0004022845d270e0f1c14c80b680570004022802b064e288a015c00108ba00ac63d80c100b20c9c05e402b80020c9c5244017814e008c03e8001004600b400b8031001a0114514803b151a015c54787310c2617fc0158a79147a0cec1ef821d012e10d4527905b042e05640bc80cf048100ee00b80310002008c338867f013e007c3a9820d0cf20114514802d0e0616dc53c85ff00be2a3a00bc017006300340178070802f0004053802d15061d3c00b8a29034a00440198a8e804b015c018401187a6004200bc001001a005c527802f0035005e0178001150611140228025147a005c01687f7036232d40778a8e802f00040128a3d15061114052806d151e086c8b58a8d0c620fb400b40378046087c2cf84108067008c0344031805e1a0a015c42b01f500a622c8036804f00bc18d4021805e220200dc04500c9006600080510139005e0228270802b065c0948741117636fa008c14907e642ea005c19702d1001e3788acc800b18bc0d185c502c618540d483f301064ff43b0819c800300140008031014635943868d6a800b029c00d80050146013401881430a0a1352002c0310016012a000c0a70036008401880790282012408590e3000a004401486c5002e1a6c0a184f30dd2016c062811f0002005402b8505006600ac0038023008219fc2a78609002615540ca84ae800f0084018807902821b1400d80490216438c0a180150a0a00cc0158057018a000401d8029003239540e98deb1c46001c01381a5008d013601881430a0a1a6c27986df0081012600d803100f2050400c814301620474282801b0076008434d80490cfe19dc0884049804200c403c801b0d36050c2798041810a1bda010c03100f2050c00d80210a0a136a010c03100f2050400c81430162006c2828063023a013c26a804d1ef6008201dc03100f2050c00d80410092013c282803a809300c426c80951ee5010601480c500020104152809880830314000801b006201e40a18141016200640408029023e141425b82a5002e00cc13a802b0aaa37840f38e2c805301e400d8015001a00c40a184f3018a05040358019009e07540a986e900b6022a00dc029003601043898e6c80530124063802903d201043898de88053028c01480408093028c01880c70036050c0a08389129e1c4c020c0310146050c0a0801b1cba359406381e903de378c1c48db6803700c40d584b7002e006c0544033802e1c34723401b899e12dc00b801b00531c4c6b4401b8062133c0a081430162006404084b7002e1c4c01884cf0286050426184b70186047c7228e211ca6006c01580611b7601fc1c487b7015a37a200cc07b014e006404880c500660614043810501c209f419180f7046d005e00b80a30062359200bc0ab018a00c403c80290092050c00b805509aa14140204055809e0a94155803100f2050c0a08e1b0d7e095c03580bb01da0154062811f27a201fc01387b90f6e0e1c08d8ff503b231fc250849f028a18b41d284e1058202bc42486d70a49005e00b80311bc5012600b80311bc600a4018807909b202ac024800d018a00c4032803503ad01260188131070e0ebc02482ab27a10126018811f004e3a7467e8e9e804f015408f80268053031400080170062378c03c80310282))) (q (ReplayFast.packedGroup 3 0x14c55e4003806200cc000800301120014003800b1622127458a400b803a0004001800702661d0404485cb170a17fc023802f009e013475c40078002000c0028007003a2c52003cedd0002000c0028007046e0cb458a4007a1de056400380a7008d001e0008003011203cc0108b6c8007001c009800303be002c295806f009e116c831808f0922003c1dd83f103fe00dc83884f3002a133c71a874100221c3c75240158e8238e408180118de20e12005c00703be01dc017808f001e22f2003c003000a0142001c01d014e000c0028b55007a001c2ff8b3f0013114c8678433043e3c5401f8022800f00145aa8b490e9e) (q (ReplayFast.packedGroup 1 0x5c0498057009e116c83190d10922001c3a083d51cc9001e000800d003600240ec911300810016000800d003600c4001802c800300c40018001003a) (ReplayFast.packedGroup 0 0xbc01880030002003400d804b0002000c006801b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35231 : (runProg 6 (evenMask 217) (s35231,get4 s35231 0) p35231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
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
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h64 h80 h84 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s35231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z599,Z4536,Z599,Z599⟩,⟨(R u93 Z1484 93),(R Z5561 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z7381,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3827,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z936,Z4833,Z936,Z936⟩,⟨Z1712,Z6086,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z321,Z4095,Z321,Z321⟩,⟨(R u24 Z1154 24),(R Z5029 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u102 Z1967 102),Z6410,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u127 Z2831 127)⟩,⟨⟨Z497,Z4320,Z497,Z497⟩,⟨Z1357,Z5229,Z1357,Z1357⟩,⟨Z2186,Z6907,Z2186,Z2186⟩,(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4736,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5632,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3879,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1019 84),Z4904,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1789 u36 36),Z6158,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2553 113),(R Z7704 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,Z4139,Z354,Z354⟩,⟨(R u24 Z1204 24),Z5089,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1999,Z6538,Z1999,Z1999⟩,(R u113 Z2934 113)⟩,⟨⟨Z518,Z4352,Z518,Z518⟩,⟨Z1388,(R Z5285 u103 103),Z1388,Z1388⟩,⟨Z2222,(R (R Z7077 u16 16) u80 80),Z2222,Z2222⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z748 u16 16),Z4761,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5818 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2446,(R (R Z7445 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z261,Z3999,Z261,Z261⟩,⟨(R u29 Z1056 29),Z4930,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u100 Z1857 100),Z6262,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2602 113),Z7808,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4170,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R Z5119 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z6622,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z547,Z4427,Z547,Z547⟩,⟨Z1410,Z5438,Z1410,Z1410⟩,⟨(R u60 Z2248 60),(R (R Z7200 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3370⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4805 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,Z6014,Z1639,Z1639⟩,⟨(R Z2485 u80 80),(R (R Z7463 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u102 Z289 102),Z4054,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1108 24),Z4973,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z1886 45),(R (R Z6326 u16 16) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u113 Z2713 113)⟩,⟨⟨Z471,(R Z4223 u103 103),Z471,Z471⟩,⟨Z1337,Z5172,Z1337,Z1337⟩,⟨Z2160,(R Z6778 u64 64),Z2160,Z2160⟩,(R u60 Z3056 60)⟩,⟨⟨Z567,Z4486,Z567,Z567⟩,⟨Z1442,Z5510,Z1442,Z1442⟩,⟨(R u100 Z2286 100),(R (R Z7298 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z612 u80 80),(R Z4628 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z5587,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7394 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u84 Z173 84),Z3858,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z958 u20 20),Z4843,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z6102,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u113 Z2520 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z331,Z4103,Z331,Z331⟩,⟨Z1186,Z5037,Z1186,Z1186⟩,⟨(R u102 Z1971 102),Z6426,(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u56 Z2846 56)⟩,⟨⟨Z501,Z4327,Z501,Z501⟩,⟨Z1362,Z5240,Z1362,Z1362⟩,⟨Z2191,(R (R Z6936 u16 16) u80 80),Z2191,Z2191⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z694 u16 16),Z4740,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5657,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2384 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3975,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1029 84),Z4909,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u100 Z1845 100),Z6178,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2557 113),Z7730,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4144,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5095,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2003,Z6558,Z2003,Z2003⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z525,Z4378,Z525,Z525⟩,⟨Z1393,Z5293,Z1393,Z1393⟩,⟨Z2234,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2234,Z2234⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z771 u80 80),Z4770,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),Z5958,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7450 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z272 u38 38),Z4007,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u93 Z1077 93),Z4953,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1861 100),(R Z6290 u64 64),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2612 113),(R Z7831 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z429,Z4195,Z429,Z429⟩,⟨Z1307,Z5127,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999⟩,⟨⟨Z554,(R Z4439 u103 103),Z554,Z554⟩,⟨Z1414,Z5449,Z1414,Z1414⟩,⟨Z2255,Z7245,Z2255,Z2255⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z906 u20 20),Z4813,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1655 u80 80),Z6030,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2497 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4065,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1131,(R Z4983 u103 103),Z1131,Z1131⟩,⟨(R u102 Z1951 102),(R (R Z6341 u16 16) u80 80),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2734⟩,⟨⟨Z477,Z4228,Z477,Z477⟩,⟨Z1344,Z5209,Z1344,Z1344⟩,⟨Z2166,(R (R Z6788 u16 16) u80 80),Z2166,Z2166⟩,(R u60 Z3067 60)⟩,⟨⟨Z574,Z4496,Z574,Z574⟩,⟨(R u84 Z1450 84),Z5516,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2299 45),(R (R Z7302 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z616 u80 80),Z4652,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1494 93),Z5593,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3864,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z967 84),Z4853,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u100 Z1753 100),Z6118,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2528 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z4124,Z343,Z343⟩,⟨Z1193,Z5060,Z1193,Z1193⟩,⟨(R u102 Z1975 102),(R Z6446 u64 64),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z505,Z4341,Z505,Z505⟩,⟨Z1374,(R Z5250 u103 103),Z1374,Z1374⟩,⟨Z2199,(R (R Z6941 u16 16) u80 80),Z2199,Z2199⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z719 u80 80),Z4746,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),Z5693,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2397 45),(R (R Z7437 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3983,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4915,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u100 Z1849 100),Z6198,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2577 49),Z7751,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u24 Z372 24),Z4148,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5103,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u56 Z2040 56),Z6574,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z531,Z4395,Z531,Z531⟩,⟨Z1400,Z5424,Z1400,Z1400⟩,⟨Z2238,(R (R Z7173 u16 16) u80 80),Z2238,Z2238⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z776,(R Z4776 u103 103),Z776,Z776⟩,⟨(R u93 Z1590 93),Z5974,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2467,(R (R Z7455 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z281,Z4024,Z281,Z281⟩,⟨Z1095,Z4959,Z1095,Z1095⟩,⟨(R u100 Z1865 100),(R (R Z6306 u16 16) u80 80),(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z446 65),Z4203,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5133,Z1323,Z1323⟩,⟨Z2136,Z6694,Z2136,Z2136⟩,(R u127 Z3037 127)⟩,⟨⟨Z558,Z4446,Z558,Z558⟩,⟨(R u60 Z1420 60),Z5459,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u100 Z2270 100),Z7269,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z921 84),Z4819,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6046,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z305,Z4071,Z305,Z305⟩,⟨(R Z1142 u88 88),Z4991,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1957 102),Z6358,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨Z483,Z4235,Z483,Z483⟩,⟨Z1348,Z5215,Z1348,Z1348⟩,⟨Z2176,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2176,Z2176⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z581,(R Z4524 u103 103),Z581,Z581⟩,⟨(R Z1462 u124 124),Z5526,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),Z7309,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4675,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),Z5603,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3874,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z979,(R Z4878 u103 103),Z979,Z979⟩,⟨Z1782,Z6138,Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z7560 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4134,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1198 u88 88),Z5066,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1984,Z6506,Z1984,Z1984⟩,(R u113 Z2921 113)⟩,⟨⟨Z509,Z4346,Z509,Z509⟩,⟨Z1382,(R Z5260 u103 103),Z1382,Z1382⟩,⟨Z2212,(R (R Z7053 u16 16) u80 80),Z2212,Z2212⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z724,Z4755,Z724,Z724⟩,⟨(R Z1552 u126 126),Z5732,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7441 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z244,Z3992,Z244,Z244⟩,⟨(R (R u84 Z1040 84) u88 88),Z4924,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u100 Z1853 100),(R (R Z6234 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2588 49),Z7800,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4162,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1266 29),Z5109,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6598 u64 64),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,Z2982⟩,⟨⟨Z543,Z4404,Z543,Z543⟩,⟨Z1406,Z5432,Z1406,Z1406⟩,⟨Z2242,(R (R Z7195 u16 16) u80 80),Z2242,Z2242⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4799,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5994,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2475,(R (R Z7459 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z285,Z4031,Z285,Z285⟩,⟨Z1101,Z4967,Z1101,Z1101⟩,⟨(R u100 Z1869 100),(R (R Z6314 u16 16) u80 80),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u100 (R u84 Z2664 84) 100)⟩,⟨⟨Z459,Z4208,Z459,Z459⟩,⟨Z1330,Z5143,Z1330,Z1330⟩,⟨Z2156,Z6761,Z2156,Z2156⟩,(R u127 Z3044 127)⟩,⟨⟨Z562,Z4452,Z562,Z562⟩,⟨(R u60 Z1429 60),Z5488,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u100 Z2277 100),(R Z7286 u64 64),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3451⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨Z926,Z4827,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6066,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z314,Z4079,Z314,Z314⟩,⟨Z1146,(R Z5004 u103 103),Z1146,Z1146⟩,⟨(R u102 Z1963 102),Z6378,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2787⟩,⟨⟨Z491,Z4316,Z491,Z491⟩,⟨Z1353,Z5223,Z1353,Z1353⟩,⟨Z2182,(R Z6868 u64 64),Z2182,Z2182⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z589,Z4531,Z589,Z589⟩,⟨(R u29 Z1473 29),Z5536,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z7369 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z600,(R Z4623 u103 103),Z600,Z600⟩,⟨(R u93 Z1485 93),Z5566,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z7382 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3829,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z953,Z4838,Z953,Z953⟩,⟨(R (R Z1734 u36 36) u38 38),Z6090,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2517 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z323,Z4096,Z323,Z323⟩,⟨(R u24 Z1155 24),(R Z5030 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u102 Z1968 102),Z6414,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z498,Z4322,Z498,Z498⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2187,(R (R Z6932 u16 16) u80 80),Z2187,Z2187⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4737,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5633,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z7419 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3881,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1023 84),Z4906,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u100 Z1799 100),Z6162,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2554 113),(R Z7717 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4140,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5090,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2000,Z6542,Z2000,Z2000⟩,(R u113 Z2939 113)⟩,⟨⟨Z519,Z4369,Z519,Z519⟩,⟨Z1389,(R Z5286 u103 103),Z1389,Z1389⟩,⟨Z2223,(R (R Z7078 u16 16) u80 80),Z2223,Z2223⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z750,Z4762,Z750,Z750⟩,⟨(R u29 Z1564 29),(R Z5823 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2456 u64 64),(R (R Z7446 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z264,Z4001,Z264,Z264⟩,⟨Z1065,Z4931,Z1065,Z1065⟩,⟨(R u100 Z1858 100),Z6270,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2603 113),(R Z7822 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4171,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),Z5120,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R Z6626 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2996 u124 124)⟩,⟨⟨Z548,Z4428,Z548,Z548⟩,⟨Z1411,Z5443,Z1411,Z1411⟩,⟨Z2249,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2249,Z2249⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4806,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1645,Z6018,Z1645,Z1645⟩,⟨(R Z2486 u80 80),(R (R Z7464 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z290,Z4055,Z290,Z290⟩,⟨(R u24 Z1111 24),Z4974,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6330 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z472,(R Z4224 u103 103),Z472,Z472⟩,⟨Z1341,Z5173,Z1341,Z1341⟩,⟨Z2162,(R (R Z6782 u16 16) u80 80),Z2162,Z2162⟩,(R u60 Z3060 60)⟩,⟨⟨Z568,Z4487,Z568,Z568⟩,⟨(R u84 Z1444 84),(R Z5513 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2291 u124 124),(R (R Z7299 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z613 u80 80),(R Z4631 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5590 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R (R Z7400 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u100 Z174 100),Z3859,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z959 u20 20),Z4844,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6106,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2521 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,Z4104,Z332,Z332⟩,⟨Z1187,Z5042,Z1187,Z1187⟩,⟨(R u102 Z1972 102),Z6434,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z502,Z4328,Z502,Z502⟩,⟨Z1365,Z5241,Z1365,Z1365⟩,⟨Z2194,(R (R Z6937 u16 16) u80 80),Z2194,Z2194⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z695 u16 16),(R Z4743 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5658,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2386 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3976,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1030 84),Z4910,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u100 Z1846 100),Z6182,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2558 113),(R Z7731 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4145,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1215 24),Z5096,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2030,Z6562,Z2030,Z2030⟩,(R u60 Z2949 60)⟩,⟨⟨Z528,Z4380,Z528,Z528⟩,⟨Z1394,Z5298,Z1394,Z1394⟩,⟨Z2235,(R Z7144 u64 64),Z2235,Z2235⟩,Z3331⟩⟩,⟨⟨⟨Z87,Z3689,Z87,Z87⟩,⟨(R Z772 u80 80),Z4771,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z5962,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7451 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z275,Z4008,Z275,Z275⟩,⟨(R u93 Z1082 93),Z4954,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1862 100),(R (R Z6294 u16 16) u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2613 113),Z7833,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R Z5130 u103 103),Z1317,Z1317⟩,⟨(R u109 Z2122 109),Z6666,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3003 60)⟩,⟨⟨Z555,Z4442,Z555,Z555⟩,⟨Z1416,(R Z5456 u103 103),Z1416,Z1416⟩,⟨(R u60 Z2258 60),Z7254,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z907 u20 20),Z4814,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6034,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z294,Z4066,Z294,Z294⟩,⟨Z1139,Z4984,Z1139,Z1139⟩,⟨(R u102 Z1953 102),(R (R Z6342 u16 16) u80 80),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z478,Z4231,Z478,Z478⟩,⟨Z1345,Z5210,Z1345,Z1345⟩,⟨Z2170,(R (R Z6789 u16 16) u80 80),Z2170,Z2170⟩,(R u60 Z3068 60)⟩,⟨⟨Z575,(R Z4521 u103 103),Z575,Z575⟩,⟨Z1451,Z5521,Z1451,Z1451⟩,⟨(R u45 Z2301 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z617 u80 80),Z4654,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5600 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7409 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z178,Z3866,Z178,Z178⟩,⟨(R u84 Z968 84),Z4854,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u102 Z1755 102),Z6126,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2529 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z347,Z4130,Z347,Z347⟩,⟨(R Z1195 u88 88),Z5061,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z1976 102),Z6494,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨Z506,Z4342,Z506,Z506⟩,⟨Z1377,Z5251,Z1377,Z1377⟩,⟨Z2209,(R (R Z6943 u16 16) u80 80),Z2209,Z2209⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z720 u80 80),Z4751,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5725 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3984,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4916,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u100 Z1850 100),Z6202,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2578 49),(R Z7775 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z380,(R Z4158 u103 103),Z380,Z380⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5104,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u56 Z2050 56),Z6578,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z539,Z4401,Z539,Z539⟩,⟨Z1401,Z5425,Z1401,Z1401⟩,⟨Z2239,(R (R Z7191 u16 16) u80 80),Z2239,Z2239⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z830,Z4777,Z830,Z830⟩,⟨(R u93 Z1591 93),Z5978,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2469,(R (R Z7456 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u102 Z282 102),Z4025,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1096 24),Z4960,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u100 Z1866 100),(R (R Z6309 u16 16) u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z447 65),Z4204,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,(R Z5140 u103 103),Z1327,Z1327⟩,⟨Z2150,(R (R Z6716 u16 16) u80 80),Z2150,Z2150⟩,(R u127 Z3038 127)⟩,⟨⟨Z559,Z4447,Z559,Z559⟩,⟨(R u60 Z1423 60),(R Z5481 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2272,Z7275,Z2272,Z2272⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z922 84),Z4820,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6050,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z308,Z4074,Z308,Z308⟩,⟨(R Z1143 u88 88),(R Z4994 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1960 102),Z6362,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u102 Z2770 102)⟩,⟨⟨Z486,Z4236,Z486,Z486⟩,⟨Z1349,Z5216,Z1349,Z1349⟩,⟨Z2177,(R Z6805 u64 64),Z2177,Z2177⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z585,Z4526,Z585,Z585⟩,⟨(R u29 Z1468 29),Z5527,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7319 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3594,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4676,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5625 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7415 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3875,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z988,Z4883,Z988,Z988⟩,⟨Z1783,Z6142,Z1783,Z1783⟩,⟨(R u113 Z2549 113),(R Z7565 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4135,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1199 u88 88),Z5067,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1987,Z6518,Z1987,Z1987⟩,(R u113 Z2927 113)⟩,⟨⟨Z510,Z4348,Z510,Z510⟩,⟨Z1383,Z5261,Z1383,Z1383⟩,⟨Z2215,(R (R Z7074 u16 16) u80 80),Z2215,Z2215⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z745 u16 16),Z4756,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z247,Z3994,Z247,Z247⟩,⟨(R (R u84 Z1041 84) u88 88),Z4925,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u100 Z1854 100),Z6242,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2589 49),Z7803,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4164,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1281 93),Z5110,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z2071 102),Z6602,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2992⟩,⟨⟨Z544,Z4422,Z544,Z544⟩,⟨Z1407,(R Z5435 u103 103),Z1407,Z1407⟩,⟨Z2243,(R (R Z7197 u16 16) u80 80),Z2243,Z2243⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4800,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5998,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2478,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u102 Z286 102),Z4032,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1102,Z4968,Z1102,Z1102⟩,⟨(R u100 Z1870 100),(R (R Z6318 u16 16) u80 80),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u100 (R u84 Z2670 84) 100)⟩,⟨⟨Z460,Z4211,Z460,Z460⟩,⟨Z1333,(R Z5165 u103 103),Z1333,Z1333⟩,⟨Z2157,(R Z6763 u64 64),Z2157,Z2157⟩,(R Z3049 u124 124)⟩,⟨⟨Z563,Z4470,Z563,Z563⟩,⟨(R u60 Z1432 60),Z5489,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u100 Z2279 100),(R Z7291 u64 64),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3452⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3765,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z927,(R Z4830 u103 103),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6070,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z315,(R Z4091 u103 103),Z315,Z315⟩,⟨(R Z1147 u88 88),Z5005,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1964 102),Z6386,(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u56 Z2793 56)⟩,⟨⟨Z492,Z4317,Z492,Z492⟩,⟨Z1354,Z5224,Z1354,Z1354⟩,⟨Z2183,(R Z6877 u64 64),Z2183,Z2183⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z593,Z4532,Z593,Z593⟩,⟨(R u29 Z1475 29),Z5537,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z7371,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z601,(R Z4624 u103 103),Z601,Z601⟩,⟨(R u93 Z1486 93),Z5567,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z7387 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3830,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z954,(R Z4841 u103 103),Z954,Z954⟩,⟨(R (R Z1735 u36 36) u38 38),Z6094,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2518 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z328,Z4099,Z328,Z328⟩,⟨(R u24 Z1158 24),(R Z5031 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u102 Z1969 102),Z6418,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u56 Z2841 56)⟩,⟨⟨Z499,Z4324,Z499,Z499⟩,⟨Z1359,Z5236,Z1359,Z1359⟩,⟨Z2188,(R (R Z6933 u16 16) u80 80),Z2188,Z2188⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z671,Z4738,Z671,Z671⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5638,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2382,(R (R Z7420 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3923,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1024 84),Z4907,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u100 Z1800 100),(R Z6166 u64 64),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2555 113),Z7720,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4142,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1209 24),Z5091,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2001,Z6546,Z2001,Z2001⟩,(R Z2942 u125 125)⟩,⟨⟨Z522,Z4370,Z522,Z522⟩,⟨Z1390,(R Z5287 u103 103),Z1390,Z1390⟩,⟨Z2224,(R (R Z7079 u16 16) u80 80),Z2224,Z2224⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z767,Z4763,Z767,Z767⟩,⟨(R u29 Z1565 29),Z5838,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2457 u16 16),(R (R Z7448 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z269 u38 38),Z4002,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1070 93),Z4932,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1859 100),Z6278,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2604 113),Z7824,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z406,Z4172,Z406,Z406⟩,⟨(R u93 Z1299 93),Z5121,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),Z6638,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2997 u126 126)⟩,⟨⟨Z550,(R Z4437 u103 103),Z550,Z550⟩,⟨Z1412,Z5447,Z1412,Z1412⟩,⟨(R u60 Z2252 60),Z7212,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,Z4807,Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),Z6022,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2487 u80 80),(R (R Z7465 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u102 Z291 102),Z4062,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1114,Z4979,Z1114,Z1114⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z475,Z4226,Z475,Z475⟩,⟨Z1342,Z5178,Z1342,Z1342⟩,⟨Z2164,(R (R Z6785 u16 16) u80 80),Z2164,Z2164⟩,(R u60 Z3061 60)⟩,⟨⟨Z569,Z4494,Z569,Z569⟩,⟨Z1445,Z5514,Z1445,Z1445⟩,⟨(R u45 Z2297 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z614 u80 80),Z4650,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1491 93),Z5591,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3860,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z960 u20 20),(R Z4851 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z6110 u16 16) u80 80),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2525 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z334,Z4122,Z334,Z334⟩,⟨Z1190,Z5058,Z1190,Z1190⟩,⟨(R u102 Z1973 102),Z6438,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨Z503,(R Z4338 u103 103),Z503,Z503⟩,⟨Z1368,Z5242,Z1368,Z1368⟩,⟨Z2197,(R (R Z6938 u16 16) u80 80),Z2197,Z2197⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z714,Z4744,Z714,Z714⟩,⟨(R u93 Z1527 93),(R Z5682 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3978,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1031 84),(R Z4913 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u100 Z1847 100),Z6190,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2574,Z7738,Z2574,Z2574⟩⟩,⟨⟨Z366,Z4146,Z366,Z366⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5097,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u56 Z2038 56),(R Z6566 u64 64),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u62 Z2952 62)⟩,⟨⟨Z529,(R Z4390 u103 103),Z529,Z529⟩,⟨Z1395,Z5418,Z1395,Z1395⟩,⟨Z2236,Z7148,Z2236,Z2236⟩,Z3333⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,⟨(R Z773 u80 80),Z4772,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z5966,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z276,(R Z4020 u103 103),Z276,Z276⟩,⟨(R u93 Z1083 93),Z4955,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1863 100),(R (R Z6298 u16 16) u80 80),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2614 113),(R Z7841 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4200,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,Z5131,Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R Z6670 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3008 60)⟩,⟨⟨Z556,Z4443,Z556,Z556⟩,⟨(R u60 Z1417 60),Z5457,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2261 60),Z7257,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z908,Z4815,Z908,Z908⟩,⟨(R (R Z1657 u80 80) u88 88),Z6038,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z4069,Z300,Z300⟩,⟨Z1140,Z4985,Z1140,Z1140⟩,⟨(R u102 Z1954 102),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u62 Z2743 62)⟩,⟨⟨Z479,Z4232,Z479,Z479⟩,⟨Z1346,Z5211,Z1346,Z1346⟩,⟨Z2174,(R (R Z6790 u16 16) u80 80),Z2174,Z2174⟩,(R u60 Z3072 60)⟩,⟨⟨Z579,(R Z4522 u103 103),Z579,Z579⟩,⟨(R u84 Z1453 84),(R Z5524 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2302 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4655,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5601,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2336 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3868,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z969 84),(R Z4876 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u102 Z1756 102),Z6130,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2530 49),(R Z7521 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4131,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1196 u88 88),Z5062,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1978,Z6498,Z1978,Z1978⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨Z507,Z4343,Z507,Z507⟩,⟨Z1380,Z5252,Z1380,Z1380⟩,⟨Z2210,(R (R Z6944 u16 16) u80 80),Z2210,Z2210⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z721 u80 80),Z4753,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5726 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7439 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3989,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4922,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u100 Z1851 100),Z6206,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2579 49),(R Z7790 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z383,(R Z4159 u103 103),Z383,Z383⟩,⟨Z1254,(R Z5107 u103 103),Z1254,Z1254⟩,⟨(R (R Z2052 u36 36) u38 38),Z6586,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u60 Z2962 60)⟩,⟨⟨Z541,Z4402,Z541,Z541⟩,⟨Z1402,Z5426,Z1402,Z1402⟩,⟨Z2240,(R (R Z7193 u16 16) u80 80),Z2240,Z2240⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4778,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5986,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2472,(R (R Z7457 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u102 Z283 102),Z4027,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1098 24),Z4961,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u100 Z1867 100),(R (R Z6310 u16 16) u80 80),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2628⟩,⟨⟨(R u65 Z452 65),Z4206,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1328,Z5141,Z1328,Z1328⟩,⟨Z2151,Z6729,Z2151,Z2151⟩,(R u127 Z3042 127)⟩,⟨⟨Z560,Z4450,Z560,Z560⟩,⟨Z1425,(R Z5482 u103 103),Z1425,Z1425⟩,⟨(R u100 Z2273 100),(R Z7277 u64 64),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z923 84),Z4821,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6058,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z309,Z4075,Z309,Z309⟩,⟨(R Z1144 u88 88),Z4996,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1961 102),Z6366,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u102 Z2779 102)⟩,⟨⟨Z488,Z4313,Z488,Z488⟩,⟨Z1351,Z5217,Z1351,Z1351⟩,⟨Z2178,(R Z6847 u64 64),Z2178,Z2178⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z586 u16 16),Z4527,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5534 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z7343,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4733,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5626 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3876,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1017 84),Z4884,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1787 u36 36),Z6146,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2550 113),Z7605,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4136,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1200,Z5068,Z1200,Z1200⟩,⟨Z1996,Z6522,Z1996,Z1996⟩,(R u113 Z2928 113)⟩,⟨⟨Z511,Z4350,Z511,Z511⟩,⟨Z1384,Z5262,Z1384,Z1384⟩,⟨Z2218,(R (R Z7075 u16 16) u80 80),Z2218,Z2218⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z746 u16 16),Z4757,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),Z5738,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z249,Z3996,Z249,Z249⟩,⟨Z1042,Z4926,Z1042,Z1042⟩,⟨(R u100 Z1855 100),Z6254,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2590 49),Z7804,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4166,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1286 93),Z5115,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u100 Z2074 100),Z6606,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z545,Z4425,Z545,Z545⟩,⟨Z1408,Z5436,Z1408,Z1408⟩,⟨(R u60 Z2245 60),(R (R Z7198 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4801,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z6002,Z1606,Z1606⟩,⟨(R Z2483 u80 80),(R (R Z7461 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z287,Z4050,Z287,Z287⟩,⟨(R u24 Z1106 24),(R Z4971 u103 103),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1871,(R (R Z6321 u16 16) u80 80),Z1871,Z1871⟩,Z2681⟩,⟨⟨Z462,Z4212,Z462,Z462⟩,⟨Z1335,(R Z5166 u103 103),Z1335,Z1335⟩,⟨Z2158,(R (R Z6764 u16 16) u80 80),Z2158,Z2158⟩,(R u60 Z3054 60)⟩,⟨⟨Z564,Z4472,Z564,Z564⟩,⟨Z1440,Z5494,Z1440,Z1440⟩,⟨Z2281,(R (R Z7294 u16 16) u80 80),Z2281,Z2281⟩,Z3454⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3773,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z929,Z4831,Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6074,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z318,(R Z4092 u103 103),Z318,Z318⟩,⟨Z1148,Z5006,Z1148,Z1148⟩,⟨(R u102 Z1965 102),Z6390,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u56 Z2797 56)⟩,⟨⟨Z495,Z4318,Z495,Z495⟩,⟨Z1355,(R Z5227 u103 103),Z1355,Z1355⟩,⟨Z2184,(R (R Z6886 u16 16) u80 80),Z2184,Z2184⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z594,Z4534,Z594,Z594⟩,⟨(R u29 Z1477 29),(R Z5559 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z7376 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z607,(R Z4627 u103 103),Z607,Z607⟩,⟨(R u93 Z1487 93),Z5572,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R Z7391 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z172,Z3854,Z172,Z172⟩,⟨(R Z957 u20 20),Z4842,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1736 u36 36),(R Z6098 u64 64),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2519 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z329,Z4100,Z329,Z329⟩,⟨Z1160,Z5036,Z1160,Z1160⟩,⟨(R u102 Z1970 102),Z6422,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z500,Z4326,Z500,Z500⟩,⟨Z1360,(R Z5239 u103 103),Z1360,Z1360⟩,⟨Z2189,(R (R Z6935 u16 16) u80 80),Z2189,Z2189⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z693 u16 16),Z4739,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),Z5656,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z194,Z3974,Z194,Z194⟩,⟨(R u84 Z1025 84),Z4908,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1817 u103 103),(R (R Z6174 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R Z7726 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z4143,Z360,Z360⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5094 u103 103),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2002,Z6554,Z2002,Z2002⟩,Z2946⟩,⟨⟨Z524,Z4374,Z524,Z524⟩,⟨Z1392,Z5292,Z1392,Z1392⟩,⟨Z2225,(R (R Z7080 u16 16) u80 80),Z2225,Z2225⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z768,Z4769,Z768,Z768⟩,⟨(R u29 Z1567 29),Z5954,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7449 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),Z4006,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1076 93),Z4952,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1860 100),Z6282,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2605 113),(R Z7826 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4194,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,Z5122,Z1304,Z1304⟩,⟨(R u109 Z2116 109),(R Z6650 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z551,(R Z4438 u103 103),Z551,Z551⟩,⟨Z1413,Z5448,Z1413,Z1413⟩,⟨(R u60 Z2254 60),(R Z7214 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z904 u20 20),Z4808,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1654 u88 88),(R Z6026 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2490 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u102 Z292 102),Z4064,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1128,Z4980,Z1128,Z1128⟩,⟨(R u109 Z1917 109),(R (R Z6338 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2731 u125 125)⟩,⟨⟨Z476,Z4227,Z476,Z476⟩,⟨Z1343,Z5208,Z1343,Z1343⟩,⟨Z2165,(R (R Z6786 u16 16) u80 80),Z2165,Z2165⟩,(R u60 Z3066 60)⟩,⟨⟨Z573,Z4495,Z573,Z573⟩,⟨(R u84 Z1447 84),Z5515,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2298 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z615,Z4651,Z615,Z615⟩,⟨(R u93 Z1493 93),Z5592,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7406 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u100 Z176 100),Z3861,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z962,Z4852,Z962,Z962⟩,⟨(R u100 Z1752 100),Z6114,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2526 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z340,Z4123,Z340,Z340⟩,⟨Z1191,Z5059,Z1191,Z1191⟩,⟨(R u102 Z1974 102),Z6442,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u56 Z2852 56)⟩,⟨⟨Z504,(R Z4340 u103 103),Z504,Z504⟩,⟨Z1369,Z5247,Z1369,Z1369⟩,⟨Z2198,(R (R Z6939 u16 16) u80 80),Z2198,Z2198⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z718 u80 80),Z4745,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),Z5688,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z7436 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z218,Z3980,Z218,Z218⟩,⟨(R u84 Z1035 84),Z4914,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u100 Z1848 100),Z6194,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2575,Z7745,Z2575,Z2575⟩⟩,⟨⟨(R u24 Z369 24),Z4147,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5102,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2039,Z6570,Z2039,Z2039⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z530,(R Z4392 u103 103),Z530,Z530⟩,⟨Z1396,Z5420,Z1396,Z1396⟩,⟨Z2237,Z7154,Z2237,Z2237⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z774 u80 80),Z4773,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5970 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2466,(R (R Z7453 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u102 Z277 102),Z4023,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1091,(R Z4958 u103 103),Z1091,Z1091⟩,⟨(R u100 Z1864 100),(R (R Z6305 u16 16) u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2615 113),(R Z7847 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4202,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z5132,Z1322,Z1322⟩,⟨Z2133,Z6690,Z2133,Z2133⟩,(R u60 Z3009 60)⟩,⟨⟨Z557,Z4444,Z557,Z557⟩,⟨Z1419,Z5458,Z1419,Z1419⟩,⟨Z2269,Z7262,Z2269,Z2269⟩,Z3408⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z920 84),(R Z4818 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6042 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z302,Z4070,Z302,Z302⟩,⟨Z1141,Z4986,Z1141,Z1141⟩,⟨(R u102 Z1956 102),Z6350,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u62 (R u56 Z2745 56) 62)⟩,⟨⟨Z480,Z4234,Z480,Z480⟩,⟨Z1347,(R Z5214 u103 103),Z1347,Z1347⟩,⟨Z2175,(R (R Z6791 u16 16) u80 80),Z2175,Z2175⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z580,(R Z4523 u103 103),Z580,Z580⟩,⟨(R u84 Z1456 84),Z5525,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2305 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4656,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z5602,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7412 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u100 Z180 100),Z3873,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u84 Z970 84),(R Z4877 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1765,Z6134,Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R Z7538 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4132,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1197 u88 88),(R Z5065 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1983,Z6502,Z1983,Z1983⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z508,Z4344,Z508,Z508⟩,⟨Z1381,Z5253,Z1381,Z1381⟩,⟨Z2211,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2211,Z2211⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z722,Z4754,Z722,Z722⟩,⟨(R u93 Z1534 93),(R Z5727 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3990,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1039 84),Z4923,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u100 Z1852 100),Z6218,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2587 49),(R Z7793 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z386,(R Z4160 u103 103),Z386,Z386⟩,⟨(R u29 Z1255 29),Z5108,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6594,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,(R u62 Z2965 62)⟩,⟨⟨Z542,Z4403,Z542,Z542⟩,⟨Z1404,Z5431,Z1404,Z1404⟩,⟨Z2241,(R (R Z7194 u16 16) u80 80),Z2241,Z2241⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4779,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z5990,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,(R (R Z7458 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z284,Z4028,Z284,Z284⟩,⟨(R u24 Z1099 24),Z4966,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u100 Z1868 100),(R (R Z6313 u16 16) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z455,Z4207,Z455,Z455⟩,⟨Z1329,Z5142,Z1329,Z1329⟩,⟨Z2152,(R (R Z6733 u16 16) u80 80),Z2152,Z2152⟩,(R u127 Z3043 127)⟩,⟨⟨Z561,Z4451,Z561,Z561⟩,⟨(R u60 Z1426 60),(R Z5483 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2275,Z7284,Z2275,Z2275⟩,Z3434⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨(R u84 Z924 84),Z4826,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6062,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z310,Z4078,Z310,Z310⟩,⟨(R Z1145 u88 88),Z4997,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1962 102),Z6374,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z489,Z4314,Z489,Z489⟩,⟨Z1352,Z5222,Z1352,Z1352⟩,⟨Z2181,(R Z6862 u64 64),Z2181,Z2181⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z588 u16 16),Z4528,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1471 29),Z5535,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),Z7362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4734,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5627 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3878,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1018 84),Z4889,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1788 u36 36),Z6154,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2552 113),Z7610,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,⟨(R u24 Z1203 24),Z5088,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1998,Z6534,Z1998,Z1998⟩,(R u113 Z2933 113)⟩,⟨⟨Z512,Z4351,Z512,Z512⟩,⟨Z1385,Z5263,Z1385,Z1385⟩,⟨Z2219,(R (R Z7076 u16 16) u80 80),Z2219,Z2219⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),(R Z4760 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5817 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R (R Z7444 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z258,Z3998,Z258,Z258⟩,⟨(R u29 Z1044 29),(R Z4929 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1856 100),Z6258,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2591 49),Z7805,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4168,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),Z5116,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z546,Z4426,Z546,Z546⟩,⟨Z1409,Z5437,Z1409,Z1409⟩,⟨Z2246,(R (R Z7199 u16 16) u80 80),Z2246,Z2246⟩,Z3366⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4802,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6006,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2484 u80 80),(R (R Z7462 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u102 Z288 102),Z4052,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1107 24),Z4972,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1885 45),(R (R Z6322 u16 16) u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u113 Z2708 113)⟩,⟨⟨Z470,(R Z4222 u103 103),Z470,Z470⟩,⟨Z1336,(R Z5167 u103 103),Z1336,Z1336⟩,⟨Z2159,Z6768,Z2159,Z2159⟩,(R u60 Z3055 60)⟩,⟨⟨Z565,(R Z4483 u103 103),Z565,Z565⟩,⟨(R u84 Z1441 84),Z5509,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u100 Z2283 100),(R (R Z7296 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3823,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z934,Z4832,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6078,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z320,Z4094,Z320,Z320⟩,⟨(R u24 Z1149 24),Z5007,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u102 Z1966 102),Z6394,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u127 Z2828 127)⟩,⟨⟨Z496,Z4319,Z496,Z496⟩,⟨Z1356,Z5228,Z1356,Z1356⟩,⟨Z2185,(R (R Z6902 u16 16) u80 80),Z2185,Z2185⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z595,Z4535,Z595,Z595⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5560 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2319 109),Z7380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35231 ok35231)
