import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 8264952087519248678956) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286981) (lf 1130538757541249062) (lf 5973286981) (lf 5973286981)) (node (lf 68727060930605) (lf 7969741127546529169444) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13490004103) (lf 878297596391964716) (lf 13490004103) (lf 13490004103)) (node (lf 12282388627) (lf 100067638165556) (lf 12282388627) (lf 12282388627)) (node (lf 925769) (lf 8559919828922833928200) (lf 925769) (lf 925769)) (node (lf 141303419347177) (lf 7305793459875714990136) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220741) (lf 13087801408) (lf 1220741) (lf 1220741)) (node (lf 4362543157) (lf 139650862661696) (lf 4362543157) (lf 4362543157)) (node (lf 778267) (lf 6051171644292049518604) (lf 778267) (lf 778267)) (lf 14093884496544902529086)) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 1130538755527983112) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1153030365788028942) (lf 7852564549) (lf 7852564549)) (lf 3260711))) (node (node (node (lf 1335435) (lf 3277175) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 8265060173910305767468) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 1130512370469748792) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091597) (lf 1153029267752779812) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988683) (lf 819750800632234030) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025331) (lf 131953475846196) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443449541) (lf 675614714117668872) (lf 16443449541) (lf 16443449541)) (node (lf 2007157) (lf 1153056756886061112) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 13423370312) (lf 118209782145159) (lf 118209782145159)) (node (lf 94905178124558540946620442) (lf 9372026963314640552008) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 891789696731316236) (lf 8523604055) (lf 8523604055)) (lf 141304359002305)) (node (node (lf 125906229436549) (lf 8855247890182446678046) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 1130533258372415502) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 1044916484390125588) (lf 7986815079) (lf 7986815079)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 91277957880799342247591950) (lf 8264952088618760306734) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772246155) (lf 140750642249755) (lf 15772246155) (lf 15772246155)) (node (lf 69826438324271) (lf 7969885243834116915238) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745222795) (lf 1135014320159031342) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 112162400469046) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1107960283043069960) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798700558169410289718) (lf 9076770970644182138950) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1261038683465875464) (lf 1144026463994478659) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4094074925) (lf 8855446079352376918102) (lf 4094074925) (lf 4094074925)) (node (lf 17248821465) (lf 1153002877996924942) (lf 17248821465) (lf 17248821465)) (lf 3219847)) (node (node (lf 127005875364007) (lf 7527172388865490616350) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 1130494776001740822) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 738672805482364950) (lf 16577781959) (lf 16577781959)) (lf 3260743))) (node (node (node (lf 4765048839) (lf 963857187447791646) (lf 4765048839) (lf 4765048839)) (node (lf 3288719405) (lf 112161863598126) (lf 3288719405) (lf 3288719405)) (node (lf 13624729743) (lf 1130534363923857512) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 140750642249776) (lf 16040911023) (lf 16040911023))) (node (node (lf 1225005487863463944) (lf 13087719478) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 100617327796375) (lf 8265060184905422045248) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 9076689871766028861448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 9076897092324469669996) (lf 2072827) (lf 2072827))) (node (node (lf 10671546511) (lf 1135030264486920288) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 139654889193596) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 9076536752677232869390) (lf 1892547) (lf 1892547)) (lf 3522841)) (node (node (lf 1044936279761125512) (lf 123155906297886) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 118210990497927) (lf 1130511269615927332) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 7969822184643240591382) (lf 15638241481) (lf 15638241481)) (lf 3539291)))) (node (node (node (node (lf 548883) (lf 3244397) (lf 548883) (lf 548883)) (node (lf 90671650296583557193433100) (lf 8264961094718503436332) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166948361) (lf 138001057775664) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930162339885) (lf 891802890870849572) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1006739467) (lf 900814494413422636) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 8265042163909842763828) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 5460875831733246869512) (lf 1761491) (lf 1761491)) (node (lf 140753663541484) (lf 1153029269094957112) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2080563219) (lf 1144019866924638272) (lf 2080563219) (lf 2080563219)) (node (lf 12953526453) (lf 9298077857433082495048) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 675616913140924428) (lf 2056415) (lf 2056415)) (lf 141304358953199)) (node (node (lf 29140078338053) (lf 7895981169550786134046) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806208975238779568176) (lf 828739305504964620) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 9076861011850404134926) (lf 16443580645) (lf 16443580645)) (lf 3391789))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763625100) (lf 8855401020266358947884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296258756) (lf 1130534360702631992) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127590573) (lf 1153030367264423972) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758472325) (lf 900815593925050414) (lf 13758472325) (lf 13758472325)) (node (lf 101716973625493) (lf 7379562420672666271798) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154915823812) (lf 1153003977105915912) (lf 134154915823812) (lf 134154915823812)) (node (lf 16980549875) (lf 1153030369411907652) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870385950048390) (lf 963882476215304259) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 8265105227498765598796) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 1153022669072302092) (lf 1843423) (lf 1843423)) (lf 141304224686305)) (node (node (lf 56628540203047) (lf 7527091324072197799966) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 140754333843470) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 7969876226739257507860) (lf 7449927751) (lf 7449927751)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 878296495940796446) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 7896026214343152943150) (lf 131403384971431) (lf 131403384971431)) (node (lf 7315496973) (lf 1130531063107223622) (lf 7315496973) (lf 7315496973)) (node (lf 132507192090799) (lf 9076861025044543668262) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745353871) (lf 12080144436) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258023) (lf 117659958689846) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 7969822176946659196936) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310323415) (lf 1153055658313941062) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 253979) (lf 14362632278) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 9372026971011221946454) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 6789077437138304417806) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 11208532105) (lf 9298059819944828796958) (lf 11208532105) (lf 11208532105)) (node (lf 13758931077) (lf 1130511268676403222) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 747680004737122326) (lf 1908841) (lf 1908841)) (lf 3457357))) (node (node (node (lf 13355786375) (lf 1080953531370700830) (lf 13355786375) (lf 13355786375)) (node (lf 4362477613) (lf 8855401021365870575662) (lf 4362477613) (lf 4362477613)) (node (lf 16040845455) (lf 1130534364192292972) (lf 16040845455) (lf 16040845455)) (node (lf 7584211053) (lf 1044953867785797680) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013707411) (lf 900827140743299136) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 9371864829330008408128) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 9002983960264349253640) (lf 5973401673) (lf 5973401673)) (lf 2072701)) (node (node (lf 14966579343) (lf 16107044931) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 1130493675550572552) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 828740400520232974) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 3154485291) (lf 9372026940224896368670) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 1130537657895387172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 1153029266813255702) (lf 16040960235) (lf 16040960235)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 8855301941074556616748) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028745) (lf 138004279394352) (lf 7047028745) (lf 7047028745)) (node (lf 132507057873101) (lf 1071946878650023972) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476787339) (lf 1008913530458210348) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 112162266251316) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 8707502788712033533960) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 1153030368606601272) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838921751) (lf 963880277192015939) (lf 5838921751) (lf 5838921751)) (node (lf 499755) (lf 117661166649416) (lf 499755) (lf 499755)) (node (lf 137453853360330) (lf 738667307924226060) (lf 137453853360330) (lf 137453853360330)) (lf 140204310388927)) (node (node (lf 12148121765) (lf 7084333437505344225310) (lf 12148121765) (lf 12148121765)) (node (lf 1441187618913452080) (lf 140754333827084) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 1153003977911222292) (lf 15906676933) (lf 15906676933)) (lf 3506479))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 26941189316623) (lf 8855446056262632734764) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874296258696) (lf 140754334187576) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298240007368016167084) (lf 8781695104366632828964) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 105565330604086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134154915709076) (lf 747672308155727880) (lf 134154915709076) (lf 134154915709076)) (node (lf 139104664461493) (lf 1153040265016705092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5972877333) (lf 1080976073842098252) (lf 5972877333) (lf 5972877333)) (node (lf 1466539) (lf 8855446073854818779212) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 8707754992490189996044) (lf 14967038111) (lf 14967038111)) (lf 1157564759124345056)) (node (node (lf 10847144912192639614982) (lf 100066161770526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953940561512800755778) (lf 137998641790996) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 9076689878363098628116) (lf 6912794663) (lf 6912794663)) (lf 3522881))) (node (node (node (lf 1543577607) (lf 864780749256523806) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 8265006131814288850990) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1130538759688732742) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114734831) (lf 1044936275599491120) (lf 17114734831) (lf 17114734831))) (node (node (lf 122893) (lf 864791194952532022) (lf 122893) (lf 122893)) (node (lf 93696104730989123407855638) (lf 9298167919530025418806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 7969876220142187741192) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280365782) (lf 1153049062452035672) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1548437) (lf 1144031961552699459) (lf 1548437) (lf 1548437)) (node (lf 1548469) (lf 9298240000213807661152) (lf 1548469) (lf 1548469)) (node (lf 106994141370981130044981282) (lf 6789140487533087719438) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 15637733513) (lf 112160789856286) (lf 15637733513) (lf 15637733513)) (node (lf 12027736550504451858498) (lf 1130533258909286422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1621353597059760200) (lf 891795194289455126) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 123156980039726) (lf 1466419) (lf 1466419)) (node (lf 130856783528078) (lf 140754334629998) (lf 130856783528078) (lf 130856783528078)) (node (lf 7584194665) (lf 1071984262045827120) (lf 7584194665) (lf 7584194665))) (node (node (lf 945853788350218387) (lf 963875884313002048) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653869361651925142) (lf 9371909865326282195008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 9076842994153359736840) (lf 14564384969) (lf 14564384969)) (lf 14020088513050138345532)) (node (node (lf 15101075615) (lf 1144046259834699888) (lf 15101075615) (lf 15101075615)) (node (lf 12953575607) (lf 1130504670667014152) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1071934784022118414) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 11745468587) (lf 7379481350381815316524) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 1130504672680280102) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 1153040261929697302) (lf 16040943787) (lf 16040943787)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 8265042159511796252716) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 138005219033136) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 8707691955289546227748) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 9298122882434240004148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352149) (lf 6789068426640514777096) (lf 14564352149) (lf 14564352149)) (node (lf 16577880275) (lf 1153049060304551992) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 1080973869248479299) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 9298167929425630068808) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 7969732107153134878732) (lf 1826911) (lf 1826911)) (lf 9445881521099197104318)) (node (node (lf 15369412773) (lf 95668115193886) (lf 15369412773) (lf 15369412773)) (node (lf 17248559293) (lf 1130504671069667342) (lf 17248559293) (lf 17248559293)) (node (lf 15369543845) (lf 828743699055116308) (lf 15369543845) (lf 15369543845)) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 131952938975276) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 1130533261996294212) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007367613317292) (lf 882796790993518630) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3154370575) (lf 11677491246) (lf 3154370575) (lf 3154370575)) (node (lf 9002857884217955877012) (lf 9298059833138968330294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1153012773199069192) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 8560262136579375169606) (lf 2023543) (lf 2023543))) (node (node (lf 3825377289) (lf 1135019267223158860) (lf 3825377289) (lf 3825377289)) (node (lf 1548349) (lf 131955086458956) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1153049057351761932) (lf 1843297) (lf 1843297)) (lf 1157564758318907584)) (node (node (lf 15503581351) (lf 8855301933377975222302) (lf 15503581351) (lf 15503581351)) (node (lf 11953940561512599404548) (lf 1130522263658627092) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 1153049057888632852) (lf 15638257831) (lf 15638257831)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 900827138461597726) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176664260750) (lf 7896107279136445759534) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 129756131049612) (lf 1130534362850115672) (lf 129756131049612) (lf 129756131049612)) (node (lf 140203773485231) (lf 1107986671322202160) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288440841) (lf 963877534855512118) (lf 3288440841) (lf 3288440841)) (node (lf 135802102669491) (lf 7527172407557188288576) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 1153029265873731592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050110474928310) (lf 9076861061328427384936) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10551816850382935736334) (lf 15033720928) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2072765) (lf 9372081019704308629600) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 8560027918612425900046) (lf 1876163) (lf 1876163)) (lf 3178773)) (node (node (lf 15637880969) (lf 8855401012569777553438) (lf 15637880969) (lf 15637880969)) (node (lf 14430052551) (lf 140754333909014) (lf 14430052551) (lf 14430052551)) (node (lf 16175145191) (lf 1107967979624464406) (lf 16175145191) (lf 16175145191)) (lf 3277145))) (node (node (node (lf 1122313) (lf 1135014319085289502) (lf 1122313) (lf 1122313)) (node (lf 7717969971) (lf 9372026949020989390894) (lf 7717969971) (lf 7717969971)) (node (lf 794701) (lf 5460866824533992112136) (lf 794701) (lf 794701)) (node (lf 13577312605488510992432) (lf 140753326932016) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12147925139) (lf 1080969474624847936) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 9371954901322555981888) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 9076870015751124008968) (lf 778333) (lf 778333)) (lf 1153060609606975676)) (node (node (lf 319523) (lf 17046986878) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 1130531058946473992) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1153022669206519822) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 15772016811) (lf 95669054717996) (lf 15772016811) (lf 15772016811)) (node (lf 4899528713) (lf 1130531060959739942) (lf 4899528713) (lf 4899528713)) (node (lf 68726792478797) (lf 1153056754604359702) (lf 68726792478797) (lf 68726792478797)) (lf 3309923))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 98967589650476) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028805) (lf 140754334040102) (lf 7047028805) (lf 7047028805)) (node (lf 62129722466349) (lf 1153012775078117412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13490004101) (lf 864785697394393132) (lf 13490004101) (lf 13490004101)) (node (lf 16308953267) (lf 8265006135112823734324) (lf 16308953267) (lf 16308953267)) (node (lf 925793) (lf 8707493781512778776584) (lf 925793) (lf 925793)) (node (lf 1153054011731837160) (lf 7969876246530466807864) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1482901) (lf 1135012667535679552) (lf 1482901) (lf 1482901)) (node (lf 106115288719541) (lf 9372081002112122585152) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 639588116121894924) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544902398014)) (node (node (lf 1400995) (lf 6420241643651337650206) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 140754333794312) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 8560262105793049591822) (lf 7852564517) (lf 7852564517)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3342711) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 112161729380396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502109321) (lf 1130522266074546232) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091565) (lf 7969885242734605287460) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472331) (lf 864786796906020910) (lf 13758472331) (lf 13758472331)) (node (lf 99517816152213) (lf 9372026952319524274228) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564237461) (lf 6789077433839769534472) (lf 14564237461) (lf 14564237461)) (node (lf 68727329415221) (lf 7969885260326791331908) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 819742003734659206) (lf 1135017070347386952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564861) (lf 138551887888456) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 972854491231944716) (lf 6376054815) (lf 6376054815)) (lf 141304358904033)) (node (node (lf 8412526040113556504708) (lf 98966650126366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 1130534357884059662) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 140747420860436) (lf 7047274567) (lf 7047274567)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 98967723868206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 140750642700356) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 1153030367398641702) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96217938911367) (lf 1144021519413788718) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 9298077847537477845046) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 140746615554056) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310421719) (lf 1153040265150922822) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1261056275651919880) (lf 1144026468625399884) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389107765) (lf 123159664394326) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668568) (lf 6051207674188580175886) (lf 140752589668568) (lf 140752589668568)) (lf 3293443)) (node (node (lf 127005338427527) (lf 7896107270340352737310) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490495621) (lf 82471626866710) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 7305649325995941199894) (lf 16577781927) (lf 16577781927)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 963877533244899358) (lf 9597689991) (lf 9597689991)) (node (lf 4362477615) (lf 9298077843139431333934) (lf 4362477615) (lf 4362477615)) (node (lf 16040681615) (lf 1130537662458789992) (lf 16040681615) (lf 16040681615)) (node (lf 17114718383) (lf 972886377069330480) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 8855355995265201438784) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 1153030365385375752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089211)) (node (node (lf 12819095703) (lf 1144037461594194016) (lf 12819095703) (lf 12819095703)) (node (lf 8523358271) (lf 1130480481410842632) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 1153011674090078222) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 127555698213000) (lf 9298167906335885885470) (lf 127555698213000) (lf 127555698213000)) (node (lf 15503909063) (lf 1130531060825522212) (lf 15503909063) (lf 15503909063)) (node (lf 16175145161) (lf 9076626829067826954262) (lf 16175145161) (lf 16175145161)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 100067101294636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 138001863180336) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 972867685371478052) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 900827139401121836) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 109963242962996) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 639585917098639368) (lf 1990867) (lf 1990867)) (node (lf 140753663541480) (lf 7969885253729721565240) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5838659603) (lf 1144021520621748288) (lf 5838659603) (lf 5838659603)) (node (lf 105565532897460) (lf 9371864833728054919240) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 6789077436038792790028) (lf 1728715) (lf 1728715)) (lf 141304358953183)) (node (node (lf 10773348927599370608674) (lf 8264916051025648255006) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187619047702584) (lf 1130511268005314572) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 675621311187435540) (lf 15638241477) (lf 15638241477)) (lf 3457325))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 117659287601196) (lf 1433647) (lf 1433647)) (node (lf 972888033719779464) (lf 1130537659237564472) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307497500845) (lf 8560262117887677497380) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 918829992434565166) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 7527136373262611120182) (lf 134702591025317) (lf 134702591025317)) (node (lf 118761350267028) (lf 738665108900970504) (lf 118761350267028) (lf 118761350267028)) (node (lf 139104664576181) (lf 8560262135479863541828) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386419851398) (lf 1008918477656555596) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564851) (lf 8855401037858544992332) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 7969876222341210996748) (lf 17114603743) (lf 17114603743)) (lf 141304224686273)) (node (node (lf 10846928735012479320070) (lf 7896026205547059920926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663171) (lf 1130493676355878932) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 9076680871163843870740) (lf 7449927719) (lf 7449927719)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 783715955963707422) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 8264961095818015064110) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 1130533262130511942) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735783) (lf 882806686598234160) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 783713206178758790) (lf 13087703092) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633258007) (lf 9371909859828724056118) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 8560117987306438590472) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323383) (lf 1153056757825585222) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 221203) (lf 14362001475) (lf 221203) (lf 221203)) (node (lf 1581245) (lf 138552827412566) (lf 1581245) (lf 1581245)) (node (lf 827459) (lf 1153003977508569102) (lf 827459) (lf 827459)) (lf 3416479)) (node (node (lf 15637733541) (lf 7896125284738862252062) (lf 15637733541) (lf 15637733541)) (node (lf 15369543813) (lf 1130512368188047382) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960349040712) (lf 7305658333195195957270) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539277))) (node (node (node (lf 10134610055) (lf 1080950779504255006) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446957) (lf 117659421818926) (lf 62126769446957) (lf 62126769446957)) (node (lf 130856783528134) (lf 1130537662727225452) (lf 130856783528134) (lf 130856783528134)) (node (lf 7584211049) (lf 1062968266563715120) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161191059) (lf 918839888039215168) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 8855401031261475225664) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 9076770936559321677832) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347548)) (node (node (lf 999903581552427150) (lf 16107724912) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228243487) (lf 1130494775062216712) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 972855590743572494) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 3020251147) (lf 138549069316126) (lf 3020251147) (lf 3020251147)) (node (lf 1646665) (lf 1130538757407031332) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 9076689879462610255894) (lf 15906726091) (lf 15906726091)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 105564659515436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333745161) (lf 138004547862576) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873069) (lf 1098968476816900132) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624270987) (lf 1080958479508570156) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 9298077846437966217268) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 1152999579059339272) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 9076770962947600744504) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 963880284506996808) (lf 47832447049751) (lf 47832447049751)) (node (lf 499739) (lf 9298122893429356281928) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 6789140486433576091660) (lf 6510321741) (lf 6510321741)) (lf 9445881521099734106334)) (node (node (lf 11611185285) (lf 7527055295275178770462) (lf 11611185285) (lf 11611185285)) (node (lf 12953575609) (lf 1130485979371716622) (lf 12953575609) (lf 12953575609)) (node (lf 15906676901) (lf 6125057704176870785044) (lf 15906676901) (lf 15906676901)) (lf 3375413))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060967) (lf 123156845821996) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874296242312) (lf 1130512371275055172) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8855504637150434525356) (lf 1153049058962374692) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3154239499) (lf 1008913530592428078) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424759972) (lf 9298023804341949300790) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 7305658325498614562824) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 1153049061109858372) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825393673) (lf 13691543628) (lf 3825393673) (lf 3825393673)) (node (lf 2056371) (lf 123158993305676) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 1153030365653811212) (lf 2089183) (lf 2089183)) (lf 1157564759124345024)) (node (node (lf 88859811120685952352403462) (lf 9297978755151535980574) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953832472922519257092) (lf 1130504671472320532) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927463) (lf 1153030366190682132) (lf 16040927463) (lf 16040927463)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 864777994370547742) (lf 2617319431) (lf 2617319431)) (node (lf 855780147877691534) (lf 8855301942174068244526) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 140754334302278) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735727) (lf 1062950674377408560) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288457225) (lf 864791188510081078) (lf 3288457225) (lf 3288457225)) (node (lf 93696104703966975552176150) (lf 9371954895824997842998) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164759) (lf 8560172030501967134728) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280365750) (lf 9076861052532334362712) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1548429) (lf 1144031966183538774) (lf 1548429) (lf 1548429)) (node (lf 16980091061) (lf 9372026976508780085344) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 7231862345302922264590) (lf 1892581) (lf 1892581)) (lf 3244303)) (node (node (lf 12416491657) (lf 9298077834343338311710) (lf 12416491657) (lf 12416491657)) (node (lf 12027736542807803314182) (lf 1130534358420930582) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1621357445551800392) (lf 972859988790083606) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3490135))) (node (node (node (lf 13355901063) (lf 13087522846) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 9298167915131978907694) (lf 3691421747) (lf 3691421747)) (node (lf 130856783495310) (lf 140754334679156) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129722695729) (lf 140753058463792) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 963875879145463872) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8855446067257749012544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 1153049057083326472) (lf 123709622509769) (lf 123709622509769)) (lf 114852565098911132447113276)) (node (node (lf 1843393) (lf 16912769148) (lf 1843393) (lf 1843393)) (node (lf 12953575599) (lf 1130511267736879112) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 140747018207246) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 11611234443) (lf 7895990184446622285868) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 1130511269750145062) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 1153049058022850582) (lf 15772246187) (lf 15772246187)) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 8855337969871575646252) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 17180262427) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091621) (lf 7305793448880598712356) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3020005387) (lf 1135014320024813612) (lf 3020005387) (lf 3020005387)) (node (lf 93091568025198314593337364) (lf 8855446060660679245876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443400389) (lf 7969660047360073564168) (lf 16443400389) (lf 16443400389)) (node (lf 16577880243) (lf 9076861034940148318264) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488007) (lf 1080973874818842696) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 9371954905720602493000) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 8560027917512914272268) (lf 6510338135) (lf 6510338135)) (lf 9408965512754617893054)) (node (node (lf 15369281669) (lf 7527082316872943042590) (lf 15369281669) (lf 15369281669)) (node (lf 17248559289) (lf 1130511268139532302) (lf 17248559289) (lf 17248559289)) (node (lf 9003074085041038983332) (lf 882786895388868628) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 9372026947921477763116) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1130534361507938372) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1107976775717486630) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879698046982) (lf 13087653934) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 9371846809433940754486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 828737101985349640) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 8707836089169320017990) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972860937) (lf 1135019264605519939) (lf 5972860937) (lf 5972860937)) (node (lf 4362575925) (lf 9298239989218691383372) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348696) (lf 9076861010750892507148) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1157563658807279808)) (node (node (lf 12282290311) (lf 105563719991326) (lf 12282290311) (lf 12282290311)) (node (lf 13758963909) (lf 1130531059751780372) (lf 13758963909) (lf 13758963909)) (node (lf 16577847527) (lf 9076861015148939018260) (lf 16577847527) (lf 16577847527)) (lf 3342661))) (node (node (node (lf 4764852231) (lf 918823944785068062) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664227982) (lf 109962840309806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062962225558880396) (lf 1130538760896692312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943791) (lf 140749836845104) (lf 16040943791) (lf 16040943791))) (node (node (lf 106505) (lf 1008906383028650038) (lf 106505) (lf 106505)) (node (lf 101717107859607) (lf 8265042170506912530496) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 7969885227341442498568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372058511608756486326) (lf 1153055660595642472) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960965571011592206) (lf 15033172035) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 8707601871202370748430) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 101166211170440) (lf 117658348077086) (lf 101166211170440) (lf 101166211170440)) (node (lf 15503794375) (lf 1130494776941264932) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 140747555078166) (lf 15638257865) (lf 15638257865)) (lf 3359067))) (node (node (node (lf 73735) (lf 1144001175226966046) (lf 73735) (lf 73735)) (node (lf 12282405043) (lf 138550143057966) (lf 12282405043) (lf 12282405043)) (node (lf 925773) (lf 630578717843881992) (lf 925773) (lf 925773)) (node (lf 132507192107241) (lf 140753461166128) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220755) (lf 1080969471201927232) (lf 1220755) (lf 1220755)) (node (lf 35737953558581) (lf 131954281152576) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 1153052355618258952) (lf 761939) (lf 761939)) (lf 1153060609606910140)) (node (node (lf 352291) (lf 17046683715) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 1130533257969762312) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 1153029266276384782) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 8633859947400709554314) (lf 7084360466799689891884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 1130533259983028262) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792478765) (lf 747687701318516772) (lf 68726792478765) (lf 68726792478765)) (lf 3342691))))) (node (node (node (node (node (lf 548869) (lf 3342697) (lf 548869) (lf 548869)) (node (lf 59926672416781) (lf 9297969755648862617644) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899512329) (lf 101158828245019) (lf 4899512329) (lf 4899512329)) (node (lf 68726792429645) (lf 828752495148138532) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 109960357789828) (lf 864785690951942188) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308920467) (lf 105565196386356) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 9076428662987640897544) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 8560172056890246201400) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12147925125) (lf 1135014321366990912) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 8855355999663247949896) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 6789041407241773760524) (lf 1827027) (lf 1827027)) (lf 14093884496544365527102)) (node (node (lf 1466531) (lf 7084324430306089467934) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 1130493675819008012) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 8707908115977032499214) (lf 6778560549) (lf 6778560549)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 9298077842039919706156) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 1130531062167699512) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 8707755005684329529380) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835723) (lf 864786790463569966) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573477) (lf 138550545711156) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443449493) (lf 7305586267904576503816) (lf 16443449493) (lf 16443449493)) (node (lf 68727329300533) (lf 8560181070686570725444) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963857191810515078) (lf 1144024269602144328) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548467) (lf 139651399532616) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 140746883989516) (lf 8523603999) (lf 8523603999)) (lf 141304358904001)) (node (node (lf 1368103) (lf 9297969747952281223198) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 1130537656418992142) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 7969822183543728963604) (lf 7047274535) (lf 7047274535)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 774708756708950046) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122137102) (lf 7084369475098456277038) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315497029) (lf 140754334285892) (lf 7315497029) (lf 7315497029)) (node (lf 13503521126143666995246) (lf 8707908129171172032550) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671480967) (lf 918833290969448500) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508503) (lf 8265105215404137693238) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 7231952413996934955016) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310421687) (lf 1153049061244076102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261056277933637652) (lf 1080981565829988387) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8389107757) (lf 9298167937122211463254) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 6124994650483552600078) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 8486322024707295297670) (lf 8265042151815214858270) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 137998776008726) (lf 125907571875973) (lf 125907571875973)) (node (lf 15503777959) (lf 8560027923010472411158) (lf 15503777959) (lf 15503777959)) (lf 3342663))) (node (node (node (lf 10134560903) (lf 1008895937332641822) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446959) (lf 9371864819434403758126) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966907023) (lf 1130538761970434152) (lf 14966907023) (lf 14966907023)) (node (lf 9372026984762366017710) (lf 1062958370958917680) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 82814444134824463330082835) (lf 900825489529700416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 112163071557696) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 8560262102494514708488) (lf 1777753) (lf 1777753)) (lf 2056435)) (node (node (lf 14966579351) (lf 1144037463741677664) (lf 14966579351) (lf 14966579351)) (node (lf 4228309039) (lf 1130481580922486792) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 7969741115451901263886) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 127555698196616) (lf 9371954882630858309662) (lf 127555698196616) (lf 127555698196616)) (node (lf 14430036103) (lf 1130533259848810532) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461640) (lf 1153022669743390742) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 90673421184014633310388236) (lf 7896071249239915102252) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047159881) (lf 138001997414448) (lf 7047159881) (lf 7047159881)) (node (lf 110016382146554406048989228) (lf 1044925280483147812) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476770955) (lf 963864884028997667) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 7896125296833490157620) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 6789041405042750504968) (lf 1728659) (lf 1728659)) (node (lf 140753663525096) (lf 8560181064089500958776) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3691241495) (lf 918844280247222339) (lf 3691241495) (lf 3691241495)) (node (lf 516157) (lf 8265105225299742343240) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 1153003977374351372) (lf 2056403) (lf 2056403)) (lf 141304358887647)) (node (node (lf 10773348923200854310916) (lf 94568603549726) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702576) (lf 1130512367516958732) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 6789077440436839301140) (lf 15638241445) (lf 15638241445)) (lf 3359023))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349415) (lf 9298122878036193493036) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044945627757707400) (lf 1130538758749208632) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127393965) (lf 8707836070477622345764) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758734477) (lf 918841538044854318) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025301) (lf 8265006136212335362102) (lf 134702591025301) (lf 134702591025301)) (node (lf 134154915823764) (lf 7969732104954111623176) (lf 134154915823764) (lf 134154915823764)) (node (lf 16443662517) (lf 8707836088069808390212) (lf 16443662517) (lf 16443662517))) (node (node (lf 1543675913) (lf 1008918479804039244) (lf 1543675913) (lf 1543675913)) (node (lf 1564843) (lf 117661435084876) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 1153029266142167052) (lf 1827031) (lf 1827031)) (lf 141304224555201)) (node (node (lf 10847144912193109418018) (lf 8264961087021922041886) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1728707) (lf 1130494775867523092) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1153029266679037972) (lf 7986798663) (lf 7986798663)) (lf 3473729))) (node (node (node (lf 13221666949) (lf 878297595452440606) (lf 13221666949) (lf 13221666949)) (node (lf 105015105872015) (lf 100067235512366) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 1130534361642156102) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194343) (lf 891813885987192880) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739465) (lf 1135006073083625524) (lf 1006739465) (lf 1006739465)) (node (lf 65424633159703) (lf 8855446061760190873654) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1153022668803866632) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 8707908156658962727000) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 221195) (lf 14362894422) (lf 221195) (lf 221195)) (node (lf 16980123837) (lf 139652339056726) (lf 16980123837) (lf 16980123837)) (node (lf 843843) (lf 6125057700878335901710) (lf 843843) (lf 843843)) (lf 3449251)) (node (node (lf 12416508041) (lf 8265060166213724373022) (lf 12416508041) (lf 12416508041)) (node (lf 8412634141899923931268) (lf 1130522263792844822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621357445551800420) (lf 7969741119849947774998) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 1080971123556745246) (lf 11208351879) (lf 11208351879)) (node (lf 7583703085) (lf 9371909855430677545006) (lf 7583703085) (lf 7583703085)) (node (lf 122059348295822) (lf 140754334613612) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856913457) (lf 140751984590896) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 918839882200670272) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054346977352) (lf 1153040260990173192) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 14020088513050675347516)) (node (node (lf 1581215) (lf 1135039055815114819) (lf 1581215) (lf 1581215)) (node (lf 8523341871) (lf 74770012135432) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1044913185855242254) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 7181017131) (lf 139648580960286) (lf 7181017131) (lf 7181017131)) (node (lf 4899528773) (lf 140754334023716) (lf 4899528773) (lf 4899528773)) (node (lf 15906726059) (lf 1153030366324899862) (lf 15906726059) (lf 15906726059)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 7527172396562072010796) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 138004682096688) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127639757) (lf 1107975676205858852) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 11544059948) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 8265105214304626065460) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564352197) (lf 5534689829625983565832) (lf 14564352197) (lf 14564352197)) (node (lf 16443662547) (lf 1153040264211398712) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488019) (lf 1008916274136809507) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007677) (lf 9371909869724328706120) (lf 1007677) (lf 1007677)) (node (lf 8389402717) (lf 7231862344203410636812) (lf 8389402717) (lf 8389402717)) (lf 9445881521099734106302)) (node (node (lf 15369347237) (lf 7895990176750040891422) (lf 15369347237) (lf 15369347237)) (node (lf 17248559295) (lf 1130494775464869902) (lf 17248559295) (lf 17248559295)) (node (lf 16443547845) (lf 738671705970737172) (lf 16443547845) (lf 16443547845)) (lf 3391797))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060943) (lf 9298167914032467279916) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 1130522266879852612) (lf 1663051) (lf 1663051)) (node (lf 9298240007368015970476) (lf 9076861023945032040484) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080497671) (lf 1080959579020197934) (lf 2080497671) (lf 2080497671)) (node (lf 9002857885867424759956) (lf 8265042165009354391606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 7969741112153366380552) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547829) (lf 9076861041537218084932) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972877321) (lf 13690830915) (lf 5972877321) (lf 5972877321)) (node (lf 2056363) (lf 9298167931624653324364) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 8560262104693537964044) (lf 1826975) (lf 1826975)) (lf 1157564759124213952)) (node (node (lf 12282355879) (lf 7527136360068471586846) (lf 12282355879) (lf 12282355879)) (node (lf 97926681079912863791333380) (lf 1130511268542185492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1153040261795479572) (lf 16577798375) (lf 16577798375)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 878307491057238046) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260774) (lf 105564793733166) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 129756131049668) (lf 1130531064315183192) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175194287) (lf 1071957873766367280) (lf 16175194287) (lf 16175194287))) (node (node (lf 122889) (lf 900827140072210486) (lf 122889) (lf 122889)) (node (lf 93696104730989123407757334) (lf 131953610063926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068439) (lf 8707745983091911983112) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050111280234678) (lf 8781713156148537688168) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12617678988) (lf 1080987068958376032) (lf 12617678988) (lf 12617678988)) (node (lf 1548461) (lf 138553498501216) (lf 1548461) (lf 1548461)) (node (lf 1925349) (lf 7305649321597894688782) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 15637880997) (lf 9371864810638310735902) (lf 15637880997) (lf 15637880997)) (node (lf 98531217821732469624815622) (lf 1130537656955863062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621357445551784008) (lf 1044917583901753366) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3539287))) (node (node (node (lf 13356032135) (lf 1134996726899245086) (lf 13356032135) (lf 13356032135)) (node (lf 3557187603) (lf 9371954891426951331886) (lf 3557187603) (lf 3557187603)) (node (lf 1071978770662473870) (lf 140754334695542) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584194609) (lf 1071986461069115440) (lf 7584194609) (lf 7584194609))) (node (node (lf 3556941843) (lf 1008911880586788928) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651826838) (lf 123158187999296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 9076861008551869251592) (lf 15101272265) (lf 15101272265)) (lf 141304224719085)) (node (node (lf 15033958558) (lf 16912449603) (lf 15033958558) (lf 15033958558)) (node (lf 12953575583) (lf 1130512367248523272) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 8707691943194918322190) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 15772000427) (lf 8264925065921484406828) (lf 15772000427) (lf 15772000427)) (node (lf 5973286983) (lf 1130512369261789222) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023324234301610) (lf 9076861016248450646038) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3228003)))) (node (node (node (node (lf 1597575) (lf 3162487) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 17181925424) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057823949) (lf 7969876235535350530084) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5167489029) (lf 1144021519279570988) (lf 5167489029) (lf 5167489029)) (node (lf 101716973740197) (lf 123157382692916) (lf 101716973740197) (lf 101716973740197)) (node (lf 14161584277) (lf 1153002877594271752) (lf 14161584277) (lf 14161584277)) (node (lf 16309182643) (lf 1153052358839484472) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532423) (lf 13423108168) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007679) (lf 131954818023496) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 8781388846397831544844) (lf 8523620447) (lf 8523620447)) (lf 141304359002353)) (node (node (lf 99517413499013) (lf 7896017198347805163550) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 1130512367651176462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 891794094777827348) (lf 1892455) (lf 1892455)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 91276186993368266130636814) (lf 138550008840236) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925323) (lf 1130537660042870852) (lf 1925323) (lf 1925323)) (node (lf 62129856897071) (lf 140748628820006) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96217938911371) (lf 1135002774548742190) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 7896125297933001785398) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 972852292208689160) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975260727) (lf 8781623065464292442182) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5973155861) (lf 1135019269370642508) (lf 5973155861) (lf 5973155861)) (node (lf 4362575917) (lf 138552156323916) (lf 4362575917) (lf 4362575917)) (node (lf 15101321433) (lf 6051198666989325418510) (lf 15101321433) (lf 15101321433)) (lf 3187075)) (node (node (lf 15503646887) (lf 9298023791147809767454) (lf 15503646887) (lf 15503646887)) (node (lf 125907840344261) (lf 1130537656821645332) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 1153052356423565332) (lf 16040911047) (lf 16040911047)) (lf 3162439))) (node (node (node (lf 2617434119) (lf 918821190502998046) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 7896125293534955274286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 129756131000460) (lf 140754334449752) (lf 129756131000460) (lf 129756131000460)) (node (lf 17114718439) (lf 972885277557686320) (lf 17114718439) (lf 17114718439))) (node (node (lf 401421) (lf 12215148598) (lf 401421) (lf 401421)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 8560181037701221892104) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 1153056760107286632) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613777399830) (lf 15033983072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 139654083887216) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 8781388847497343172622) (lf 1925351) (lf 1925351)) (lf 3375385)) (node (node (lf 127555698213028) (lf 9371909846634584522782) (lf 127555698213028) (lf 127555698213028)) (node (lf 13490512007) (lf 137999715532836) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 7231952421693516349462) (lf 132506789388489) (lf 132506789388489)) (lf 3391835))) (node (node (node (lf 73733) (lf 1144021518340046878) (lf 73733) (lf 73733)) (node (lf 12148170899) (lf 139649654702126) (lf 12148170899) (lf 12148170899)) (node (lf 7584096329) (lf 6789032397843495747592) (lf 7584096329) (lf 7584096329)) (node (lf 141303419363565) (lf 140753863868464) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12147925139) (lf 12886237248) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 9372026958916594040896) (lf 3825655861) (lf 3825655861)) (node (lf 761883) (lf 1153055654153191432) (lf 761883) (lf 761883)) (lf 1139548161054703804)) (node (node (lf 417827) (lf 17047249022) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 1130534357481406472) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 7969885230639977381902) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 1417261) (lf 7379508371979579588652) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 1130534359494672422) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930564993069) (lf 6789149506826970382372) (lf 59930564993069) (lf 59930564993069)) (lf 3178857))))) (node (node (node (node (node (lf 548871) (lf 3178861) (lf 548871) (lf 548871)) (node (lf 59926403915789) (lf 7896026213243641315372) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 101163324604464) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792429613) (lf 882795691481890852) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1138699) (lf 878307491996762156) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 9298023803242437673012) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839151123) (lf 1152998479547695112) (lf 5839151123) (lf 5839151123)) (node (lf 132507124990184) (lf 9076680890955053170744) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1237015) (lf 1144019869408149568) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 112163608428616) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 1152999579327774732) (lf 1827019) (lf 1827019)) (lf 115457101795695841518534718)) (node (node (lf 1351717) (lf 7527046288075924013086) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 828739301008433164) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1153049057485979662) (lf 15906709733) (lf 15906709733)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 8265105209906579554348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 1130533261190987832) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590605) (lf 9076689887159191650340) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11610988677) (lf 878307492130979886) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573461) (lf 139650057355316) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443285653) (lf 7969669054559328321544) (lf 16443285653) (lf 16443285653)) (node (lf 1675403390463279156) (lf 9076689904751377694788) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 963870386419851410) (lf 963882476215304227) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548459) (lf 9372081006510169096264) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 8707691942095406694412) (lf 15101321431) (lf 15101321431)) (lf 141304358772929)) (node (node (lf 30239724199943) (lf 7084369466302363254814) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 1130538755930636302) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 1153022669609173012) (lf 7986864231) (lf 7986864231)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 774706001822973982) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 7379517380278345973806) (lf 96218744414351) (lf 96218744414351)) (node (lf 5167947789) (lf 1130522267014070342) (lf 5167947789) (lf 5167947789)) (node (lf 16175194347) (lf 1153049059096592422) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 12080930868) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 8855401025763917086774) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653084887) (lf 7305739390291907379208) (lf 135804653084887) (lf 135804653084887)) (node (lf 135805995245751) (lf 9076861042636729712710) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1261056277933637640) (lf 1080981571400237142) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12953559221) (lf 131955757547606) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 675618012652552206) (lf 876645) (lf 876645)) (lf 3326211)) (node (node (lf 12416508069) (lf 109961766567966) (lf 12416508069) (lf 12416508069)) (node (lf 15369609413) (lf 1130504671606538262) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266164902) (lf 1153011674626949142) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375437))) (node (node (node (lf 11208302727) (lf 1008913529518686238) (lf 11208302727) (lf 11208302727)) (node (lf 7583703087) (lf 8265105211006091182126) (lf 7583703087) (lf 7583703087)) (node (lf 16040648847) (lf 140754334580840) (lf 16040648847) (lf 16040648847)) (node (lf 1974385) (lf 140750776483888) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 900825483422752832) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 9298077853035035983936) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 8707836055084459556872) (lf 6510288983) (lf 6510288983)) (lf 2056427)) (node (node (lf 12819095695) (lf 16107462768) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 1130485978969063432) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1153012773601722382) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 1400875) (lf 131951999451166) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 1130534359360454692) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 9076680872263355498518) (lf 7449976939) (lf 7449976939)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 8265006130714777223212) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286921) (lf 138003205521456) (lf 5973286921) (lf 5973286921)) (node (lf 139104396091627) (lf 1062939679261065252) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 1008900885470511148) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 8265060178308352278580) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 7969633025762309292040) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 9076689898154307928120) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838725143) (lf 918844288233209928) (lf 5838725143) (lf 5838725143)) (node (lf 499763) (lf 8855401035659521736776) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 6125057699778824273932) (lf 2056395) (lf 2056395)) (lf 140204310388959)) (node (node (lf 10773348927598900822020) (lf 6715398556030482104350) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047669808) (lf 1130534357749841932) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 7969669061156398088212) (lf 16443613413) (lf 16443613413)) (lf 3457327))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349391) (lf 9371909854331165917228) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262138234951729288) (lf 140749836845083) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298240007368016167116) (lf 8707908128071660404772) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891447050372) (lf 963865988708352046) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 8855301946572114755638) (lf 134702322458773) (lf 134702322458773)) (node (lf 134154513055892) (lf 9076536749378697986056) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980549861) (lf 9076770969544670511172) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825393685) (lf 1080976068271767619) (lf 3825393685) (lf 3825393685)) (node (lf 2056383) (lf 9371909871923351961676) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 7969885229540465754124) (lf 17114587351) (lf 17114587351)) (lf 141303419248833)) (node (node (lf 10847144907794593103878) (lf 8855256897381701435422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 81367081902100) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 7969885233938512265236) (lf 7986798631) (lf 7986798631)) (lf 3506497))) (node (node (node (lf 13221798021) (lf 819744752982736926) (lf 13221798021) (lf 13221798021)) (node (lf 131404458746023) (lf 9297978763947629002798) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 1130537660177088582) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 972878680487821360) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288457229) (lf 1144013272338382900) (lf 3288457229) (lf 3288457229)) (node (lf 93694038668630720082395158) (lf 123157516910646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 7305793433487435923464) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 9076843038133824847960) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1220749) (lf 1135024766928781398) (lf 1220749) (lf 1220749)) (node (lf 12685058221) (lf 131956428636256) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 738668407435853838) (lf 942147) (lf 942147)) (lf 3482023)) (node (node (lf 15637880999) (lf 8855355976573503766558) (lf 15637880999) (lf 15637880999)) (node (lf 1630279) (lf 1130531059885998102) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 828744798566744086) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408215))) (node (node (node (lf 13355835527) (lf 10940039198) (lf 13355835527) (lf 13355835527)) (node (lf 7583834161) (lf 8855446057362144362542) (lf 7583834161) (lf 7583834161)) (node (lf 130855441318030) (lf 1130538762373087342) (lf 130855441318030) (lf 130855441318030)) (node (lf 7584210993) (lf 1062977062656868400) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161207443) (lf 918841539252813888) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9298122889031309770816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 8707908112678497615880) (lf 15101272279) (lf 15101272279)) (lf 14020088513050675216444)) (node (node (lf 1843359) (lf 1144046255204073539) (lf 1843359) (lf 1843359)) (node (lf 8523341855) (lf 137997836484616) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 1062927584633159694) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 7181033515) (lf 7084333445201925619756) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964805) (lf 137999849750566) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 9076770944255903072278) (lf 16040943819) (lf 16040943819)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3228021) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 7896107278036934131756) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 138005084799024) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 140748494602276) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 909820592747806859) (lf 11543273516) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93089501971846011145191444) (lf 117659824472116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443449555) (lf 666607514862911496) (lf 16443449555) (lf 16443449555)) (node (lf 16443662515) (lf 8781695115361749106744) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532435) (lf 1008916274136809539) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 123158724870216) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 7305649320498383061004) (lf 8389369933) (lf 8389369933)) (lf 9445881521099733975230)) (node (node (lf 12148056197) (lf 8264925058224903012382) (lf 12148056197) (lf 12148056197)) (node (lf 12953559225) (lf 137998239137806) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 747678905225494548) (lf 16443547813) (lf 16443547813)) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 9371954890327439704108) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679563) (lf 1130531062973005892) (lf 1679563) (lf 1679563)) (node (lf 9298226494919463764140) (lf 828753594659766310) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3154239495) (lf 11678277678) (lf 3154239495) (lf 3154239495)) (node (lf 9002839869819446395028) (lf 109963377180726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 8781397851398063046664) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980596) (lf 1153051260133146692) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5973155863) (lf 13691805772) (lf 5973155863) (lf 5973155863)) (node (lf 1126004373065187498) (lf 9371954907919625748556) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17114587295) (lf 8707836057283482812428) (lf 17114587295) (lf 17114587295)) (lf 9482770506746634698944)) (node (node (lf 11745419399) (lf 8265006123018195828766) (lf 11745419399) (lf 11745419399)) (node (lf 11953940559313576148996) (lf 1130512368053829652) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 8707908119275567382548) (lf 15638257863) (lf 15638257863)) (lf 3195205))) (node (node (node (lf 1543626759) (lf 900806791725080606) (lf 1543626759) (lf 1543626759)) (node (lf 1071952929991475342) (lf 7527172397661583638574) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713499443340) (lf 1130533263338471512) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114718443) (lf 1098979471933243440) (lf 17114718443) (lf 17114718443))) (node (node (lf 401423) (lf 918834390481076278) (lf 401423) (lf 401423)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 9076680864566774104072) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 9003074085033454960744) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302559) (lf 15033172003) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 139653010145376) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 7969732108252646506510) (lf 1990885) (lf 1990885)) (lf 3391763)) (node (node (lf 15637717129) (lf 8265105202209998159902) (lf 15637717129) (lf 15637717129)) (node (lf 12027736550504384708614) (lf 1130538756467507222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404873) (lf 1071939182068629526) (lf 132506789404873) (lf 132506789404873)) (lf 3211609))) (node (node (node (lf 7305658333200028598407) (lf 1134993975838007326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691405331) (lf 131953073193006) (lf 3691405331) (lf 3691405331)) (node (lf 630857) (lf 5239505895649074839560) (lf 630857) (lf 630857)) (node (lf 7584161841) (lf 1108015258624950320) (lf 7584161841) (lf 7584161841))) (node (node (lf 1243022085866012676) (lf 1008913531800387648) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076653868811560468630) (lf 9298167925027583557696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687688) (lf 1153051256106614792) (lf 123159866687688) (lf 123159866687688)) (lf 1153060609606975724)) (node (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 1130522262853320712) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 9076626824669780443150) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 11745452171) (lf 8855220876281263800364) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 1130522264866586662) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 1153052356557783062) (lf 1941613) (lf 1941613)) (lf 3260771)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 7896125292435443646508) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147913) (lf 1130511270958104632) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823917) (lf 8560172045895129923620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5167751181) (lf 810743601377476654) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740181) (lf 9371954894725486215220) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443400341) (lf 6124994647185017716744) (lf 16443400341) (lf 16443400341)) (node (lf 9224480056519836713138) (lf 1153055657374416952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 13422362691) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 9298239987019668127816) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 828739301008605196) (lf 6510338079) (lf 6510338079)) (lf 141304359002337)) (node (node (lf 125906229502117) (lf 8264952079822667284510) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 1130531059349127182) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 972858889278455828) (lf 7449944167) (lf 7449944167)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122169894) (lf 139649520484396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 1130538759554515012) (lf 1663115) (lf 1663115)) (node (lf 69826572574767) (lf 1153022670817132582) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671480971) (lf 1135002771931029550) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796967) (lf 8265060179407863906358) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 1071931485487235080) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 9002983994349209714758) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5973155849) (lf 1144026466477916236) (lf 5973155849) (lf 5973155849)) (node (lf 8389140541) (lf 139651667968076) (lf 8389140541) (lf 8389140541)) (node (lf 17248821471) (lf 666610813397794830) (lf 17248821471) (lf 17248821471)) (lf 3195139)) (node (node (lf 100617059360903) (lf 9371810767442782191646) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 140754333892628) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 6125057705276382412822) (lf 16040911015) (lf 16040911015)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 918841536971112478) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622125) (lf 8265060175009817395246) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681671) (lf 1130533264412213352) (lf 16040681671) (lf 16040681671)) (node (lf 140203773452463) (lf 1044942872669356080) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 401417) (lf 12214362166) (lf 401417) (lf 401417)) (node (lf 135802102669463) (lf 7896125303430559924288) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 8707754990291166740488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 9076870070726705397868) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777399822) (lf 1135030262339436640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 9372081028500401651824) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 9002749776382260445198) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 127554490237064) (lf 8855446048566051340318) (lf 127554490237064) (lf 127554490237064)) (node (lf 127008023060679) (lf 1130504672546062372) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145189) (lf 7305739397988488773654) (lf 16175145189) (lf 16175145189)) (lf 3490139))) (node (node (node (lf 598025) (lf 783720904101576748) (lf 598025) (lf 598025)) (node (lf 16308936883) (lf 8264961099116549947444) (lf 16308936883) (lf 16308936883)) (node (lf 794697) (lf 7969624018563054534664) (lf 794697) (lf 794697)) (node (lf 141303419363561) (lf 140753998102576) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147925125) (lf 12885450816) (lf 12147925125) (lf 12147925125)) (node (lf 4362543159) (lf 138551351017536) (lf 4362543159) (lf 4362543159)) (node (lf 1007711) (lf 1153056753664835592) (lf 1007711) (lf 1007711)) (lf 2089087)) (node (node (lf 1351843) (lf 1144052854756982908) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 1130537656016338952) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 8560181040999756775438) (lf 7315693605) (lf 7315693605)) (lf 3227943)) (node (node (lf 59926403964965) (lf 7896017206044386557996) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 1130537658029604902) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 7305658340891777351716) (lf 68727060930637) (lf 68727060930637)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p33778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c369507389661b52807c5b70752403a260c4c10a21403e20d900ea0e300a4837c48d0a2141b61d082cd2032411c81cd0390f8541ae22983cca0d3113c28850538b16414a833c161024d41962968510a08341043c250638a7a13da830c39f076d417e2d483d2a0bb06d436a5025a04a1e1282dc055207d416634b8336a0af14cc38d42e985c60ba419b47f38f4a208a3dcc8290fe615423a2c7450f71209e3608815103b209c40e50558f7e3f2a7e7c5af1f9d414e20b85e4a0a312cc15e8128a09f0e7c01783b6a09b07e419b504b805e409a824c1790b5e0b340d8504782f216c40d85045846206ba821c7c3207206ba820c7a50f8a3f2a81fc3a10b5a12d41ea503d8912138a81dc54109ed406e80d8784a03f20a480f50398fc61e0a81bc5bb0e123f6c2b28664a06b15cc2e85033a05a1742818c5d1205f0f4c816cfa70ff940ae0b18336a05308cc0d75027873e16041db50258f4a1f141e944e18da619642b744df89be1414270502389121372810c6930b2a15ba80fc7b7076d40761669008a0371e9440285cca03316b425d83d4a02f05947f742f58b8201a41f442f385e60cac17a5015807a3f927cec1771f3940260bc9008a0271bd47a9862ea02304a400880848ea7207c3a9500f89960fa2806c011001a048a805c00d024940262d2805d03610aee0cb8105056f0aec19282b69e6b052436f851d06de1c0c775815c950f14b41ec84d8940b14cc328871293f70e0479a463982562a1c1a289fa82570cfc19d833d1409049e0958019024d18d621b846c8aab18e42aa8634a00f1b7428b809f1f16182c107900590621e2e409878aa00711cc2358093019540062d185d09fff07a41214ffd8b32068a7fdc49d0a213fe634986b69fef1a4c7fac5950d6d3fce08a80ed05720c2a0e2c37b06fe07127f8c37905d93fbe07381249dfb090c36f8efc9fdb1644791418d82ee00cc103818c9fd71a4c7ed4fe982060ad27f3c08b01953f9604580ae9fc7039c04580288db31b8c37087348dab1b542af86d89fc306047efc5c303893f761b98f36907b0b44412c83d0f3720943cd4fdb8b761c243694fd9892603ec2564fd78da61b4417584da9fab122c34f4fd3830607cc0144fd18e1219927e7c2c303613f3600d856e9f9716c41e9c3a107a53f261d0806107a93f1e3ba8819901a20627e2c27b066d3f0e0c085bf0add3f06294846c9f7f018c7cc4fbd8b9e3eee0d78fb98f621ff27dbc41107ee2dd27dac1f104a52ef6615828f17793ece33180cb08d93ec62b786e50d3214427d7c4210bc920b61af83888e9720b43a587e70a753eb619f86ec9f57145437543b5873e0ed27d4c3a107a13e9e41387bc9f4b05dc0c646ed8dba1bb27d1c06501091bae36e86ea9f431b741a186ec8d2b1b9434a4f9f873e15dc20183b48d2b1a542884f9d851e15e401b818e9f3715dc20385d09f3307c404880ca9f2f1acc37c4f958a6e0e0c38c4f899f1214ea7c9c3bb08ad3e46371852f0d9a1c5a7c7c14906ce04340ae4f6b86be3daa7c6c6af0d5215ba7c5c3450c161bc27c4c38d1f0f1fac3f687ae9f0b0ddc38c4f838a460524087815b1f0312fc3a0c74d0ecd1bee37086f90df61a4c2c7856e8e7f002c3a0873e9eff007c04781291efb134c2884f7b906e1f923afc8250ebd3de61c0871a9eef19b42cf85d29eeb15e40c64f73893614427b8c2eb1eb13d5e04882470195152636085490ba1001e00380011ead3dbe14183369edb09ec1774f6982c23da40654f6b867e0e327b4c01f02493d9e41387fc9ecb039c094471b8dc61c6a40dc3a702fe013c01447458e8a206a7b1cba30a213d863b887fe9ebf166402783cc9ebb1f8c3dc4f5b82c2048c00f80ca8ee320a43b84f598d261b5a3bcc0e9066d1d263a487789eaf15dc2e88f55900e0eda3ecc80d0fb11f4e19481548ec71f4c3b14f53886e115a79ecf3d0ec53d4631d82589e9f376c1cd8dce9e9b1b8c0e285bf0b861c6a7a5c6631e853d260c081c49e8f03b40914f4581ce048a7a1c43708e13d063318f3f8192096279ec8390fc93cee08080fb00513ce60648f3783e2096279ac6e30a66198c38c4f33830217140e24f31891212ba797cf2f0e3e1c8c59d4f2f96621c7459a475b901a1d6a404c81f10113cb637086fa9e5720a43db47cd90721f323c4c82f0f113ca677987e68fa720e441547d18fda1f4a3a6c74d0fa13c9e3dc87e30eed1f5e3db88290fad1c5637187149e4b001c0008577076a1744403c7b710521ffa1c8c5510722201a791c5e90c613c860f882549e3f16d42f24f1d83e218ac0ca8220902316ec369474f8e9e204278dc83710553c6617b833104b93c5e0c18185066d3c560f882249e271b841ab862d0df93bfe1ae8efe9e233c041c54f0f9e020e22786c191069e087a3cac82f0f293c2e1d583ad0a213c2614e8f029e0f18041074f0584f63c0e0f8834f066d3c0677987a89dff09cc16847f18ede1ec6413877a8ea31d443d8473d8e7a1fc42a84efd8e0a20fc3c7c8130f1d3bee1c083730e651e3641c878c9df3039c0144ef7891212b277ac19703c13bce417882c9de305241378361071a057c777c7a71ddb20e43b14eeb90821dae3f6876a906f20e441b4ee9869e08821c8c8270fe10e3e1c8830d071d3b9e0a4851f06c20572772c2ff06ba0e3a771c43d08d5) (ReplayFast.packedGroup 6 0x43ac1fa8d549c37386c06b8e1ea207043c1eb4e1b9c36440602190ff80d2021287ec039204d43d606b8e089b7f016c87a8dbe9b8b37146e090fb8b4619dc87cc3d3205a174a87bcdbf00b2370c87ad0211b8143ce16090caa1e309f40784e2b8cfe179270fce0b07ea382270ec5b52105386e70d80691fae387c70e84031c5543be1e68595095917563fe85d38baa15142e950ed8b2242fa875c0691fad43a629b816a9e3310ec04b4e2186f23c6268dc33105ed343e68781d11f4601940088129057a38847eb803d1a36432c68e8d4c9a37346c6aa4e2180ca343c7eb8fa30086386c81d8e2907da3882869cd5507da354a687cfa3007a010c01590d31a1e43a46ac8d551a02354c2d190811e561ffc86e86771a9d43a67d190e7807a347606b80d11a21346e0688d169a1f01947d18043007a004409490d300560fa47f990db0b3a343c6ac8d011aba354c33590811a2b201c86e4d0f857a434c0688d1b1a1e347468a805920f619ac872cfb921b9434e86b80d11a36100c68a4e1f881a100470f47c5a1ba15dc01c87478ffe038e7959060811337ec04490cb1b260af47b24089a1a60e846a78dfb1a2205e47e590cb011200c43e282bd0e8e038c09450e39dda057280bc0e7202e00a4870c43f08e1429602c90a4a1bf16940d750dd8aee173a86dc5bd07d143666ac83f71aa9435e6ac84031aa543566ab840d1ab138c633b866f1c61432e7e590a1a072411a84bc5870bc942062238f9e9c03434c6ab8e0b204238023c2c7851f9541b62c883cca0ab168c33b85d30ffa3e9c1e98fa900b6355c25a8d60a0871414285846c9b27434c6ca8d3d1b2640867e585b1203308c43c2c7c50f0a06ba70dce1b1c460fb470e4e1b88020fd470d50118a5218d2803c80b0c893fce2e283e89faf16dc1f44fbd81ce3fca7bfc0171efd13862dd84e09f77170c7eb4faf80d640427cbc5a51f793e2e2b990969eef16947bb4f758b52410a7b4c06120a93d6e1a290069e9b01ac7ad4f0780d63da277fc1811e9920e61a28f06905f01c47dd482187f64282409c3a720412036030906c8ff70e8480c47f980c242023fbc1771ee91fd636e8f8a8fdb1b847cb47eb8b163eba0acc14902b1057e0a4815e8de71b74379418b82ee062a0c7c177031d0ec61cf83b087670e7c1d943b9873e0ee23f1c2fb1dfd05760a4815c82b705240ad41b382f206ca0d5c17903550f561d083d4835f05e40d741ad82f206b2380c6df0e011c1e36f87068e071b7c38146ef8dba1bba1ebc3a107ad1bc636e86f08e0b1b7c38247b3880e432a3cec7b30f391db63d9876c8ec31ecc3b047a18fda1e823d2c7ed0fd51d1e3d2874680171f8c00547c38fc61f0a3e4c8130f911d5640987548eaf20bc3ab4743905e1d0a072c82f01c91e8e41c87a28f2f20e43cb47e1901a20822a8c7fb0aa11f7e3fc85508fbb1fdc2a847db8fea1542281c7e10a051e8e3ed85028f431f7c28147578fba140a190c7a306411d0e3d0832081cb1d5c072400b8e86002a3a3c7470015411e030904685eb0ea417a505b87fa416a0e2c18103893ff60bf8ffc9fab1b947ea418d8afe0632502c6e314093f2e0308fca9f0b1b8c7c24f5780da3d5a34fc6e50d3d07ee0c181fa8e271b8c38947178dc61c5a38cc6e30e31068e0bf81a28beb1b9c2fa46f98dc21be237bc6e10ded0fa61d483e8850f061414346fd8dc21bf21e6c3a7079942662999098a12317048484f9186fa3e427cac6e31f293cce03a8f329ebf0e9c7af50d380b601846a650d186620cb417743d18b460e8481983d0a16f122426c501f880e407a809c4d70b820b7c7ac41b18b4a05e485b81b08453163c809422384460c9c11450cf8caa1a1a866c6550d15432e01c83b6a193168485b901ca18f10741d484c905e943162f4862e9ecf055c0ba477b8b461dec7b39000a0d716448354f0586f23c127ddc0e71f751e163d28784a1871c2436a47bd86fe05d23bdc17907421dec3de81b120a20f527ddc2eb02513dde0bc8f7704663eea860c39b02e942fe21b8458a17b018c0424fdf8b763f7a7dec179046619b47de50bb9f72173a85cc5e91dc540962d19024a03f00e480f8f9aa16f3ee42e850b5a05a173a859c535216310dc23543b7873e15dc1db50a78742429a857c43d0c5d42b60bc823b035d407e3ff839f0aee407a83dc1790361417e0bc85a520f5410e0bc905f0476410a7efc7090da1208e038818105d63f7a402c5a307a515262d2817903621e143d2880510461522855c0c1005142a6229862ea14f12dc1ea502982f240a2852c5a52089428e2bb859f0cda173a850c5752001427e2d1902ea13b17ac2884f55873e00bc7aa509b900e400284cc6631ef1425e33985cea12b1e142a887a50ff5403e039900e89331264288509388ca1442848c3a900e6135c1f4508f86e20bc2239c4370a2111be237850708e5207e2c086a69017207c405508d84762932845c3eb010942260b08124a10f010c042479f90721e7c19050538b6e414a822c179208942162948542a1071a4c3685055896e0e842d8905521030b04823507f807e02123f9c6c10fe61e1283cc06120f1410603090411f9d415681c83d49053142c28384d88f6f1edc414806120a941f601e8084a0f70b040d8506b874e01248355079a07e40e47e7c1791f9d41de2f3860ca0eb)) (q (ReplayFast.packedGroup 6 0x3cac0e48d5e80af443469d803d00ae3b1c03485d51db2107c04245d580ae3b1c03485d5221a34ec01e90191c9202146b0c3eb1ac140666fa91111da5015e6fa85d51b12015c76984b7203239240e88ed90392168c1fd8e3507aa15e482a501980ae39dc2d89019222917568868d3b1bea3b4c8898e3522360fac84d8e49039a074476c85790baa3b1c02f84b70b460f5482ad02d200117560c083eb0116018c01e83a90832415475a90a70b3e3b7c68a82510ba9426e1f591131c6a426c7638419083e3ad476c90550b4a429a84dd1131c6a16c485a8e1f03b21ff476c85792136173a88dd10d1a76018c83e5115896e0fd41ea4e2b8b6638aa889c1d3216944366fa8ed32226362488a910ca2330104042510d80c6443288bc5851f4a3c9c83051159da60fac6fa8e772222392409b8e9b03a6076471a8ed9006608042bc85a50fee1dc43ff86770b9d444e0678e76a223073485a510f83b23a6a886c085007e04c46dd4d618832358282fd08720be01946fa510b8a5a3d0a87dc52d09b142d609b8e9aa14f00ec2bc85cf0ffe3cac3b883b51f4a110c0fe9014a13719dc73b50558cd63dc62338ede9ac33ad46c48d571ced357e71a8d59807641826abc5a52169355616d882f1e65354e2d8806104661e126a1c6250d0d34f62bb909b1b8934561288d018b7e3d22417c1b50192049a410cd151b89175601480cb05020dec178454789261a6c07840898a8e17540448d55083e356420e84191aa6355c1f58d4f01ba19dc68085d30ffe3cac3d9814f1a7902262ea80890a8e0fac0e881cd1ab2353c2d186770ba61ff47d3882f1aae35444108d429aa3017c85348219aae0fac4109054905f151c2ea882f011134762e18f70905f07446ac84231aa60fac6a786770ba61ff47d385a307d6001c1e948219aa220bc6b045d58112074468e854707d620842118d5f0ba943e610c901b8bda406a87bc371073943d629d87570fcd357e02d85a307a63e9c3fe8d5f21cf19dc2e94d5f9b7e381a410cd1d00b6151c1f580d71c1a382c2d183d30f823e9c3ec87fd0ba620842418d5f096a13b2872c6770cd6384286cc27b0561435e0a782b69a3b151c68e841d21e9347604481cd1a3943261418fd49a3b347487a501783f215ba7bbc5050a1611c268ec5470106022403384191a3a035c7054d1d9a3a035c7bb4d1d8752060406b8d1d1c1a381c80b90c91c2a1684869d01f029e365280bd0171c2236542cf901ea1930bac41186630da9430e2ae862ea15314d40b550218be2406e04681fa8b97201c2e54f779b8204dc7024f758736389e29c81749bff139c5a34d93888a3e7a6b1c43708a935761be83369a9b017482f40898a8e0fac0408089084e107c0ec8d5d21a635326aecd5d1aa2355c6aa8d63026e350a6b1d01b1aae04a40738d61827a34f26aec0d71c12382c70290f32196370415e812901ce04f46c94089811235642eac0d71c1902262a3808907d6357485480570baa37ec87d8dfe8bab015c2ea8e09101a3dd48658e271c220af48104d5d87d6107420c90d71a9a353c6a9805d1eee15dc6ae90c90362358415e90c31ac5435e86980570b4a17547058e070aee3e6c86481b10ffa385415e87b1035e08ec7089021a186385a044c0890a8d389e02c8e272042385285ad0a50cee43926afc66b0cee384470a8e131b86385a044c08107d6357c04490a99a9a353c6aa90358cee401c2e94089a1ee02246fd8dff0cee016c2d190f8811301642d285d51c123f2c7ba80891f4e38443fe85d30ba240d433385710aea15dc7078e171c26381c2f486f52151357e04083eb083a106485a8d431a9a355c6a985a51abd42d685a90d381ae37ea85ac5d51c1642d470345d5a14a19dc3d885d4a16b169402c85771f36407c0d887fd057a1ec48528dc11eca3652840c14f012d40ce1e9866b2169401e3fe8e1f9f4e3f2a6afd01f1a7a039c09482bd000e357a700c6990dad36fe2d183d30aee40ca6afc5770361343e21b8f928a8f343c6af85471b7e350c0338ff31aaa017c0e881cd1ab235446a785a30cee174c3ff87fd1e563e9c1ea84b71aae41f46808dc51aa604bc2518d3c9b7f151c0e88d0f1abe151c6df805700ce3fcc0e690f501ae381409b8e009c0703f40784e019c1a382c2d1907d07a634443df8fa71e561ff46e28e070942384c6fec5750ba1371601a90809b871a4c7ef4dbf80ce3fcc6e1805b1b89151e6df854721d635546a68d0f1a86357c0ec90d29b7f151c6af8d0f03b2387c6df90071bfa04dc700903b1c05401e02d902121e6381270fd0eb21e9151e70f8d0f1a9a357c6ac85471a9d356e40383b08ae741ec81c83d48a8f350c33b85471aaa16947e580dd1f4e34043fe90dd0b9e354c2b9906b1ab5151e03485a500ba0bd486d8d611aba40741198f970efe151c80350d3a1e6354270fce1f1abe343c87b805701ae38347048dfb1eea432c7e5880d1c220af47d38e150ffa16ec7ac8e131042380481d8e16a0370af48654e1f80d2439c0424e1b8a6a0dec0b54d5f9c3e357c6a680671fe6074486c4d5f9a1e387c6a18e1b1abe43ac86984a31a7a07640978d509abf43646ac90d700d20bd486d85a5094235846ae8d5f059a19ac2ba901b2011442619182f6a20f010c882c58b0799435632a846e9c3f386c81d80d71c2d386e70d90d51aae) (ReplayFast.packedGroup 6 0x46be1ae82cf071646b63cd87aa8bdf1b9c2f78510a357060c0c08252a353045c08e8028a34f122427884aaa34b07dc12c51a3874e0eac22a51a18c36183c2b7519f8d561ac42b7519d814600a28cdc3590dc2188421b86fd1ee611528ccc155094e11728cbc5d707be10a28cac0a902a93cf60af82139e7a14ea106c2130622083279ac4890a5a0f642788a8709b61ae40838f34a3270dd41c18738a32310142018cf2a31f33642088eb2a31b06d412b518b8aa6157431b8686a3130d6437c5187867a097c8c1518580de138a12dc5970345095e12d832d04ad460e0f4820ea303188422a517f83c645cc0ed517d836a0bca8bdc72322f3194c8b8517795160bec55b5175a1a209528b9c58d034545c61c08718a2df1e3411e516d83d209847ad516b892203c28b4c3e50c69459e1a68f2ca2cb0dbc2928704a2c7394c37a8e56a2c310fc04b515f813208228aec5170de1456e0588f50a2b31e4412147998e861e6416747918ed61e428abc1b504a945562cb85930df9454e30585170de545461ac8f2c8feb145c3fa514f836e00a28a6c1bf1fe1452e00587dea2931b1436591478c3e184c2b747d186c61c0a25fc7d1097d45160c8827d056144961ab9124a287064415851418c7e1c1289fc27b056944f678786eea27706ec17651399e021bc2412c2d1104a1c0a89bc79b0ecd44d62ca83cca26720dc3825131850244be24680f0a24b1ca4892512d83220aca895c48909b544a61f1856ea24f01b401451258c463cb2891c36f0e064486775815ea23f17dc112511d8d7e2d1a88dc2b9222b0cc41105113865a0882888c37304b1125e24b8510a21f1afc381510d82220b423e8c7d1108143ae10f81f50c5d42d62548ef9809a41b26e5c58f0d6e15943174cb3820e1ae41784ca5836a094a64fc7550ed101460288ca500c2017c64f4ca580a232cc02e8ca480a3014402980551b9500ce2c280329cef107c8754cf580d63be202bc0571cee33d2853c5b1035d426e0748286a1273d8419b4d1580da34523dbc47b0f6d15ce25982bd0ae5417e2d28f9aa0a31e7c81ac787041d1ede3db83b4a06716146ac5029866e3f8e34b82869f5f15e40194f9d83f60cda7b0c5f103f53b8626584151fe5130626284c09dbf08ec86f4ed988c211947fd4e7781be39da763c59f20653ad61a581549d3711848494e498b5640a26c4c2911b1137d62c485e49b7716141da4d898b06063a69ec4390be934ee13d82f080af015c69d8d3d1d8e01a420e907c9a7b36ec74d8d3d0b46362269ecdbb1d3634f46c4c1d91db134f673b8fe31a7a019c0318e491b1242943d887fd1da534f669d803d010a3f8c02b8e7707d6108c75a8ed31a7a37d43fe4ed38cee0fdc2e74d3b9a76037473b4e3580b21fc48224df59c3e392269ec4031a7a39da6ddce771da639246dd85b10b563b1c76f846701ae36226ddcdf51b7500ce01982011f4937d602b8df51c6a160c2c28f9c9beb3d840eb8ed89b773d8476c8ed31c923ebc6fa8f710efa1dc46dd81d71c6936ee02b90511d6a12842518ee11b760a4c81a5051a0be015a7d7cf611db239dc7698e4900ae403c76380611f5e3624822877d0ee2414475a81d71c6a417e82a803b1b76063c14884a51dc1415601c828f031d41467b08ed900ae12842518ee11b76075c1498e35206b00dc0c74faf9ec23b6402b900f1d8e109c7698e4900c2019473b80850056010401e8e351a7608047d2876f0f623e9c82382bd1f5e40c625983d69ee30174160907a9ec339dc7698e4900ae16947b08ec7083a19dc7f185cd0ffa1ec48528f711b1201742338df51dbe132c11981ad057a3eba7f1c0570aee15d47ceceb509423b827b8c5a5214a06bc6c482331ee13d861fb80571ec23ad42508ee10aea108c7698e4900c216942e887fd0f62417a7b0ced31c9201842d2857707e240c2769c0571cee074476c8ed307d610742118ec71d6a168c69ec6771a7a34ec6df805b1b12429c7b04ed380ae072471a8ed305220a3c77084a51b753b4e0e88ed91da6019c0424ed38086010475a8ed31c693d860e48e349da715dc73b803b031e1dc433b87ff0806174a6b0c03b07e2063c7b090009abf122483247b380761614830828f0bab1eec3a4818e80af3b4c73b85d51d8e1ecc71a80570056010c01e8eb51a760fbc100911680af015c032908b1da6015c2ea8ec70f66357c76c8e3500ca3e742c28d609f3b357c76c8e351f3a3f8c75a80e7007636ec83087bb0e92063c147910ea03301842d89028a00f387c3b74fe380ca3f8c3be87bf03a2392403085b1208e41441ea4fe380ca3cac6ac8d619ac23ad27cec0651ac310940424d5f9c6a168c1fd85791abe3a6c2e887ff0ffa3cac3b88fa71f3a36ec6ac8eb51ac20a442538ee09ac3063c00083d29abf15e41fd85a31cee07347248677200e173a3d9c5d51d8e3b4c0eb8ed90f66072472447b387f640d473b45d59da639dc2ea802b0086010401e8eb51c6a34ec1008401222d175602b8ed30baa36241d480651cee357c7248fa307d6106420f8eb51db215dc2d286770b9e20843ff8d3b1e56022c85387b31c6a36ec0bf8ef89abf019404281810752019473b83eb0832107c75a8ed90cee174c3ff8f2b0f6637146dd8fe31a75175602b8e7701623e8c1f58419083e3ad476c85771ac219dc72485d30ffe))) (q (q (ReplayFast.packedGroup 6 0x48241c18e010e354afe95e833f05f20e3c3d48789257d4b26285846aa5870d4413d92c2887710e421d81faa58f17041dd842ca563012495892c69eff02bc7f28f7f02d54b1e8d3842d0b821b5a962c6e31ef214442e08699099e1b5a961c3810dc61b2c3629016a583012421950179e2e405c19b52bf94e228cc59981e924954af6131826913e94ace1af92b2a57702c48748257020e069416952b984d249aa8a4c6510a660df48a4871aa557178c3455137a26e0b4a93ad2ab24e94ade35086eca55705d4328853323aa0d3c3718383242a1c6c34092b7215211bc16f83d907ba404c0c892aaa56f0d3c78b80bf018a03240b0830503223f840ef808300524ad613e80f9225d4ace1ae8a4aa56309fc34992af82060ae2956c3811e6d4aae7de8128a55309fc19b52a7874e0ea421452a58172057a2cdc3c10d6a166a951ca7101722782950c5570aa61b5a3b9c8090ee549d63289274a53f0f7421551d58756475294ec0711dfd4a6e8ed8f8ea5333c2c7e9528f803e04a291bc06321d13c2629b817492572bd417c833f251e17dc39d892b0aaa4a441c787a91de61bb435083050776040c8d384af02ea122c90b92371f2924ae2fb833f05f23c241c787a91de61bb437886a109f2145c182819105f20e3c3d38eed069e497c495492d81a23492495c92b125a2afc7c78103139a0ae490b8f9504fe16ec2f486d70ade16448d34f09867e0be4371826304de29bc1828381159a3c241ae838b0f523bcc378851725313c260f8834f1e12087a94cc0ad16614a3e19f82f90e764a3c948838f0f523bcc73c929922ba18049328a20a5334a44518926b24ca2cc294bc3bb08a94a5604881faa52309bc1348a30a51f0cfc17c83eb251e0e3c3d48ef325214a4e278912aa52306441a781fd242639e411182211c2e05d40a7818303ea15fc90b8f950572062c2dd86a110261ddc3778e611eba145c1d8528f869e098c1378a6f032248fa946c53707061c6a40cc6a710321f72945c10302a94a261a780ad02aa0aa41115287829e0ae2942c65f0add4a0e7ca8174a503098c7b5527f8d8a15ba93ed21502e9492e305924aa4f7485c0ba52798ea20e2a93bc65324eb178c34352738a46057a938c35524df02b4112526d815a42fa908c0b9242149ae19f87f51eb620d418c8751071949a61bd8336a4cf064490982b0a4cb0eec6b152638226148c0ae511b869e064488d52618a16115292fc34f020649760568154a2bb17fc8ae525b8332079292cc1f71949495e91d8254a4ab040c15b5253833215ba928c6011cf1493e373924d8bda0cda925c09f041d4926121878d0f4d491e0a782b0a48b191c326856ea48714b42385241869e067c91fc1f1044148f61ec84dea4771924327856e8f6f12043db42d587e20b522e5c4130b9547be1fb91ee9d8f0fdc7634ed38b463b4a6abc4031aad36fe1f88dbea2830db48a050ed886e43b291cc575238947c62c191f0a36b148c8da512d869e44b2844c06b21113b7e0298edea22f00ec88b504580b24112072c14b01c948ae292922aa21f0da488752258a523d0a6ddc03b1b75478e2dd91e2a14f0184853504b8812412a8a9c0651fdd3e861a291529a3b133468e4ee180e63b823fdc05f0ff53c3e7878fa0a40714d491242a78b26480a074c2a701d1441e21291069fe701d47f94ffd809e3ff291bc5bb0dad48d61b78eed106e1494915815d0d72041c26e52338702197c918c1b91e4148be7af906b043d48b60808154a4570dbc3815229836a3fc2887c521221d489e19e8269070d48961bf80c902d5488e23585110b82133c1f452218a3a14ea876d0ed08ad487e13e9126a43b06e43278f20a4371cec4fd4ee7821a3b9a70dc11f1c353e067c0815c8a0320dc38287010a020b243cf52198a46043c0ae4f7b8a763dec3814ca586f2329290bc53707061c5a90ac6511f29484e198832503220882893c25504b2022c8935115869e44541595211821a0562907c4ef0a8548360368fe0a4134824238520b8c5a3cb2904cfe700de11aa903c2b101f23f4a902c19103c943a61c190e8863f0c7c1ae8387057f0afc11e5203808e08740d15201889a14428ffc58f23910b562bb8f5520010b4e16a831705a503a60748fe2a1bf014c86f45cb8aee172c82551fd9e5640ca8fdce770a5a107c883848908e547e621b8d5ea3ef01947b251f5821e04444d851f389921b528f8c295031d47be0308ec681c700ec07150bba17606ba8f6c06308d91e160308784a3d741f40ed51e9807616147d24fcd803a3f328f3c46704a51e162d88784a0ab161482a502fa05e37f28f2c5770769478e2f487090cfa1992794cf290de14786166881f89722b223a2c745103d475e03191d6a3bf0fac8304821880620828eec52502bd476e777838aa3b31e2c3d651d780d211b2851c3fd1ed13c9e01d858500663c9c1da4747807615e42018747214547561d4846aa3a7195412a51d188ce09528e7c21f0aa9448e29291229037206c0ef51cd8aca18da7cbc0611f2d472e02a83d4a39317a47e151c782fe06040ee442f874e0ea421751c58b4217428e1c2bd208d47062ae8636a37f1e0c3e183d6a37b010c01f84aaa377145479ec51f1e7946e61d48474a36f0d841c551b5821e056a3f6c3530fd946ce308861d0add46c62c8858f095143561ec80c921a9) (ReplayFast.packedGroup 6 0xdfc79f5379814e087a9bbc10d05a1062e0c58b54a6eb18ec66181d90d154db603c807f03be178c58c536b81324a2a0c5c1a10dfe1cd41b18191067e199c0fe828926e24b6c9b5838b07d6178c3d3883726da385c739857903161dc43ff85cf0b42167c38053739e1a0cc41585371860a0d3c0c8936f84f64b320d0c28903424daa9b6c26314e14dae92f92fba5f62c5a9b4c06321514d9e296837d0d9a4d4a9b2c37d26014d8e2928f8ea6c3410c26d535f86ba0bfc1c54fc79f8e1a9a9aec53707064b8a9adc27d01ce0ac29acc33105714d5e19f86eea6ab1b3438d53538ca21c6a9a8c78b0ed14d3e31f9158a69b0694179534b8f4e0e3a9a4ca71261627829a3d247066d3cfe32a8f3ea68b0c441c3479d8f3a0822383c6b90c761c1a9a1c19104454d0632f8f78966b180c59a5313a30e0cf43c49312a67f0e3419e8a32965311ec594533d85620cdc0c381e704114cee0fc9260a6734b2426d5337a44e47668ec9186a66b0f6421553339dda02e449584ff02bd443619b90e90be24432998cf0b0df54cbe0cb82b0a65b061c159532b8702197c12a85c325194bae35c9098a5c74bac971928ca603194498053298e3a27ea993c5331e854c9638e8b54a647188479653218a661944904531f809212aa93cd27910854c761ec846ea43f0cac198921ea637194c7bf5319a4564c5e775815c996748ac659815ca62314d432a9310a62b142c22d53138f520e32988c0c91e854c3e0c2919ca5ff0d3c97f515ba2ca456c8ee530d8dce07d419b492b82923bb43c6892b0f3d4c2e29292a48a03140411f530987b210c297fc19125fd4c1e4ef88391315457e1a886dd0f121d0c138915ea60b18040f4820aa5df4bbc5375303a2ba297a980c5330e31457e158818722be0552976c0c525d94bfe15882b724261a8497ec5f70dd94bee23b8b32a4473d0c21b80c524454be61b5815ea5ef3bcc37850ab818e42aa97ac27d1e0502f606180bca5d31b34178527383422bd27f4c0ff23291e760c382b08b3702e41b59272877b1e7441a41a1834205d211ccfe7001a3f920d0c1a116ae2a7434c83bd0b36194494683830a6e1b8c1a88fe904720cdc97485c107b24bd436b52e99dc611bc886c0bf03f508e696d92bd07064acc19f838b0f4e1e5c29b8651251a4bac35c86dd04e208e41ec846f08d63d3428584f109b53fa61c185370ca24a348ea910d1fd2175c9744fe98dc60d4419b8f171fd14b3608182b09fd307d432892f5228e3fa42b7510d86a20e0c3718f170a6e194494692f70bae4b3211cc23922194bde13f833123aa1b5c8a383d904423b8c0cf856ea5eb1a4c387510d94ce443452542399caa301471b82390f3d4b7e1dd91a6a48f0d3c10a9246a59b0e0c29b92e8a58b48247c9514986be3dac0f4916f0f4d166e32881750a6e4a3436586c523aa166c95e8a3324d62ccc21b92cd252d166e1be827b0dc60d3c78b8337229207d493f85dd033e166a79cc0f901fe00a20d0c3bd153a2d5c37183810ca606842998f3921313dfe2998437258a11aa79cc1751e72435406492031e8611bc1ee8351020604a40aa80111efd4b6e17f8acea5a73bbc0ac5283866209520d0c3bd16ae1a6454e8653034205d293dceef0719068629991d5213209ec1c080c9240611c4175811b022a10fc12e83512586060c01480ff03420ac2896c3bb08b93fa62ee86868e231a84387c3511fd10ef634c8a9d16ae4b6c39d92830e764b9c19f927b225a4acc1c687a91de62d3c8ae870f077a4b4a387c6e30e221c3c5a792e7067e4acc1c687a91de6457496f8e5aa5e717a411052df869e05d496f80ad1e16055407c80ff259e0cdc7e983dd018a18d2967c34f06620a8c10f512da4f61c3c388873b25ce1b8c3628b4f225a4b3c41a87511ed627d49358601077a39e2967d2e7067e457496a83bd87d6155479185710b260ef4967512d84f616ec1a78f17066e07d48968f0b25e31ad42b752ef8172277a93dc73b24f54bb605f8028a5d7208c77f806d21d14ba60c881dd03ca020477f52e784c609bc53752e5834a3db2971cd151dfe01c40b552e183ce0cda96fc2ff157d4b762998716a5b7486c5ab52d986620c9c80b52d786620c9c15940bd817a00a28dcc3ab23712b16562810f13594b5673c860114654b4e73c8e5b0c024b1a3a2c74521f94b4644788910add4b3e70b8e611b7600ec2ea52c785fe2822955c601144149d61a7810302aa087415b5261887a17d28cec27d005141c61a78f031e2e09fc2b746998d322bd2700c3bb24c212a2495c23d058e056234ccb57153a24ac93a8e0120e24af42fb833f05f24b3c308861d0ca24aac340838f0f523bcc37686a102ea0d44371853707064a347858f1708764b1c04180810776040c2578155091a467221dc3511e2e3c2c2b7827f0d320cdc21d8510a59f41c495e85f7067e0be41c787a90f123bcc378851714be2884081918706a24ac604c8154a0e341c495852cd92b225748d950718ca641c2965c75f028d49fe365927ea0e30e0437183511e2e05d429b8f0b257e4b2c0aa8451014602a483852cb86a23c5c14f80ff01f20cdc0fb8028a57f06dc0618256a563194c1c086e306a20c142f1810302ea055429b8f791efe020c0cb92b09c032d5c54e892b24ea194493b92bf060a14cc21b846b07b60f6437190bf0a22)) (q (ReplayFast.packedGroup 6 0x1d0c3c78271047a0b246a4858f249e18c26a4c26103d24f84121863b0d423e846f28f4d1a9235dc6ba81270c0214b426b93c51661508e05c816d27c207a4130837128321da43c78243277a2d6431f8b50a77b05b49f08371283202e40f4826102921b741a293a3021a0afc9de508f94e629d453783450a4a0dbc30086ed10563bb441b936302ba48ac52581070d72423aa10d3e913e90c863b58320a6db4db49fa519986a246641ce832b0e1d083604f860b0419507e3b393ef8ebe05029b6c26114e146669f791990bee29c41a8816d27ea09840f4936d13c60d1495b88310f164dac107536d86a205b453891990bee4fd4350936b017207a413093e1283e2d6498587650ed21e243aa878f041a038411e8187034a4db2a0fc345041e1e1c3c58eed1062057c27c86f2a83b07740f280671e91506e1a8936aa8334c2c9088ad2a3330d449b58a7106a205b49f2839d06560dc45aa818b14660d144f0818b0d4250649f08a3303d209841a893f10f0e08240c382b1029e4662a0cca3303d209845aa8fa11665505e80d8336993f327c070541584c6098450754138c421bf2a08c8410ed64862a07c6e123f1503639587eca8170694177450186da1e34280514b86c60e320d3c1a9034e452aa04c06b0245501e0f48208a65b09c49968208a80b4e148fc8a26a80714c40b554018dbe1b745ac53ff9e020e329fecb57169e0db431f8242a67b09c499e4fa1868a3e84802924aa7f714d47a153f98a62047c0b553f78b821b4a9fac18b14654f8e36f93e2a7e70d941b68ad2a7e33bb4999930b15a5423e13d908ea7df0ddc98053ed8b861b4a9f5c6010dd94fa651b898b274228c29f3c26704c228c29c5d3c3261606949c552e184f64f0c98581a50ed21e3c97053e586ee1c941ce53e3a6160afe3b287690e861e3c15f53e186d60db44f2507186ee41c29efc50f012610f47ce538b8f2208f2957c58f0b121a0a93ac4710c9a15bc8d9859508a948ce28684aaa0e31c949804f0981b632320c5c34f03161b849c593df23121bf431486230c2e49d439c838124663c24838527583160d3c9ef86fd0c2e188c314918903224e2c3709275060a1ce49f0853726ba464c7858f17255e14dc0c8834f04fe09f414f856f02aa4eec05380a103be484c01453e1a71605d293ac18b069e4f7c93a86fca7bf1acc0c54f099e123c2a9ddc5b327754f761d683a7095d3e062918f80a533059408d811525314f6e19882a504414f6637092171f2a14dc2dd9330819b033465d53d78d661bf29c5c18b069e0c249c5839d03224f5c37a92d727120ada9ebc18b061206443599114a7170644184834f06560cb49c553d58e56188c9e9d11307394f461a7819d26f14f3e39087eca79b29d49e18996a79716fc33253c38a4a0dbc13d82ef246e4c6635c810726314ebe0508096a71b18ec8b252cba5961d9a6fac3db08dd062e0c58af51bea0e4c6fa832d06560d3c9c6539fa28e4e76930856ea72f2c5c21b93b6a71b06449c5531786de149498b91649beb4e741849397030237d40f881911e1a06dc4ae938ca72f0c249e1536f86de4e5a9b4c46709bd48de13d82ec9beb062c6fa8af4a427019491b4df5861237d2903cda3025a376a857cf99066d37d60c5834f1bea23dc47a92130322481c13d81bb056203fc85752079bea05d46fa92130322481c9cf52139bea06440ed8175240f4ec40c588f511ee4da4857c191069e481a82bd2ed215137d61a793c303224dbc0c8834f073a3ccc9e581e50b723d240368df505624ebc0a782230d021cc429990ae9beb3ccc0c893cb03ca16e47a48071003a0cc413f92131e1a161c34091c9029e0adc6fa873120ae4a4e36b870b25254f2e0c88181069e019c9d88f490ac2481e9c68f0d0662481a9cfc1e50b724e7c7a453c981fa4bb2681cc8b01b6340a970cb9725c208f29e3c67f08dd4ebe1a793aea73f01b49cf4c7b9916034463d53c5886e11d29e1c34f073a06440ed81dd03220d3c96693b1030a0cc413e92131e1a161c34080ad014218bc2b3855d005202042f253c180ca048a9dfc5d90add42be2368635215d32fe645823b197d4ef66b48f4d1b9d4eee2da871aa7733e647f38224a76f0f649dac52d08d54da60329368a7670cc410f53b183224dce1a7803f007a4dca99cc52d26714ebe0cf858905654eb619b850f012d4eae1b692ff13c14ea62da86d2a74f003c06553a3a746292a533ca4b14ce29d44cb93a58a460dbc8878113262d4e8e56689ad15a64e861b592fea73f01c4854539d83162bd29cdce951be204cc676538d814e4e329ccc06b1f314e5e0f882531e4202c431d93959dd647729c9c5b904a94e460088128a71f070412a538d869e053c050919d05614e2e1589389829e3c329c3c6ad0add4e060f281dd26fb019c7f04d0180ce340297fc63f26163bae7759164a277046c89d47b78b0a068601d87b683170e145aa938703e20cfc1a781a106c6062c17c838b0f523bcc0c88221270217dc9be418b83420d8c19f818b25fe20d43a8838d04de2d3a97fc10325fd4e1e19f818b25ce06841b1838d0f4e1ea441b8ef3169e45749c3925f14bd4e1e8ae914109f21bc459985f724d94e162909140a7071cec72d5381869e497405682a9043d4dfe0f88f3ea483187c920537d8de2145c599418b831607c49bdc1751e7f) (q (ReplayFast.packedGroup 6 0xbe4144869914e24fd41a28fe925660e1c3d387a90f12423c0b6925303d24acc1a286dd26ba0d4414482c700fe01f455a8917122a4a2c0818099230e08242fd8607031e1dd43a4875b04f203dc0a582770f3d0b1e95986dd26ba32c46618b6d0f3e2b3c16482c7198232843848161197d423e1a88baf01fe00f40aa4fe988763d6e0b68af4975f484c0424b8986a23fa22a8d28d0a6e1b8c91142799b2e2ebc0d4879f04f21542280cb5516ae2b3c21d816d14e24fd40f4818b24a63d6c1a286dd27e61cd40c5925315ea4cfc3d388370a0218ec5c4807f221e2ccc9cb8b42971318fc1069375169d10ee106830902e908361068b8908753e861c1811f25d110ee7d08351041a1b8421d838322be062c9298a33249e1bf42fb8af5067a4acc89492db0f5230146038789211e09c43a181e914e149d624484af095a13c4835443b841a2e2421d5251892214425c3c35101fe4cba21dca7106a210ec106915f0316494c9fa81e90e724fcc57a833d22524b6c3d4924f28262e1c04f8b32a49f1acc106516fa58e283a8afc16d1f433e840ba5129867a0e327d0ca710316083421d872b0e424fa40f493e727c245bc4f04b8984f626b6359870e841b10ec5c4820d0e751e763b3875f028908365aa816d041a0ddc0c58b8914e24f9c371835127ea07a41a2879d0c02457c7d08365135a09ec8944fa1868a1b741a8928b01324c1c3c588310de21bb427e86a11f4241428afc601068a07a436e8351029202e41b5915f105620c43cf878b24e9457e0a483450dba1bc437684f90d42057c3b287890e8609c4847479d868a29c40f486dd03162e249f3820d06a2277c977814906d6493c3c3928b02061e748af827b0eca4844566524f86d6052477693330f3e166c0ac8acd04e22d0408392e8a2534a2c387879d200a4ada5c4c20d087644a49924b878f1208240c38b87056e053c5c4512994e2062c21d820d0e4a494c37f828924e644a49fa81e91eb614dc3718651251a488c599512988761c940ba4d4982fe06141594cb388e211bc21e9128985f044425f420d88760834495c16d0e69083621d8731041a05d2433c99714ea4d8c525420da6da062c4958371041a28d45398b5913c607a49f08cb2841b24ac9b6820d06e20d446178867251532ce05c938a90cf07a47ad834527c209ec1a8818b029e1e7415a87870f161a8477688310dde13e443392a513c9219e41b835104f6053c158817f11661c0c43389cd0d7232cc1774c2fa7c20d440c5898b146e02e49e192e100da3f9c945420d86e209ec1a8818b279a083494548b38a4a0dbc617420d93ea22cc4588351029e0ac40c38cb314be1fd4802820c92572d546a4936d06a2062c36e8a7114660d149458103013207a49f0835116ae4a8c9a489e1159e24ac3b2814927c61e1c3a18c09267935261ca843a99670d440a792550562072c659924520421b9419b4cb3886e48243438509282d30be7768837196510ee1a88c2f0dc610ec8a8924f07063e5478b85e927b110ee5aa927d185e35240c581751f2a485c2dd83830a6e1b8c1a886570876494413d92d582064952928cd4924a2062c92992db1cb549f66a4818b24a649f42aa92d5169d4956158859705694946617818b1a92494c93e924f1f2a283c9288f230b1e164c92a525195ee4944579527d9a9249f4617c7ed185d435e21f8474985f30bc5ab4fa184e21c3a617ca711f42062c6a4925314664d3c19e81e906da1b7c8a587a70e1e09c413d879f25b630ba5c3c78906a24b941048b87030e435a9a7cd4915e94cb603981289f432d5c7d08b54a4eb09c4878c79d25153e860c58d4924a6493c53890f11f422d3c300932d0b1e39e27d0c6a103d23e841a2836d0dbe49d48a587a70f521e2477986ef0dda13f42fb879f04e22ccc85f879d86a202640a7879ca4eb0d4447b88f515c214d421b869524ea4a2c0b0814f015244be976827d225d49d621b84710c8e49d2996c6010c7e39e47918e7aa1e31a841a88a0f146a22444478a3706be0cfc7b587a70f5220dc77986ef0dda13e428b85f70a6a1c14510863b086e4a2c081847108aa02a40b092ed093643c289dc37b22754c162fb90bea4d309ec93452e58f124cb43a152bd86424c2a929d2bd282a2942927c1751a931fb46a4516f81722d5c9fe8791261535261a8916f1a91466677691b4a11f0acc19b818703ce082a6bac1030e1e0adc13f92529a9346640b6818b2842352453989e316b22d4413081e927c202e46ba4d4983160d440b69199284235241a28a7104c207a492789df13ca18fc98292e50f0e423a972d3e10dba20dc3c685010e0208fc9d186b925c94c1631f81e9068a1b741958371056626b40c385010f0e4c12927c35102da4664538818b28424ef41ce4d4986a235248b7c3770739423e9b593069a9346640b6818b284235244cb89e313be279413081e927c20d14300863f256e20ac418878d0f16090c06893069a93062c0b6919928421a84847826103d24f8405c94231a922d645a88d75a69e4c2a6a4c0b927c2062ca1081e904c21a841a88d4904f635d43b287691de61e3c11e81a505de1ae48b7912316a545be1a286a127d535d61a280b903d20984985815f02b22d4c27c81070c0248dc37981a522de20aa6a4d421068a1b7405c93e103d209840a4941927461d943b4810d057e) (ReplayFast.packedGroup 6 0x45be3058b309ea3079c7a8514f8a6e03247a54d1d83ee028c78c4891815e055234cc1ff0dd90ef62c68589056d0b4e1ec82118a5a4d82001c211060a2d54108889102ea0a24001873b0e6a1bfc34c80950ca64a3429b837f06a2062c98d80c924063cfc44791a521220cc40e3928b020602bc23a82b90092142c68e84aa800722440ba800301be025406480d51ae5000e448817504220be404a80030e761cd4329928d0d720b4c1de8ad115ee3b943d387ad0f2e1d54a0d92bb01c10ef6448817500061cd439d86ff04220a2434c80950ca64a340649203212211ba169c891031645bc44881750422000c39a873b05f20254329928d0d72062c98d9203111e041c0d282d304d228ca169ca0f155a2b8416983bd0fe9000e8a78211112205d404a8289198607340e981d91c7a385c73985a50af2055c11580c91ae601640d7877d0efe1dc43a9818f000602ea447c0c9111d453e108889102ea02540c5914f22bd45be51a826915ed457e9488a0f04da2bca8a7c35101924c4479f865504ae0cc40fc81cd039e071c6498685019e18dc643858f250d4536088810d13ad44860798154a00b18ec058825691230c24108488f8caa095a3dec5650aba1b5a165c3bb095508465aa82110f7a223c04a900502ea224416586e30a6e3c2c0ba91211123453413d889106f20d4415a80ff01f2053c21d922902c2059465283351e1510ee01480bd03ee4eb2165c27b229a0cfc350843b12ca0d8c8a587a70f5220dc77986ef09f21c1431d82caa29b0de40c091ab02c248da878c735183940161088af49123046c8a6443b86f209ec1a88735183a0cdc0fb9229170e44ec21d488f84f602540c590f104d205d4448888f24522e1c80250f184f623dc47a9229170e05d4802d13b02c2045492c80289fd31cdc72d47bd8f7a084457a818b2522401439d8fe8a00b45bc9c147bd8f7a0cc4108937b01292db62e186d68f7b1ef4108835103162db451a8ad115ee0d7419e826905fe302491383370f52079c3c490f096db1ef41088351012a401437186531e2e0cdc0fb81750a6e2db415a80ff01f23c2c05e802921d2423e038825696db0254329928d0a6e0d44371833703ee3c5c14486ff24e632c40c58693229e2db42ac855324aa1b5c07f80f9235202f40b54b6d8d2614dc3718351211e3c2c5b693bb0b86078a8a7c653251a1a4c35a908f25a206e42ec81e2a00b084439a818b14662bd47f4d2db04d2396a63dd2790e092db6658856f202e23d446d826905fe30223dec2110f7a025215dc70916d908465aa82bb04f61c3c15d827b012a0dcc1a8839d04223fa463d42118d420aec13d809506e60d441ce818b04221cc4371833703ce453c448895526d640128a7c7312243426435a92c2a037060c0c0825485772d5404a837306a20e7415d87310cc6406c04a837306a20e7415d87310dc63c5c94581030e1e0a749ee921ea03702541b98351073a0aec3988663012a0dcc1a8839d05761cc43718f1720360cc413f82550d6a14cc84c8f0b0b86340c36b904d887a357a80dd3f50d4202541b98351073a0aec39886e3066e079c9458099169e40161a2826d0c0220e480286ec9fe3394c70282071a3d0aee04a8fe90caa257404a83731fe2061415d4ff186a2257404a837319620ad415980ff01f205fc0cc8d0303ee00a40db90ab04ad3fa604a865504213df68b2836f0a4a4482108c35112ba02541b9839d04220614198827f04fa0a949459127007a079434085df26763df2108c95d02060d440c58a3325620ac40c3817f24aa02541b98cb10d420d146818fe903ce1bb480282109fd302541b9835119624954158817f0bee1ab47bec56f1ec317643434d0386a20a7c12a81b90add3306855825322c2453a15dc33104fa096415d90aa997f06e412b4cb18dce413263dc7310dc61c2419b8b6d84920bba123c2471fe1245e32d86610add0b1e41b938d0dbe0d9c0a48eed106e477416380b10f3e079c12c45f3823610ee08a8028859748a40b0918c858f0da4292922b0596057214fc6e525510a760228047056d09de022932e841b47f43ff409181223d8204ac27706a64a2c13b86e1058e05d421d838306a6025413d83370316406c9eb409584ee10ec1a982c702ea1b841c1853714e2062c929820d05f23fa41af838f0f4e1e3414e815501e60ab414f86fd066e079c2f681fb002e024404a90e90a22041c7b284d30e3618ec12180d5071e4fbc3d5429d841a0be413b8353058e05d421d86e107063c5c164818b1fd229c41af935d0e3a14dc04c891700f217cc37e85f720364cdc19b8a3104fe0a7403f81df143217849dd92d108f6185451045f3922e01e4106827706a60b1c0ba843b0dc20e0c78b82c903164d7438e85371e160aac35586b10542077c19b93bb0bca40848cf871b0be64edc36b49178132083417c827706a60b1c0ba843b0706062c9298fe9071e1eb43aa8a7106be14dc07080b121d2245c37e85f7266e28ca48bc3530dc21aac1508337011a40840fd871b0aba17cc7be86d6922b0e0c29b87758e3643a43adc4d708dd10ee10683050875140663d80d51a0510ee9fa8a7127e60b1c13b818b24a60d4c57a843b0dfa17dc9b5931288771acc13b42c9a2a24f642f48f94858f09dc106827987361fb213bc20d060a2d54106843b02da140437f818b24a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c0f391d2835350040b6834b269e199c001933306320be45388a9d0cf217dc4f08149017250643b287670f362b3c2288273021a0b3c4338a330c4a2d5c3c981a902f209cc77986bd16aa256c59983430a2e1d0c19081ef045a1a9439e87fd0b9a35b47a68dd490cf07a41a087428cf30d2c9a7816d063229c499986791466219c2f181d5044602b497d48678d0a18ec4f08b571dd6506233cca71266619e431d86888cf309840f489e101724564a0c431986964d3c999800302da0e741968a71153a0c6433c8a330de6219c4f094190ece1d7c3cd8acf04e6043416781a50f26078c0ee8079054e44840a0486786960e74196934f0cf228cc379868d0f27178c97d46f38c4a49c233cc00314e22a7418c92c288a309cc17e937686430d0c379429b8aa6164ca0e4199a6664c2c433409583323d6c0ba915123120d6437086e9000602549058617269e0a6c2c7837303e23c5c9c883370d2e15bc0dc89171e410a6e5ab8b4f14e2278423d8b30812b46248a883590dc2000c4eb832106e60e7417c8679012a28dc5a989650c2a1b841ac8f170b1e1a843548f8d03720a6c0f3891704a90a6e0018a9f15a609cc4f2836702920d04228815501e60a6c3c98eed0f3e13fc7c7445195a627940868003153e09cc1b38149068209b42fb809908a241445e18d5f024d02560018a9d000619e404a89e08cf3163c31985e903f232c412c80e91fc605540088fe4812b2b3c139836f021a4d8c3b3879b05a247e404a432193ae2d5c33c832093af0d649a74679a75629c2190c00315362b3413986df000628c453792ef1536277c1a081e927c247740a483208aab029c0aa425d86f6480c06489170236045412e81f703f23cec01491950c6506667ad819902e915261bc81b506de1494914931905dd06662a48b550696000c0cc8373073a2d3c54e8b57068607c44f0936f277a071c415821f22ba02b4599419986964d3c0cc93a3169e155417c8a7104ce307433c89e5017204346b98f4d1bb519e60cc93a304e64ccc97f938308f64dd44eb455586860d2c1ce832f05fa396c1338a6710ce1d9477991f9260515265aa834b269e2d5c5198b4f04da180473c8555183a4d820ccc003133e0664520420b8f121d0c146820a847f18fc9c28701047e090c33c80b709021522791cf230bd24e2a955c7650ed21d0c3c78271281608f28b7d16f0bfe4aaa8b7d16f1461482e1ab920a8157064c055539192c24f0c973c357066d2946973939114a14ade17d92b6a84306540ee53bf8bbe4efaa0bc21f0bd2164c31754158042006c06553eb86fa14cc9f586570e354ff633193d8a7eb17dc11153f38d2e1ada9f7cf17066e08849e1869b032a15ba9f5c5330ade49fc32e871a815702ac10f469d8d3a124414353e989ee12c2952c2fb2549493e1b7924ea7cf0a0c17753e3836a0de49b7429984e60a629ecc1b506f23c8263dc36318f54f5e249869ea35f09cc8d74c87990e330c06d8d24990f037406f8c86a35f0bec8d753cd8dca0a1419b53c38ad6009c14353bd9dda20dc8ad53ad8692188c3958f2c96634e84598511f83ce447a9cbc34322b91a8e35187b8a7234b9c1338af2a717154c3325383822220f25a2cb51270a2d129bdca71169e099c31f8e7aa6eb47e4599536b9dda20dc8ee916501624daa12dc1dd04b6078a9b6c30115e94dae31d825ca6c3278456793a523f22d0a349c6930da54d561be9354a69f0dc49a4c30707394cfe2db856ea67b011c0ed53378e3a4852999d3f314960da453a4e21836a3882997c66304a94c960da8ca504ae0aee19882baa2eb0de40da8307264a1dac420922b22ca1ae431d9174a64b0c1c1b7852523ba0574058810725d34ba4652531ba5023bc43d484f925ed4a0e0ad810722fa48a43849282a60f0d9c3cb8eed059e05640d280b104a54ba61989228a5cb19548c652e1891a122c14352db86ba489a048c24b01214b460da888e84b7010412d52c7834a08fa961c2611cb54aee0da90d122fa058465252ad834a0b3a41ec3690d7e20f4887431985fa2b3a122c66325590906122831904814ade3f191ad070d4a162449284a54b0d741c5515b86de456a942c6b909b9498e1b392629e83154c35b4d038b121ada355c373073906660018a9f27422a6a0c5c3ad074e12a20b4cacf012b2d5c35f8b428007000c1a980952515033668f80cd1ad1025600192a5031606640b49291012a05d439c86ab06621ac61bf8f408d571b841a9837f229e1ac221dc659250909e69519391015d05a6948800306a61b8404a819902ea0dfc78b818b0d56504c37e861b0c1e19f495f81690d62055407f80f9087615ac13c46b1829e1ac20b4c37f066209f412c8d03002a05a2358c337057207dc0cb80ae8d57066400180950dc205d435586b104f314d47858278a5530cf4107427986fe3cfc44781b925b106660cc82790005330615a804b05650666954827d0662000c04a837306a61b8478b895d0332055407f8cc08333000c4ae92a904fa09fc1988353254a02541b986e11e2e053c14e9127056e066448b52a9935a000a0b4c1691e1602f2952c6b300054a8e00b800d015d3a8636a8ea0a5231fb400152878e4227ea93ec52506de0572939c35327ad47761b791dca4b3175c1ed842c9eff198c7bf524f87163bbc9b152238caa3d0a8fec29f0add) (ReplayFast.packedGroup 6 0x44ba3adc0ff06a21b8c1c18f170ca24a34299827b0d8a1b2c19b930d0eb52d4e6e98cbd025a367a3adc35102064a2c10a8f0b25e20ae2269c2d701ff0d4437183831e2e1944946853301fe453c06492032372134c5a88d2516a5134e32880ff24064a343ad827b05be2e1a07fc3510dc60e0c78b80ff04f60cdc2698bc31a4b194429991b91e452f0e05f92950ace4bb42f992b489a709ec1828b8681ff194494683830a661b8c07f8b89086e3d0c6b693b70aa103fe29983830ca24a341a886e31e2e34948dc90e9178643a4328928d06a2004400680ff0252134c266931f02a939e67278cbb02763662692c3511a4a3f949454d6d86a23c5c3de9295053e0cdc36b827d0ac24bb2692c53307064b8c328928d06a21b8c78b80151ada349436486c31cf134961a885330f7a4a5414f86d71a4a4eec77a4d6d87061b8c6b6838301fe194494683510dc61ef494a829f066e1b5c150928b0a724054024925927d13c8e87490e10be53bc62738aec8eb7480c0648651251a0044006875b02513bae02381e49cf30d44945829d1abe1ad421e856e9adb03fc1a8928b091201246af84af05424f7a692c351202a4a2a5e1cb5116a72d14057928a96a3135c86b91a8968b005c9474af386d605245794b358e9e05aa598cf8d0df108de11b874295e73bb43cb879f02b208dc1674ac584e6219a270c34b269102560de81e28063138404a837700624b72190d14d158900c6018834b269e02541bb839d06121ae44fd8a9d13c229c4567836b06424842566c36706412a5619f8ef094e7165c35b4a6f9eae0ba247bd41511ee15ba528c063274e02124aac59303451d4e7fe81a30b2611523a7c83d066d1386018817484972584a04412b803e0a048494031a52202540b692171f2a16ec1c186e300620d5478b812b04960c2c72d8a5103e2196419b93ef107a1a6c9e190e909c234540ca82d98b0e0772125c16d012a4a4409586e3070600c41aa8f17049629440f88ca5066e0a0416c826f0e9e1c060c9937885b3255416b80bc84970af41aa8095059205b47ca863b0706485c3718e5b04960b7416f82d91c7a43a419b80b103ce119c53787531ccd00c6948809502da3e541c1921722be04ac72d830b0e020b7415e8f9105be054c0a88e3d1a4a368c0188a731ce6076406d8cc294e7376c6d190090efa3cac9038131198639b40e984f71c2e0fac211857920c23982164c3830dc60d6478b82c894df2bcc5a88a6f1ed60d7c9244a3585be0c2a41ec2e5107927961ae92b692c3007c00c80ca91ef3f3401180ca91eb119c214483d81da0a1a380c24b0e011d3e47b88f501790a1e34d828684971b8c16c82df066e092c87447018dc60b6416f910c8227044c41e469586aa497233cc10d260d0b5e1aa80a7245909760388f46847f0db498541eb9dda48620ccd41f02b9025604a8b56817708ec71e4095812a02ec001838502574db454e40bb825602ec9058b4f08f62cca05dc199070a05d40cc838522be396c1b1812b22a22d3c1c787a90f121e9c41b918906b21b84001830b03d606d411f8a01067a02ea11fc199070a457c72d8003061604ac3708359231245445a781eb036a0d8c1c787a90f121e9c41b833b017507ae1c2915f1cb6000c18582bd071e1eb43a787a70f1a20dc2fb8363146608fc53840bb857a0dfc78b81570456457c2fb858f2406032429a8f0b1466026c05d82d7196218cc21b869504b902ee71f8d790e0206b402c80ba813707ac04d820e825706641c2800302562d3c137838f21e23fa43d387a9106e1e34779867902ea07c41aa838506fe0cdc18582d7240519e61c28b4f04de43c40018a9b04de0e1418582bd06f619e4539863f168a39ec9fc84670162399c12087538902432a33cc33f22ba19e45208a8f270a10dc6af8a948cf30cfc8ae8753166617dc33c475386761bc427c914114e119e61aa80ad24ba14d421b8ffb08b504ae0cc83850006457c1c787a70f5220dc7f48b4f0cf20c2c1c2812b02ea28d454e4679870a457c87888370ea639e433c81748ea73c8c9bd46798bee1d4c33c860113ca27d233cc95f12c229cc33c8b44946b0de41b18ef30dbe2d545668a328eff14b491a4753a2de2cd451a40bb8efe1d4c05d4acd8c02032437886ed09f213f41058f510e092a6e1c281748e0316ac2d7870094cf05e484a81ac93cb1804a02407787ca01da4efc33b071908fe0f4823e92cb0cfc378479380923f9235ec48f0a2119e62968437217e02a405191a90cf20cbc288849125da45a401446a5a54641f2116c22d059d19e62989057029e124407883330a2107be2e08fb0833302540cc8af4835301047d1419980062a741a5934f02da06a4991918922a2163c2fb862303321aac17c86e106e6278418c81ef159d0c863b3879b08a107be086827302923c5c5198b5712ba0d0436f93630eca1d9c3a1879b03ce0b3c19b81a50d2e495a0ccc003153a27841908199266628dc53a81ef166d0666139814926661b7c0cc87651466219c5384321a66628245258abf03df07a41308341013e4fc481a41a9800606a454e834b269e05b41b986ab05f2278418c81ef159e2d5c086827326c61d9c3cd82cf034a1954790431986ce0dbc56941ef86964d3c0b683730d560be44f08acf16ae0434139814928024d8c3b287670f360b3c0d28a330682)) (q (ReplayFast.packedGroup 6 0x41614e84d30a722f0c15781970cfa49cc32386550a6a1cd41a38375073642a427b84cb0c6a11b41d5850f087e3c5c8d481fb020a0a7c65a86b5248932d62858f6a832f05b414e82af1786134c29c873524e61a04237819719693dae90384ae996b13dc26583e307ca42a40e281e2832f14d4238843f08de1acc0cb42af853a14d45e18f6b09a614e439a839b223619fc32a8cb50c6a410c1574cb5996a078a88dc53909a60a7429a8bc31ed61cd41ba839b068e3d0c85a42af855e079285ac535237242a4238846f0a16143c21f8073055e3c5c9ad8029020a12ac79f82b107961ab413d8cb326593dae93986b30c4219f4238850b216a3cfa5e1c29d09a614e45e14f3f8a1612b25e1c53505520d1c395837507363cfc7b5867f0caa19343238bc308da10b41d5850f087e0f0478b81fb23f92f0e323864d0caa19fc85485350752117c92d8bc30d5a129424b9245066605fc1584f6ba3723d0c238846f0a1610f421f841b07ba10547b58687020a45ba79fc53506ea42a41cd872b068e3cfc2388417087a1a048974f3f8cfe19543268647086610c421783c107b22f0c3568dc3248a3f0c7b6802526592f0e87881e30ade208c5e144178a6a46e43438df508e211bc2ee84170a16143c21e84a911233c5c9c342a98a6a1cd493986b30cfa11c4237850b020612b420a84ae832f0d4c29a8f432372065c79f825706fe46ac19881c700ea3ce415c4197996a077c15481971121445689987e4a1e714743e84fe9887e11b265acf331c363fca495cf87071d1e4e00f8011015d0a763c9867d0caa1934323829d125632d47ba9115033e23dc13f870e978709fc7ea492b8a72134c3c9867d12552d460bf934a853b2d443c986470c9a195433e84d324e6024423185390e6a0d1c1ca816d196a0a7422a83c7178532d635a86ad11ed2f0e14f88f696a31e4c33e84d30a7249cc947479396a214e43c9936109a61cd45e1837303e209541a78cb50d0e072c1104bc38f262d445e18cb58d0248125e1c793069e2f0c5a893b900de3bac29c936109a61cd41ca834f251632d494893469dd71424287846a996b040c88d429d853a4a2a3c9cbc316a2134c29c8cb521e61a1c94587930d66188414e4793a516030406386870e6a0e5480d87931dd610dc30e86111fd22e2421b83bb085a49641d484652366495c37284969dd73bac7f24793a516040c1a887931e4641ac91984ab1abe0eb4282848d00522e248ce4f23a54e3c8a879c539196a2f0c3438103251608e42298fe7086e01bc904842d0a0a14b427b84aa996b14e42698bc316a21a049398735072a4de421b90bf08aa468c04583c90776040c65a80c72422495a65ad2091fce14b4232806b00da40ec8a48b5308fe037c6648ca7196a43cc66d53798a72134c34092730e6a0e541a38b5126f24cec80d810325160ef414e8fe50d5a005413b856f06624e4a9bccbc304724a2a9bbcf3303c54a2e1a8928a978714d48ea937716a243c45e181e4a6ef14e42698681125749cc4954bc3832e4f245e14b518a722d448604fe989ee14b48fc91d508d61b941f18fe8a6eb01fc0a3515984fe456292ec3db0b8d3c8e219912f07861b9c2f68f2296a314d429c91d524ba2d429b6c73526c3188c939525d869e059c1cd810305ae2f0c36c8f1696a3134c29c853523aa059c1cd80c916a24d841a8928b02060e6c39a86d924e61acc78b927524ba468481d804924b14d8639a83512516040c93986b324ba0124258534b830608828a5c33f22950a7614e8fe4a6932dbc09a8bc4a667078c34391691e914c7e2e291b2a6330dbc79e52c9a592138a985c5d91e914c1e23c930388fe2c1a97dc5890b1a0aca978c0dd18fd4bbe35f8aeca5c73bbc89452dd86c6374a961cc7d01ba32ea95bc36d06d2263a948c34f27b54a3e1cd8734a33f0d4c8cf86fc9ef714747bd51cd8aae473292ec6230c423f940aa525786a24c3c15a82b302fe3ce28ccc51f1e7a14ec1b783670fca4664565522d9046136290bc17f03020782908c6ad0d0217642ef933b1fd143c60bf90f0a40f3d7c15b51c18bee1a1a8ced16907d211ac771850b0c6e1ad42574e0384fa380a8b7d16f0c6e00a435a80fd095d45be2ad85690c6d45a62a991c08427147c109815aa2bf0d841c642af9ebe0aba8acc6ad1fa9452627384eb16210abe25582af095144be21983bb078218da890c58b09514436007800d01952b6623c8ad8a1e306040ed499184be45220cec17f0b2618dc1a78217033a264286bc37d0d8a4f9a84ac51f042605726aec6e304f635724c2c16101e1260e4c18984a1271944299936706fa0fa4365871aa0a30cc419382b8a06b3bb49a54fe98ade406c47b44cf899e3a6a7d8c5150a26274a7b5c415083612bc34386b50c6d3d6e28a935695cf14542898ae68f27142c21b879309553d5e7768f8e9ea30d44791cf171323467419b4985930a09844c84ef58c4a49b26e9c33f27fe4d5a4c1c26904c6260a691cd23040e382a5a8c3510aca4a5414f4a5786d63cf23adc47f08f2295a269c0ff0e4a389a07fc3510ca214cc371853907064a3478b80ff09a61d6c081925d1e162f0c8748b512542374c77a83cd212212ac28584749deb37d423786d7265a1ab47ec4dd389ee37d4238846f0dae142c20a8d6d8d5a12ba692ce79197a04e46cf4bc382c2) (ReplayFast.packedGroup 6 0x74c53380070f621b9c372817f23864ccc9a190a504662e8c2de93230ade2e6c2c98f25088a2e829a1c3a90dce1b940bf8b95046a2ff42de93230ade2fcc2c98f25088a2fea999c1ad23a3035c5ca51c386660cbc0e481d305de0cd4830d1d11e99417e1778f4c800f1ec4197833317de30242d2905f05de30641618fcf208e30340038c0b08322ada82fc7b11812417c3ff8f2b1f4e1b9c287850902fe3f2c60683a90b8207bc99185930b2e302c609930f182d417e6a68bc50dc605fc9998c1920be303c86384cd181a470c36a4a6783a607240eb817f0f6a1ff45338c1117de30242d28dfd182e4ccc60c905f181e1284605857720c2129401c8bb0a0bf16946fe8c170dce417c60585d3102616ec99dc66b18294cce2d28dfd182e174c2e8857718164c8c2508c0f20f241063358c0d0b7a3052533c7fd0f6a074c0e481d721ce30945fc8a67189241040eb81c90ffa439c5fc87b514ce31243c281d718ca299c62481c917f21b94371823318c2432c15e8810a6471b9c372817f074e16642b7530f8af6318e22283b094cf075c0e481d30dce143c284850d02fe0ea497c8a6718ca07bc8638bbb8b2e12a2533c1d70392074c97c8c37073e0ea45fc8c250dce1b94197833302fe1ae42d782c305de291c2b785710b26165c62f8c6321fa1a3c5dd8a6718c24c3c98fc23108ce2e7a987cbf9058616bc03481ad0f021f8436084b321b647dc20e8bcf026e3152533c2330bce299a523cbf905860cd419785bd04aa31841198a4707be10745248c55097204f45e791f717754be61d48bf9184a1b9c19a850f0dca1424197833302fe166420c81ef0ade319417785bd058609546308233148d3e2e7c58dfd18d54bde2d185a517e94b262bb8575187946e61a691b8a177018485d52bb80b208c485d4d1984063462948c5951ded4a3e2bb83f1200149e62d985bf03bd0a8e151909a87af017c25d83d6a4b70fb4222857d07a600041da474585261d12306c6690bce081c30650bb8b4a42ea92cc361067609cc1c38af30f4d0c461c683110485493601f8fa299db4934676813d1939493609f81391b693ac67588ea908023b0a923c13719513ac61fa83ed1d61487e09d8da69f9316c47e45217a4f21f42908c50b0951481e293912aa3fb14142a14b0588fe11e45824f0f86924f4a135c33b04d6180478751f1821a0d9c84a51b98e5a1be277bc4ef1ded4276373909ca35709cc9c151a584d644a28cec27f122e487a8ccc33f04d6180489c9128a2df0d343959322985f30bc8874d3d8c2a34f2313c6270d5e1bf2663ccc708dd44ce1b68f7aa25f0c1c95d5127806e47c288dc28527ad196e32d933a84531284114477b80c21dea88ad01b224d43061a88f39261e0ae252bd0c11186295c43e50c1a16a0dbc1b6884ca16b147488a853a9627132c5894f758752060498f4f6b99a2100c6724d4989ce28aa152c3450ddd0a7619f92f684ef3cfc23541978b6a4b22082c51d0a3e146c4ee4017820a14e40ba8351054a191c32686550cfe19f40cb8105053a14e400b843708aa468c25090c11a9235d200bc39b06a20e5400b827b2516040c387827724aa1ab45a892470ade0cdc1d583a91e471424236427786a24a2c081870f04ee49540f186ad015e008c7e1401786a20e540f18f4924b6005c7e6829f240a07ea746c0b914ad32d61b09218885f01c47f743bd81724be2152c539020a065c86083bd053a05d41ca921703ca496c0f1835108de3ddc343842f075217149458103054a49d4257841509ed0a9635682a5249a15ba1dec197053a4f1c20d85b70752041429c83bc9123035c28043bda18210bc7bb84f702ea490c8fc835102060e5421e83bd11223daa217c5090a1e11c2154c52d09b5065e217819705520e6c902442f832e0d3c082829d0a7219fc340846f16a20ea42db817507360e549a1814f069e0ef40aa819d085e491c14f4c7781be037463b4b1380e60fa24e4c5c50add10be0c28cb4832f065c14e84d30a72272433e92730e6a0d1c32a867f0cfa0e54081928b20420a7c2178b13086e468c22a83c7248a05fc0c282b096272c4c95190430912436a217c42f08660eec1e183c1015e00849224b13895a12ac35a8ab980920f324e4ce8d2516040c14e8f77095a12ac35a906b00920f3434384371392490c8a449c9853a11bc1d48e8d020a14e40ba872b02060d441ca84d3032e1a042db83bd21e232d438782b10d5a072c2b782570dce10f46af8e1d05de3c8c28a847f13922c4c59393a515713c8e23f89c714b602e48cc4e8d820a14e40ba872b25160d441ca8197053a11bc1ee85e30d0e3c8c219912f08a602348d286e7066e09ec9994cc7a4860fa265ac33104fe4e72154c1051c4d065e7ba8105832e19fc08282a924092f0e06b80df191d0aa608284d30a720aa220bccc507e2331a157ce8507e63a320cec56f03ea4e7a0cbc29d020a134c29c8197033a11bc9b683752152132c27b42a987364db20cec29d0a6a3d0c0cb81050a72134c9b0873507360dd41a790b4832f0a7429a8f43237204141a784d30a7237d4238846f0a1e10f421f83dd05521cac1ba839b1e2e065c20d8687033a451c13f86ad0565065e29c84d3053a041429a8f4308de11c4287843d087e0aa41ba839b069e3c5c854872b07ba46e420b8681033a10cc9ad83c30051))) (q (q (ReplayFast.packedGroup 6 0x4cfa5c9c46716f92dc61ff8055213d2b2e2bb840b209d2b1e1d481ee94cf04fc09c8bb88f0b04fc5fb43d5800e0f5460f93230f0a3084523c5b703c51e161ea8c1f2646001c5b883cf035630942ec85b50b6630246168a470f061f0c82d8c2311aa30c21eac3d518421e14612800705aa2dc23c2c00716e20f5461083f317e230243c285b314cd1e166048bf10f0a299e6a98c288f0b0f5c33f8c3087af1b9c371866504561e121eac6e70dca05fc1d481ab184a163499f41ab800e17240f1405186660cbc17680070a1214340f1805b035616742ec85b30b6e138c0288b81185a30045eb8c512146316c46a8c7480a30144197833305da0f541eb898f866a0cbc12a8c0d17ea3134336c2c3131d0f5e19a832f04aa1b8c1eb8bc117fa0b1425d8a4d159618fc56343d79f9e0b0c3c187c307ae2f4c526823317890f5619a832f04aa0ccc1768c0917e22f1c6108c29059a12ec1ea43fd988a0fcc5c141ab82fe0ccc19782ed000e078c2c6805b0dce1b94991856f03c60ff41d48333065e0bb433681ab14ce2e4c5c08c5107e630fa5c9c8e105860b345e34a6796d62fd41f98bf28cdb0ea4199832f05da0fac2f1866d11aa300c63a88d98586238246ac6e10dc61504398466d97e22f1c610880d18590ff6199832f05da0ff45b88bc7026a308a1fec5090a1a0ea427183fd17822fd45fb8c01096a0b1446c43fd875206a41fe8bd7179a41e45e543fd858223820d5c5090a1a0ea42718333065e0bb437188d51226249435f8c2d18020b045eb41a983522ddc62383f3186906a60d48b7307fa30ca0d4c3ef08122dd202dc6e50dc64ea2003c6e5065e1b8c19981c903a6001c0d481ab05da016c9fb866c903f10342018c348cdb19b4199832f05da1424371850d09b61b52336d0c70cda128c1fb8c21103e2f2a523cbf118523c94724466d86660cbc176866d07e22f245f98c1f0582302c5f983350dca0cbc371881104aa30ec4c7c23314991fe62528bb48cdb4bdc199832f05da30846068bf5179630cc6a685770f621ff42e686e50cda314c7ed8c4c80b706ac0d4800707d6074c0e4805b0ff20edc0208329066616641e684a109460ad434a81a2903f04bc5db47f98a1214342718333065e0bb41fb8c4718422fd45e58c510582207a1eac233149106ae02081ab000d0ede1fb8403186506ae1f58fa28353001c0d583eb035106ae0eb81c917f2074c6128bcf05820cbc19a8041000e0fac02d8c4906660bb43fc90bd04a630445cf82310a1205ac4c787830f8616c4030910280b701a400383eb2231001e0e981c903ae0cbc1998a670f62001c6128bf91822016c5e783b7189206ac863841d18ca0bbc5238b12876f001c0eb8a670392387c5fc41ab800e075c53387b103a630940e48bf91822016c5e786e50dc60edc5cf823100b241140d58fcf0b3a0af45ce8c64876f075c0e481d3000e304497c83a914ce1ec46128bf90dce143c284817f08ce31842d58233035a0edc16181ef18c90ede2868bba80b701743fc82c11c9231240d5931f18c1001e5338fa70f62074c0e4832f0666001c87387ff1e56016c17683b70b4a42941ea8b9300ba3dc47248b991852308c6a8846718412e4e37285090dc614345e38b93172a2f5c5d08bcb09b6018436d8e490b762f4a5d0c6e70a1e14240bf83a90b8207bc99185930b2e2f245e8930f17a92e565e682c320f22e821ead0a50b4a0f545e38b93172a2f5c1619047174306b45e5823308ce2f4a5cad0c71f962f2a1eac5a51ee2407461690c71f9630821dbc1c900b6299c7d38bc1076e4bdc5fa805f07a50ede02d81c91782074c5f88041076e01a420e8084876f04dc5fb405b8392074c533800721ce1ffc795805b0b3a16945ca92f680b707240e98a67000e1ec437286e300b60edc85281af20f608ac15e8ba107aa17045cec4d70db50f567d387b11c9241ec15e81af0456429428786e50a121b8c28683d50db616ec7a68f6287ab12cc1ea8f4d17392e8615e81d317423d345cc4ba194ce1ec47e78f4d174d0ede02d81c914ce3e9c1db83d317e90ede0e481d314ce001c87387ff1e5601041978333076e0bbc5ca85bd17fa19b45d08bad0f8a2fcc20c8fa2974301948fb83df01092e56199832f0392074c1db82ef07521b9c372850d02fe4c8c2b78bf30b2e2ffc87e8bad23ee132c25443b787521b9c287850902fe17040f793230b26165c5f98bfb261e2ffa02dc1c903a6299c00390e70ffe3cac3d886e70a1e1b9428486e302fe00045d0805b0752170426b81ef26461b6c2cb82bd076e2fcc8138bfe876f42940d6822b1e0e2e6c8138ba480b72e8400081c903a6299c00390e70ffe3cac3d8805b00c2470c1db8b95046631342dd9323186647942218d931b8a312c5c6821d20292e560d682bd1e990ede19a832f04aa16ec99183b71865016e0e48ba103ae299c7d38335065e417c12a8065008202142dd932317ea016c5ca86e50dc623d4830c4cd0da1417e5fa805b172a41847834ba18392074c53380071f4e1ec45d0905f23862fd402d8b94a38742940308b9ca0bf3c9482f822b238601840d682c318a1470e199832f05de2fd40b0812720c312cc7d4505f86660cbc82f4f25984201845f84ba186660cbc0e481d305de0cd48308ba10392074c53380070f6247448528ba705862e625d0c3a90392) (ReplayFast.packedGroup 6 0x43bc25545cb8bd24e2c31743d78a820f5a2cbc47916710ed6334907685ab143c28491ec83df143c79141a99b26201c2d1867121b9066e37286e30b860b74369405180a210041f68c4680a330cc1fa8c34800f001c02881cb033606a42e2932303de100c2028b7883df2dcc2088c368353066c16a80510396001c5ba84111891066e0bf80510336165c2a282d50cda071c610813f0272311c2528bb6833719b402881c7039605fc0f783b50f0a17142a293230ae2066c2e581a90ce2173c3ff8f2b0ba6307c0998bc88b9701d44c785cb0ff21d146128c1f176619c43e2474581be302c60c8c1717621a3c3a245cb80ea263c5338c25183e30ac61186710b95263e1d4850d01ce00a425483350a1e132c7f780bf21011e161da85f703de19b416a8051038e072c6108c49181a3e2c3ff8f2b027e04e46238bb7094630cc2e9c02f1b250ed633682d500a2071c0bf83b50b321514610813f0272311c2518bb6876b0ed40f7866d0ba6164c61c8c1303563e2a2e9c3b503de19b416a80510dce1b840bf8545181a313c61986771bfa00bc41087ff171a3cac7cf84430f0a312a2a2c6e70dca0ea44e443b585aa01440e586e70dca05fc6248c5f075217142a241ef8cda0b5402881c703961b9c372817f0b3a4c8c1da81ef1892317c1d485458b2615ba0f7c0510396071c16a866d0b3a4c8c003817f076a07bc2a286e70dca16842cf85d30b2615bc1d4842d189a246c33e8c528ba7309c02b8c6b0ba61ffc795904b0266315c3fc8bd083df0b54373850f0a1205fc4c786770b42303460c8c130752164c0f7498f85aa01440e586e51822312462f866f0752164c8e48c60876b0ed433a867118210ed61da8545983e30dc61985a1187e04cc5e484d70db50ed62a2802f088a0ed479587ff0ba606a2336c2d500a2072c00386e70dca05fc5bc8b6f16ea0ea42e293230ade2dcc2b8859316f619cc2e987ff1e56318a16ac00705aa29cc5b980510396001c16a8b790aee263c2d18b6f0cee3b4c41087ff0ffa2d8c7958fa724b619b42c98b7a8cdb168c37386e1100a496c0008b7b23ca08743364a7380a20f3c373850f0dca14241d385991f8611aa4c7c0510396001c16a8b79079e3eda16ac2d500a2072c0d4466d888618da16ac0510dce1b941ff82d5074e16647e18b710ba619dc99d42d580a2071c33682d5183d19b602a8dbf0cd91fe626683f28cdb19b461e813f02721fe461a46db8dca1b8c2e182eb0db519b61ff85a300aa40ba1f9c6e50dc6170c36843d58dca1b8c1f942ab8ffe174a0d5c7ff1e562b2a028c00700a22dac06f8bee80a3001c0d585a5055601445b7898f0ffa1ec48528b6516fe0af47d3866d07aa2ddc5398b75081a14345c0932309512e0615e8b6717022dbc19a832f0b7a09545be8b9304660f7c52d4b678dca1b8c9fb4a738dc601841fd903f1f9241cc5c043d58356001c15580510b4a2dbc4c787fd0f6242945b28b7f1f4e29cc5c0901d16ce2e645ba806120620f525ccc4cb08ce2e4e5b78335065e1b8c12a8b7d046629f435f8a6a96ff06b4823823317262dd2539ca73057a0b7c8048b6694e71b9437191f310222dd480c8b7c931f0aac003805116de06ac2d286770b9a15d43368b7e899310345bb43f38b82132436842ab83560fcc15583ff00a64092155c3f30f621ff43be8f2b0356169402886e50dc2263c155932314e615d460b841121cd263e336898e94e710442e786772081263e96484110b4a173c4c786771815263e2d285cf005e11ec8f24785843a18da1f9c1ab0822014437286e1055606ac1f98785131e29cc02981ab07e61e143fe8e49214a30ec5cd84671c3e30ca539c1ab07e61e144c787ff1e564b24827498fa59216942e7826721bd1e162d28c0b0aee17442bb8f548cdb1b9437082aa87e706ac02886e70a1e1b9428486e102fe0e9c2cc80df07e619b40f78c1924720aac60b466d87e64c8c0298c0d0f0a19b460b47858aea48e460c85bb1d8e3052336c4a709422ec409d8c0e87e74c8c02987fd1f4e0fcc60a85bd100a30321f9cedf172e1ff47d38599074e1694029907b057a437c11586e70a1e14240bf8f4d178a40740888c19239607bc60642ab855629ca1ebc39b0db10f5615e9066835701440ea800716f206a606f8c1080a3014400381e280a306ac1ea80510652142419783330a1a05fc2c68b95035217642da85db0b660bbc1eb83f309b223541ce8ab705fe2b721f9c3f30dc62adc5928b110d7e31d21f9c6e10dc61cc43998171024d0f5e199832f05de05fc2c68b9507f2263c62841a982fe16345ca81ab07aa014400386e70dca4c8c2b781a901be30320d4c1a907e61e141eb8333065e0bbc46c866d0bc62482336c6e30cda25f4284850d0d7e2e644a6466d86660cbc3364b9989b2235460143d79832300449085e307ae354c637478583520fcc37286e30da21b4c25984cd057a1e148508fc883531b943718bf30b622e6461f86d10da612cc26682bd0352411c81c91ca97332fcc19783330d720b0c336c2ef11c106ae0d583d500a2001c0bf8b790b1a19b49918b9916e519b65b58b6f066a0cbc19985b50b660bbc5c082550cda2df25ccc3af172a2dd45b586e50dc62e645c0857320c206a22b9c5b100c21b9437186d10ae61b4a5cccb7516d60b0c86583ed16e92e5637386e50752)) (q (ReplayFast.packedGroup 6 0xe9c42f8d630bee11bc05883ab08d614cc85983ad276e1354028895d12d645bc42a84e5106621e428a83451e522722419c4e51066253c4a98515263120ce08784e5042614544bb44d590be199c26a83a7075611540a785670ab218c41a693dd0dea4d3c5c643ad875a0144611895c89ab0eac1d38456875b0eb4028847f12b90eb6028895d183e217c8b7885907560e9c44589251246147428a834508aa3c2c2fb86f110661e9428a83a9075a14ec272891317261354154485f80a2257444083a9003a11bc05883ab08d614d4299851910c61394028895d184a217c00a893d1e7a14ec1b787e713023bcc4a14863874e0ea4214805112ba178c6124859803a0ea477548558bc64a9a421cc6d0406307241fc00703c91fee3a586f08f170cd446c431187ee1044667405194ce0076188895d02e60c444ae898f00a2242c4318f0b000e0cd41948843003a18ec3fd867d0f1608848d18855110e23bc8b28f1b0fe91fee028831112ba218c7858bb907520e9c6228c5307da20fa028c31112ba05bc028478b862205bc4ae40518f160c444ae898f1772014427a89248f170d8c4218863062225745dc863b00a215045c087fb0d42226c41588370f164594279885891370cfc5dc86ed0bee11148d184f5121d218e188895d0a7a2ee2421c977062225745dc853d17891fee3fd8bc8907f13d4474478ba2ca1c1429088628623213428e878b003a18ec1d483ab08f21954456836d0e0a20fc42088430f1e1dac3a8823f10be14d423680b1113623bc1318310913711e43c5884d003a1954456863b0a3a0db438288410ed608fc0b6885e910311e423f890e909b307c4be4849894a0ac220bc347082d1e2e1d583a708aa1e2c00e867b0c4a17dc5e08c1f0c760ea41d388491302145423f8925085219542728bb714ad212600e884d10821dac4248879047e19544604849909a21043b5883b1de6007428a86f1068a212411f86551101213628e801d0c764594382836d0caa21323c5c3a7075600745e085f70c4a115c04c816d183e1e2c44e898111361954460890506c609a4989489d8a2a246c378478b874e0eac00e85f70c4a115c04c816d183e20ac41888370f16229c44e890b230e4c4446148a7803a18ec28e870506c60db432a88a692370cfc1a2888690fb0d848d2486d9c3e1dbc5d0446986be0e3200ecc1f0ace15841d583a912360074236887d0a5a251c3328c3d10da25c41b7863b2822459200ec01d0ace15641d583a708d211545e286309237311c00e487d803a159c2ac887d0a52468c78586e1188e18c243ec48312b9007600e887d09ea24c448d847b121d24c623b848112612366003822090fb30944ae470ba322463a013c51d0a3e21f2011c007066a0ca4110401d803a14d42b08567187a19943718f0a803b2ee44ae85670ac20ea4013801d074e30fc5bf842b085207440ec80230cca0d2c1b9839d0e622f1429684690e1604944a692e914e637bc6e688d91bc12dfe5bf8920988f0eac1d380ad08ad30fe5dc8174987b0ea41d58535019211b2612c483184930d609c8d8e985b0cfc7c44c2b996a3bbc8db4c2986be146c613c4e71f11309623c8930804714cc1d4801d0756008c7d9846a9847120c23f891a960b120c5824c2189ce043c84a4c1f8dc614cc7854c199f0e0e2a604c4d32601300638e936497ff18848a8493d8a2a144c49e4b8d82da25ac00e8027024621cc44c88e1021a09b46ed4a73971a2382205c4a502a90056395918906b200540aa84a516fe0ea41d38a7312410abe20582af19952fde09184e297eb0c041c54bc787560e9c3128bc6802b0054011916f0e5602bc5f8c62322a12f5e1d383ad09552f561ac8154882f0c0c87b440b882e0ffc2058e8097a70e9c1d686b3095d2f4639c8030979f0cfc89e4bcd867e4d7a3fdc7fb1e152f2e1b18f7a8ff7062c1d383ad095e040c465800717da0e9c62285810752314c3718561004e00742b5829118622f2c1f584f11ab21b443da8c751f4e1fec5ec812905b63f2c6014bcb92420ea462983a7003a005404283fc97930eac1d68c730a212f1e056845a97830eac1d3918097732f045dc852914ce19fc2a14bc18a52150c2948bc1178b1b847854bc1931e05cc3994bbb8a561c7c2a1494392861fd444e4bb987520e9c2148b7f177205cc4744bb996fe0ea41d5852914ce11b431d80b102de263c42c892506c24e525dbc87d0172230a5dac52709b52eb6275895c974f399470482071a412e961b98fb49743080c8f44b9f86fa4c925bfc01507d600740428b7e973b080469b4b9982da048a5c6c10d0222218a5bfcb7f17192e4e1d483ad21f52e361d483a7171a33441f68cda971b0ea41d383f9080a3a8a533c52923a901465c683a907560eb402885410a7a0fb4629851080a3299c1d483a700a1299e1d483a714ce3ac25c6c3a907560e9c1d68b811d6214fc028851097030e9c2a0853d188a3c2a5bfc40f07520e9c20083f5199d2dde1a7819126b23c325b2c27b069e450a565c26f071d29ce2f184288e1715842b5870b0da127264e4853a94cf14fc78549c98a3a146c28c83a90756254c23586510906251a4a6c4e71299217e23c885e931f1b8c2958f0a9227139c4894807807a4b020d6c2c3046606b23fcc5790b9d1e161a286010a2a1bc23a2ceb502e919b62238f268ba7) (q (ReplayFast.packedGroup 6 0x1c5f68579094231cc91c877b0ffe039c3b88407177d08360298c5307e216bc62241b198ea014c6298bd90362300c1fb880c836307341474053851e014c62e820d0362319c80784a317b22efc0ec812d170506c610681b118ea001c5f685790b420f545df84070ee21ffc2e686771839104e034907c880f001c5f680370dca1b840c7912705123fd463943d5841a014c2518c5c841b08345c180df183908361068c4500d230740038bed0cda41f45c8420d988a08342018c66841b31141068405170508360ec828e80a7014c62281b118ea0a3c1068c6707aa10240ec8b8287ab00540d88c7500a6083463385b70dce1b941ea83fd923a15ba1eac4e50a1a1624254420d800e2fb462285a1080e08347cd405383620f542e285b718ce0ff40298413170616be0218fa280a706c41ea85c50b6e0ff40398c0300a616bc5c143fd98ea300c2728509065e0ccc2868bd909ba0bdc8f043d589ca06c463a800717da142428683d518ce15e41fe91c50ffa1ec436d8bd909ba40747f98c028db706c463a83d518ce001c5f6857907fa47143ff877100e616bc5c1802d0fee014c60181810a8a16444214053800e2fb463a8c670af247143ff8771005a063c14487fd0f6216841478053027641ec5df82bd1e8a05b418545af80e6421a1fec78107ab005414786e70dca162c2b7891d03b2103c5c141b187aa42445ec81b118ce317414781d9026a2e0a0d8c3d518ba10348488bd9051e0ff45c181cd180601740038bed0af206c415e8b6687fb42445ec83d5026a3172147c28f0b5e20fa147cc310b5e2e0c147813f18b90a3e14783fd00b631d21fec0151862229c14785af000e1b9c3728329066621241598a8b1502231c16182c518062f642dc8b130ade314c2c583fc851f0a3c36d8c530b8a16bc5c18c31026604fc5ec8b1318b91b6e00a828f030216bc618800717da1b9c19a86e506520ccc36d8c670b7215bc2c4858b0b0e4bec63983fd18da30741108291040627f236dc00717da15e42d78b8307fe30c40169001027e04e43ff8c5d177e1dc46c484a518e50a3e15e8c31000e2fb42d78b83005a0cbc371833318060bbc176909118a6411c3be87711b1204fc6398c5d051e13340c78e1d0af2319a2d7cc31066a142419783330a1a30742d7806300ce01a40328ba904a6300c6298bd905da08c4160889d18ea138c25d8a488b5f30c42d786db114e226c0e888bb8dca0cbc371833305de0bb42da90609093001c37283290dc20ccc42448a7800e2fb437286e105120a446818c7291371b6c2d7800706521b943708333113621264248d029137016c63a8c31000e0ca419982b303a2300c1618a808db730c42d786db051f001c5f68291051e226c63946db98ce16bc36d90c718a6001c5f68579114e12846b08c44914f319c2d786db218e314c003832906660acc1fb8a8a913712945df46db800e077400a8c670b5e0ca4197839d183a1b9436d8c53113619dc1fb8a5b163a2b7412f868d0d16287430f91c891370054633800718623074194832f073a1b94199867707ee2c7456e868d0d1606d48bb91ff05651b6e6338c75183a30c419783330b8a2c4c5ec82f1058a3ccc33b90cd15a916be2d78c0303a216bc60186db18ba1e062068c668db73174618889b03021b6c2a285712122074463a800717da307463391c50ffe1dc47d78b91007a3e8a36dc6e50a121b8c28686db1f76136236dcc5d18a61e0445386db18ea22b625a8b10914f3174618889b826e2f623c0c01503021b9c37283fb07de319c62285b90b1615ba2d7cc5d186216bc5ec878118a60fd47b44781865e0ccc0d282ed16ce069400385090a1a13747eb81dc8b5f06940038c31183a0cbc199889b0f021f84453909118ea0bbc2d782c303ba005437386e51fae16dc25986c10d1e31cc2c488dd0add229e6188c1d18ba226c3c187c318a60fd47e5489d800e1b9437193a92701226e44d8c530b62411c8539045057a08ac7a68ba89137424463a85af035a41146388467175122662a986d0911716ec2b94887886e14a43318f791efe489423586cb0d9a031c1f44881860230aa43cc48909de12a2439c155095612b40248595089e0f322a8c6510aa1218e7fd8f52909b4a04777823e8ad700542c991c88ab30044805418b831611242228d2a831734dc2238eac80a31e5c3a882d1061e0e2a00ec2692251005600a805112b9005600a84e503160054272801d02062f5a00ec0150a7215642b5894d0d6e2f14298852f10c5005600a8901003a21321d3c3630a3a1454616401d803a0e9c4bb401d86c6147400e8515067e48847c487ef04c609a43a888bb11322f349ec88e0874f0d8c43983a711960cec1c587af0f4a48842898483126e2f044b5487382062f4a42fc33b17e9159e29587128ac312948c443a7802a240418088ca802b005462383a6802b01444ae801518490eae1818f6c875314748a040bb9ae602ec73d402786e63c8200acc1f12fa0e9c028895d002a05b442f8bc7183e009c1d587e5106e3bb41d481f106e6456c43943a9803a159c2b08559075215ac47b846e90c725745d6894d12fa21cc79a8920875700741d5853b129a4edc440485f874e01444ae8bc7127921663908f8490ab0dbc90c48338736079238ac0b9237513560a486df06de4af21d6c3770e290e9e44c801d0752) (ReplayFast.packedGroup 6 0xffe00a91a887fb00548d043fb802a46ca1ebc0151e750f5600a8fd287a300547e143b7802a3e32177c0150df50b5600a856e8053005401442ad808601a420c83e923f20f32155c5a10aea1732148c5150a3a1fea147d07d02a907be0b08a50833715c41e8405b8dca1b8428686b70b2a12aa019cff7095500b60cd802d00661b9c372805b03de2354106c01521e24efa0f7c6e10dca00b41068d030a1a448400a80070dce1b940f7420d802a001c37386e506520ccc97d81efa1e215bc2dc81da83630bfc9274171800e05c45ef8be905262eaa0b8cbbd05220a545d9405b83360744019802d03de083419a8329000e0b5410f86e70a1e1b9437083330a1a016c715855b25f606c202dc03303de00b4106805b06660cbc17790911dd5016e19a850f0a120cbc37086e300b61cc433f82551e9a11c202dc05b00ca142437086e30a1a3e8c0088013201a04a40b884d907aa1cca106c06505aa143c37086e30a1a150446a88490e6a1a0422c9107095e074407388bb173107be019802d05aa143c284832f066614340f7903b11aa21243408459220e12bc0e882ed00b6138c034907e83df00b4197833303de016c0e882ec83df07bc0318085007e010c91941ef8a12143426e8e7703dd06c600a8d030952162c883856f0bb218c422c419b805a001c41f81dd00ce066c83e87d2833720fc00381dd00ce41fa071c085007e0552016c02d033606c40198c1101c610341eb8c0e81c730440038bef03be001c5ee85790b4a17443ff80e31816010c3fe8fa71f9643fc60641ab88221322016c19b006600b41eb8c0f035634540e682db269106ae5cb81cd01aa2dba016c19b036200b499d8c10805b06c40cd8eeb000e2f740bb8c151822167c2bc820d03021b842a281cd0ff22dbc3ff8771035600b40c78c0b0b2a164460b8c130d0e179c58f89190d4506ae0038bdd03561fe2106cc11082207345b7419b841a143c28491d70336421c106c19b0362001c106828f0556037c5b442ab855a3edc87387ff0ffa1dc47d387f7000200b44028b74851f001c147906b05562da406d8b848557080406f8b62841b066c0d8803305560834147c0df000e2da41018b7a841b0ab410682ab051e3fcc2e2807507f60edc7a443fb8cee433c51c43b78a1214341eb82dd05b61372155c20d000e1b9c37286e10b2218c431b8f7503bd083600383350652087c835878a833706c41068c3703360aac156c0df16f10aae19a8329000e087c0fe8be30b0a00ec0e68bf91f4a1dbc155841318910aae1f68e1e833706c41068c3700660fec0d8820d186e001c5f185850076066c01986e70dca1b8428683d7055618dc2218dbb0f761d240c782890d6e12a2155c50d236108360cd8033000e0cd428783290dc2083415582ad0cfa0b5422b91ce85ab41f403482d4855b100c15683b7007a07340428bfd00c6355c5d142ad8e8e167c20186770a1a0ab41eb84a8855b001c37286e10b1e1adc15687c517550ede0038be70cda2e3a155c0330336083420185770cee001c06f8b6901c60aaa147c00703bd083633b800717c208341008b8b051e0edc06f8b72876f2fcc0038be10af200f41db92bb217a2e6a1dbc03d21fe0eda147c0df039a2dca106c00717c219dc1068b73082200b43fb87710555083619a8329000e083410f8be10af219dc01e828f187607345f991ef21fe30ca147c3350652001c10f867d07fa073414743fd807a1b9c28486e10dc619942e585bd217a18d2147cbf3000e2f842bc8335065e08ac129846718660edc85d420d8cee0a3c5b9820d066a0cbc50d867d039a30ec5f98255046627c2147c00717c210440168a1b0fee19f43b88c3b0ffe167c3fc419b836200cc0038335065208840cd8be11872080c50e8c37041b0f5c40f419b836208342878455000e0cd4194822107fa0a3c2d085a50806111450a820317d6066c5ed43fd8066001c19a8329044206c45f18203088a28541fdc40107ae3152147c4030ce615f42228d5b0b9d08360038be518be19dc2c28403041a16842d2805703362fea106d0dd01c61ffa0d8c1cf00661b9c19a832f0dc60a3c0d885b708ce19fc129866483630f5c003833506520cbc37086e303b206c412a822107f60ff45be8c5918d20834207867511120f5450d43fd800e19bc06f8b6b16d22dec119820313ee21fc1ea43fb83b2303c60a8b6f1826103c334891d163a0f562ef8b94851f00cc37086e31dd619fc029420d800e2f9c1018c6883631a04029c39b0e6500ce0d8803318ce014c629828f03b20fe45c141b18066319c14781b1039e300a0d8c01500a6314c0198c670dce1b940d88c710b6630741fe800717da162c2c38c4510da31b20d8c05318a6354c60e403380a6314c0038bed0af200cc62e83fb036231d425a83d083630a3c0cd8c0300a6314c0d88c71006631741fd800717da15e410641b180a6314c0198c5d0dca1424371850d0362300c7dd805318a600cc62e83fb0a12143463a84d9115906c61fd800717da15e403081b118ea4714816903e83630fec445403380a6314c1fb828f0066066c601800717da15e402981b118a508367cb8c1c836315cc2dd91ef18e100ce0298c5300662e0c1ff800717da15e45b89000806731d414781b1039a014c6298c0300ca001c5f68c1d041a0f54622907d1722401c01943d580ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc49040218dc205441ab8f1711ba05441ab85690ac6060400d802502fe02ec48d8393072a0dcc1b893d5113e0084332814f12e2048c1ba893d047637dc0978dbc86eb0dcc1ba884a817721bc1bf837b02c6059c48288dd0ad2158c3328845030215b439c86d30176228c47c89f1116902ee0c08e3d1bb639fc05d82cd114124160a883570c462d4246ec8dd06ee241246ec15106ae240443748af8a16117c26c48a384de099c4514021803600840b380ca9153005c001486f82ea21164be898f120a21144b3837f06f20e044ae897910de09bc1c787a71dda4d8c46e486989e648f23fdc3d90ff521160b78025003624144e4837d02461c7ca0a884515aa21a408689131a9521164e4871f22a217dc4c7890506fa2574a0a835b04de0e3c3d38eed08f612044548d73017203444b5931324162112454c84b115622a465a88d5115d08ee0c08e3f1d3a35e46f2823b1096043445049c9939224124f8c263017527261ad88b712f2259c97f886e931f05cc47e498189421bda4bed12502a11c66295871892ef004c00d8085083a11ba44fc18302fe0d3410f889e92371b8448d4971830a05fc1a782b092d722ac05c885a873b0c141ce495d85fe23724a4c52b1291254e3919214929f14ac8bd494d8f4e3bb441b88e892931c8c2a149478a3e3e3a474d1dd200a459244ac527241d224e28a853a82a3224c08181508f671c7c8c44151912606140bf815106a61acc15c415192e61ecc17c8151112623a40c2817f112a237413492db06ba1e9c776835105721a845e784f90a2a3e3c4ac816f10dd250e21581d9085124de1a88154924b14546e9491d805a47e2480c6e307063c5a474c89f11f9224e0a887b3113e0c2a0a8c89f11fa1ecc18282f9113e225419e826902a21ae4474886f06c2489c3d38eed11260df41bc8979047e22da449c86f06c23bb465a89490302061417b8893020e25e40ac88e1120123a60c08183030a0dec0b7890505ee25644b98161023e14546528949185222da0a8c2690306061447489790dc60df419b890502a605444b9891d02de256428a838f24d61ea44998ef3260a259248ec55b0ada1adc0ba886f06c2489c3d38eed196a3bdc4a448e986c6489c3d3883721e625640b788939dda21bc11f88e9116d220e1c087b78302060c8e947b3913e23f444990f1238e227c0c0817f0f6e0bfc48e85e3084e109420f8967110624dc8658dfb1c721ecc23d89251b2d24de731813d08f63674492c933029e3d4a3dbd0f1238e227c0c08013003605fc04285e3084a107c4b388831c96393470287b71c6d224e87880130036422a266c4cd09ed220e44988f904da220a44fc9370612227a161c92505820b0c6e742c1859a0b0471b49259cb20b046ec489f82fe24941918937030a4b321bac89f06e20dcc450837500360094091810d05fa0e4c6f2493d8c7602ec11a82331acd24de44a892506ee0dc41b9837506b6231c4bc886f11ba22dc36f814904e6219c3b2823e926313d484249258ad600b449281730dc605b44ac851512f221bc1b78c211e6a2522492c56b0dc225ca491ce191ca608046934921830606141a4833692370dd41a68f16923318bc5a8489384d209bc449491785f60e3a489c0b91169243e8fc8437005a238e165814f1f2522f6292836106020cec0c0818310be493c45d87a711c622f41bc936a904b136426d86b9020e2092485c5e3238d241637083591e2d240605c88b691df1e9c27c90e291d30de40c0818326d52386366909891b30dc42b5c34b1e2d15161bc81f104b20d5419b8281050615ac05080a700511406329871a873b06d47b642b78a02224463b419f91b20dcc0f883471e2e3c0c474819f06e60d1c1ce88e111d207c446c82b725ea151215bc21d056e163c37a85e90cfa1dee056862e899309642648252833f3ba40cf80470ef51516053854491d307c478648e183e223641a38373029e4b3c19b48d9868e0ccc00392cc817b096480d80bc91ab14b41ec86349197476c0ae48c38776115c27a850b095523063169270841f4d4410748bb86c2098c93d83bc83f307e469e48ad842211bc083863b262d20b612f882c914f198c7ee489d89ce14ea44dc0ad1a1d0bbe177871691171b2436182d49113147c1de486d867e44e41c647f78c4e1b8429a8473091610dc238863510da1fdc24d86fc90ff0d64080919490db10dc23886350fee1152424c3d90551210e1b1885e8ad707c41298f150ad6087a41fc1f1014203048b0481f84d2452a406c5f705211e763ce815c900b14ac38b82ef0e31086e32e865705a9085e10b821b066d0b0616282c11c750b0e6ec82c31b911fee8218a86808b022c02280148ff31acc93a927285df16ec79685e905dd1fde2f485bd05a91f4e29287c4877f0efc05484568f8b0dbc776883723ba1c14058863b24491e2e29390b68f0314cc21e865708e106b62d381ac8da31b5c6ae86d0802b005467a477b802a46723b8c01524ad1dbe00a90c0833b00540ce4747802a467a37dc0151ea11b6e00a8b308d47005479c45f3802a17ca339c01527d519b600a89168877005421d4631802a35d22e8c0151965172e00a92448b5f005482b457d802a42aa2bcc01525d902f600a80bc8ae7005480b4571802a4b622b7c01524fd151600a9114899300548e44445802a451a203c0152475) (ReplayFast.packedGroup 6 0x1c8c39386e311e623ec8fc847b11d91fde13787f692431c9c47f8723067e0d8445d895901620cfc4b488b904de198c1c692250f523bcc4904959952a25a24a6c673095a16548d3492192d2457449a48ad87b222b248cc3a50742043c25e49018a6244aa47ec3471f8923de2999352832b06542ef81e4919f16dc237408da516040c13d8351060a2e1c158800724d20234467857d2569237695a8444919f09ec1828b87227600a2466c1f1064a0a041108f15008e00a2422c379036a0954422833105f2152245ec2b9095d0dd6776883706e907e621b83590c4e21fc37085110dee15b40fc848d0302101c68e93c507ce00a2451d1f9086e14d406492030a221bdc68e848d0ada1b6c99693c49117188c38e915091070e8c1d2875690eb0bf417f8a8490a301bc7eb484fa3f2441a0bfc03b02fd12e625c84b51bbd212e0018a88902704f464b47f78bfe257a3b7c52921611d1e6ef8de3096a37820c7c2951f8e063a177c58f0bd60602009c01305dd1c4e00988508adf004c2b746db80262372022c01300891a8e00987f68437004c10d46738026222a0b8c01302e115160098544802b004c00a466d80262e52318c0130edd0676009819c8be7004c3a345d580261b6a2e8c0130d45172e00988a28b5f004c563457d802617ca2bcc0130ce515b6009866c8877004c21d4569802618c22b1c0130ba1156e00985ca888b004c2d74407802615f21ffc0130af10ff6009844487f7004c20343d780260ffa1dbc01307f90b5600983fa8573004c1eb41858026204a0c1c013076d060600982d48053004c014417fa06616142ea415180ba4122012d0590df1008694b850b0595006e098813b1941004e0bf818302a20d5410f8b51030a00842ad80130d02471c1cd817512021cd2009c15102fe060c1aa821f015a06140098563030215b400d8901183a38f44a6837b02c61b4c6ed8e7f059a213a00dc17f030605441aa821f029e0614009801b004a05d49a78c1d1b46048c4a68ddb072604bc72d4185804205cc47e8185110605440b7835512422d442fb87130ad20ae44bf45698026212c78088ce857321d445e88cc830b004c0a88183030a05fc774834f0bee23dc17c891905721a842b4838f0f523bcc7d689728e271c8c389491982a2060c9c448f783060544786814f12e1220e0a8855b110515a618488fc8ab715a42ad8355015a2462441c151030605fc1aa821e8e2714ac44181510ad2158c2ad856d02de0d5447b8b510a861c4c32889768e27256429585630302060c2b6817f03b6077c185867b0e2613bc368496786da3bf24b1cf8f1dde3b924afc51710d9233e1c7914b0602233a4aecee5021a4b4a4acc6e306fa3c5a4a6c3551e2d24860568625124124fe27a8542927b19449934939821a2392499c34f1ab91c661c087189243060c0bf8355044d246e28a886c9227122427784dc9217149c9424907832a48fa482c33f036123e60db80c704ad23c61e5921091df078c02081dc85cf0b9c170833691d70a048b54773a3f23fca37bc48b08e518361ac86fc8aff16242c386f6802300440068128831b11242bf818d0ee61832472c361234a23bc8cc48dd8be6480a46dc33f0eca3bb477987a712ca19d41c648d99b4a04b466448d782ae234629c8a9a85770df415d489f84be227a457c507115d085e003821691030cec44048c780720ee2462c2fd2355224605888908f1713bc3c548b786921aaa280c3810a010eae1b883aa916b16247fc4571865a15c2458c00717b922ae0038bec84170d041054365a5261b4a0d3c179034d0afe1b282be91471b84998431f861e0c7a13ccb4504f1174629685d0913f0d7c989419d8b960672432c33b13c9216e19d91ae8537161c14d4859868a492a270c37109c111461b384508ae30cd42b848518a5e0bbe1a6837705dd201624487b789e22122177c72105de21623bdc361003915be84c866303f215ba379cf35123915ae24684aa853b07c4379423b983214ea0b8c71f1009004e0a88013047600841a48b51030605fc10f80ad0ad60a7446c8173029e25642ad856d0d6e11e4462830702e10a7614e801b004a05cc0b68123282a1dec3db884f91ae11e446d47b7909e1edc42d847910c9213e49c847912bd1ede2fb810d06ca213c28a851f02ba1d9477984790f6e2312427c18112c602e498b82331a891ede1a186f08ef722ac23c88b08ad722dc0c1817f0692087c0c0816d029e50544b88393073615ac601823117510a760c181850dc60ddc19b423b802623f413188b681771b849734013804205440c0818302fe004c01380bb0692008c10f85690ab619543bd4013853a05442b4855b0302004c0c1801b02fe0d545a8821f015a23ac3178883120e1edc42781d9010a433433e825704aa4f64058837f11a221449d2912311e21ae4296823a909f06040bf81df0bc611dc47247b78026006c878890b01090a760a8829d06aa0be4180818502fe4b34463429d8ad2156c0c1817f00420d545a8821f015a18bc3db85690ab600841aa8b51030605fc10f80ad0c5e220c2fb837906fe0a7444f833f12e50a7643a885b109e2f3428b829d0f5122861c08336913f06048db88450f5224fc4bf8ef310df145c4b2484b92ca145c4994845929a46da1bad1dd046a459211dc01b004a0f649db850b17ed044e13981128177)) (q (ReplayFast.packedGroup 6 0x3dec35c83a08a9712243a043a182da11fc42b839f8912211a189c6df0a2a001428e83a5074643d418d8f7b0d720c4c244847f108e239a189c515074a0e8c36f851d21ea0c4c29d87e71de61bbc3f7875106363dec2a7854d0a960e845e688270d4d001636f86ff0a3a001423c8928800b1454374886910c211fc4888005077605b439a839e90d3145418f46f3a2de05d218ac15b12961c9c3e783150de605b4438940f10d23cd423f890c90d31b7c289831e8de70c5439387cf02da21dc43486f3127521a623c87ce862b25d43e78869281e0c542898934862b1c9c3e7851d0dbe0c7c18a48698dc211e48fc88ec90cb1b3c0c1485da3f210dc372802d252e0b5427883bb232d214e74d84e2908f13c4543481f97aa49d4306480d82061fe45ea472782b61c9a3eac52f09120e0c1eb928d02d61f1623384e28edb122435981030e8313c42564727929625ec37187cf23f21c6e23c89348adf1c5c38d86510e750c7e1d283a30292147c87a431d8922045c701415b8f9e056c18f856f11fe043c23c831d0a2a041c00287270e8224ec241896d0db21cd487485518a6e10dc2a883bf0dd91d0608387410eda2504241871d125d1db643f86e109061d844b7853721d21bb637684728ec314d48cd4741800a1bfc39c89350c4211fc932891e8e4f25d449a8bff090625a218ec51b062b14ec3f78751074a0e8c18a90f506360c4c3934315863a0c54393c72707150e7e1cf83a50746310c62090f487430cec18083a08adf1f3c0ad831f000a05d21d0c3a5074608ec18d831d21e90c7e087816d063e11e442e431f863e11fc6878856863f0e1423c885d015a211c3a0848308fe21dc4358857068a41c421b9297101a21ea168c31f05a1056e3e7815b07420e9428d84bd0e9a1fa429d85150ade1f141d083a50a3612f43a687e90a76144c3a0816d11fd1d0642e885322de120c43546ed891a0ffa2b7c7cf0a360e841d284bd02b61f543b087510e4e051c06f838e82b70e841d2851b097a1f543b681490e820574931831d0dda144c28a815d06d649f40ad897b016215bc00988bf127614cc7a540138a66004a2b7c90311a6229447683590c4e15ba0a2c0f3020203ec0a2810708892076231906f07fd1f4639b80308f9f00144ad47c590ee05b448147a18e3e27ea3acc3e5010900160b9800511fd10e621c81808ddb0e941d086ec846b1c7c3f640218a4e244a002c16f000a13bc00284e512961d044384005800a055c3ac400590e2001411a8935129225ec29290850e523bd43e289750042225a002c969000a120448f4757805a144211ac47b046a25a2281c3cd10f108d611a87cf129108d628182350f9e1ca4842450388f625a211ac16f12f625d411a852510e108d628b87cf0a52001443883630dbe0e941d181490a061e843ab810710821ebc3b291652456452c8ee863b046a1ae4058846f1172408c7f988e88f9f1d6427284ef12961d0629189190e8232d20b8c38102e11e8e0888864878b0f0c8d34005800a1d62108c3d905524ce4108848f092219fc47a855b078a0ffa3acc16f10e11c9e17f830110e2232404688de8ddb220c3e784bc8c7f1a8437885f71c0107ae3998930800b001427a8bbb03d517fe1ac817083d725ec292836f000a1b8427a90850e5a1ca40f586ed23ba1dac4208705129617fc31f89688ddb02e44a585ff86de4e9490c88df12d223fc45c8eed11021e9c464887d1e0a225a281c149074a0e8c281876d02b90016002893083d714941b7815f915a02c40af91230ed61ae4420938d07b203de41493b6800b25d42ff80050a4a25ea004c1031ded00160b985ff00120012010c7a7103d00260a486dd11fe0084441851706c20cfc004892111963bb418087a7071a09a449a88c924be225a004c10f02921b7401088830a2e3bcc19f89350012252a010c36109ea1d943d4815f02ba256409b814f073e03dc01080d11a5503de1d080d11a5d008620c889080130eec43c86a1029e1bb42fb845c800b17fc36e8149074a0e8c002890906de00243ab883b0eca48ac0ae92190d72041c43488f2801313d428b88ed110a4b7c41581eb11e500162ff800509ea00241b086dd02920e941d187a30eae1e9c3b2895900420572004c51706c217fc00284f500121dac0ae9219020e00844ac87a7106e242c96f87c512a100861cf83a1026e04cc6d78da90832326a004c33f0bfe21043d78bcd12f645944bd84f50c7624d446f8021118602b442285f70132225c44f88b8800b1b7427a81490a9e0024002854d01e61c9c0b989210eca1d9c776876b1de6220c3a687a71082145c442833f06c22f34465885f027a03dc48c8759103a1b043e8897a910b25ac47683bb059602b4258850b110a1a8494b834525f91c9e27a8131025a04bc393839b026204b4097810f020e03cc4af88ff0dba13d40a483a507460cfc8db87a7106e1e8c28b890b073e0e841dd82cb1d46334424680a3015225c6034802892bf04bc087810701e61b7427a814912be220c28b896b067e46dc3d384f5106e230c485c9411252242c3e8496b918623b24afc12f021e041c41d87a912b22424479890b2455256619f91b6924349f40ae836112111c9e1cf83a11d163a0c20c8cc88bff248427c85230e4e0d84391896904de17fc436843711f717dc94b45ff84de21b42ff89348e4f) (ReplayFast.packedGroup 6 0x457450f83510da2079c348420b84160e32122c33f048a0e343d48ef322ba287c55e893913951c4619f88ad106a1d441c782a386022a5a121c07d03d60a8c12145f98dca3dba151c0ad0a520a8c876856d077b1b9437b42a38d2a20fc91280c70571089e1aa80ad0d2a0cdc15182268487181c3ed81eb04860ef4121865513b62d349f1833f107e07c409388c1236e23e43d382b9277a0b5c138832b01e200a21dec33f0bf22cb42a883bc8bf309bc5a489d903624f8c56a455186c60d844ee43bd867e0e343d48ef30f4e20dc28b915d10da374c4a28b4913b217e43029165245606c42d3868f0d821f843ee424586c21c42121c38103e21b8c1aa83370cc6426434d82451e4229bc5b6420b86c2276a0f5c60700fa22bc0f5820b14d60ef40b792810f4e201c0f492810f4e1e3421b852904c60d7c2a892090c76090c05c89da8aa307a494087a904c60d7c19f90bf251617dc436814b09f222ec4ce43bd92a61542105c1eb115e181c03e87db14d6082c94087a70f1a3bb421b852904c6229451489d903d202e41de824309f218ec43692092609082e4528a2b25021ea43c4826303d2180441c814b117e23220f5c8af1dea01f44578607070a082c37181eb0059082e21b852904151f6e0b7807c800b00143ed47df800a1f7a3dcc0050f711f7600287dc8e7b001439e400b800a002a39fc0050e7d22be03e8607118622ba464c09925162672461ca6b02de229494088c30f4e272c776884d01720564597810d0e464c041be8abc9187145c131886d11862d3442689da918717dc39186510d11230617f8ac8915f181c457807c917f0cfc05c931a91732cac95c8a28915f05bc5a388a5067e09bc1c687a91de622b68ae8b2c914b0d841af899490b31254239480793121f4c51746d793b61f4c5a6465384c207a442c460780fa05cc57645fb81ba341a2a8c4370a521b8c288843712924c8424a8f52872318ec962438786fa1c8c980427d8cc609c67bb848d080d09ae40380af1fca4382105c0ad10c61a5203ec07d168505f631280ad2259052e77986dd12ca052c7d6414d867e0d7c1c387a90dba466430081e904d6052e27e820a80fb2d2c138827d115e11e4329839104d211fc23c85150a6a15440d384370dae1e9c3d487ad0f123bcc3aa89650bee01f494b8a5880fb001428a89650bee42fc04c86070bf63d6c41b843704d20cfc36e835f03d208240bb88a50a3a1c14381863b0c861a3c0be8f430fba052c0a680b10fc22644070807d0d81229694b8b148daf4a048a58a6c834f11e4596407d80fa069a1c8c4790722098c4f98ef514b90e4623f84790aa20e4477a8437142e22b44f94391800a11e428a8a5d165e249c1af92810a3a4b7448d87a70af620dc38287030c8619041da868f0721194e9888b2c8aa31b8c5968551127914060f8837f0dc614dc280865326560cdc790869b05d21b5a19ac37b215222942be850f066a4eba457cb4b04fa0cfc138848308f211fc5958b0f0a6a10dc1df889b145222bc53480c92406453c68e8f430afa2d2431d8ad50a3a0bfc63d48af84d210dc456c35f11f6246a348d41b107109f63488aec817b07c41aa837f24820a7c9e883fb04b202f407c92f504fa14344c248a58afa4a6444bc43f275d22469a28242910b098c1af81e92492489a40cc3bb09ee3cfa368c29f0da11a460b68270851b1a842fb84e51c0245220bec005106e09841b681e90f3e1c14381820902fa1a44321828d103109c6138817490cf0bfc94d471186ba26aa31fc63f0ddd09c61388b4289ab06d45cf80b1250509c613882be854b1c44152427184e241c45a6427184e22d0a163c655004d09c613882c708f2120c23f8b2b11362c3a163c27108f23bd45964271968609c415fc483168d09c613882c7110a276c1b784d510ce2d2c1a281490dbe29ac564823f017207a415f486785f20dc45a5834514d61c561b781490dbe08fc05c81e922461ae495544d58e2a27ca138c271058f0dcc4ed917514562d2c28a8345159204348f882c7262e4524415863b0bc64704378427194d62214138812710ce0e6c26a8dce90cf376c26ac9db021a2b22138c36d0e2a07a444282710736276c11f80b90ed2448c6b4878f0d723c1c9a6823c84e30dc40f4836d0dbe105c60d89db047e02e43b28769224635cc3c786b91e0e08f40d282f704e21354433834515311c565168d490e2a2622442ca6b04c228aa441c3fd119908b63b287670e861e6c11646a3959a3e3a316c6ed0d450b2639082c8894f09944b1445b8c5a3c4c21b80ad0d2a129c22d487b87aa458243bc1730e61152613d83050a9121c60f888c090d703ec1654869915e357a430c48d2659215e1be86cd0add209e1a685d48bbb1774346477f89121dfa3e7c34d0e421be23e2ccc10af91d0694684890a6e1f148744727878e0f2438dc21b0dda3d0a002c0050f9d162639d80308adf14cc2b7454f82c211ba2a6c531086e235428883bf09220ffa22bc52118f50f1629883d702d50e9624488d5086e0b2c0228f9281ef0f6438287030c761ae407b43a3814602a401443a18b12161c306431f87ca0aa218dd21108ad0c5621f815b823a0f5c15c83c4800b056c00284e712950c4e1ed82d482b70014272871b0912243a002c15b0e4e1f3c18a80050a2a147436f83a507460c7c18990f50636))) (q (q (ReplayFast.packedGroup 6 0x156a474c8e908dd24ee296846f208640dc27149398506067249acb350d3a1362497c5cb029e24b608c88ea9253064c48490970445249e7a488a49243291c45249198a5a11bc2368829087a2462476c3e507c63ccc476852d08e210fc14d85e50ac607744848217050a00a2476c3e511d917a62f4907d11d917a614d85e90c5e1c8433248ed91da088a452c1e3114a076a2c6c1e303b616347154229845212ba48fc1df24f23d2248cc5bb1fa1244e01984ac9223092c424490f89062cea486cced199a487c74a40b5816a3792485c06d00c6078a484c19303b9204e6928e79027e204a481c553218524060f188238a5a0f64244912b10462a1a47fc39b047123ee875822291eb064496b8f0c91e73ccc7f084de91db064c042444183ea00a422088dc91d317bc33248e79fce01ac1f284de8b2708942c9821e91871a742968a87118600b419b469d8a1a1a7419b48df8a1e4edc01648dd8052172c04b45138a2a144c531475990921d6415448d3891e1a749868180919304641ea82e6814f029c88682b691871a7426c84dd07ca3d1a460c5df284122fe2da869291730d3c93348af87b24ce2165c0fd059522b624484d900e6408a07bc4e501ed11a61318468914b16342f248a180d6400a44bcd7301aa330a448c5df0d0d0f0e1e1842890db0f64296821107ae207605f8fe88fab010c83646f788be1302052c6f7014a00a21b2c6e303e22282151c86d0d2908e629c817504721b8c29784890a2210fc21e87d526ce194416b835507064854151928d078a0f5c46e801901f61b0c36486731d360c2c0aa836520fa06523eac539047205d4371852f0912144421f843d05ae0e0c3ea83c505461b2440e80fb1f2a1cec0c1881e911b178c34687090d0d221e0978e9490f70894111804b07a921d60358f4490db02b421b886290d70f942e542a38546111230cc61910ea2ac22cbc4830b2d2006137826314ed186643a861885572004155462b82420464014461986022a02113c2270c5618640c046f78dee00a241cc6cf0d8e3f3241ac0d71259171e36785c690170284405459d8a2a144c59e42398fba167429c817504720d5441a84f1104d20d6244890110920f940168d5f087e0ae4439423982c20b5c08e81170471209e23f84791615203e74a8de5026a33322cec59d0fbb02b48fc8d0f00591bde1ea8f188b3b1bdc28a8513167a1bdc28982d7091214e40ba85310dc2144421f843d07ae16740c183e3120213c498146f785ae14e40ba86f7022e0a8a37bc2d7091214e40ba85310dee05ac195832f06b6144421f87dd07ca00a415c80f08fbb1224298890109c6139435c8f7a8def0b5c244853902ea14c405f80c507fe0ae407883330dee3a6c48084f10fb9202e05383d68fbb11fc56c464583e219123d9c03f17a91c0630b860c8def3a6c15484e309ca1ae45e5464586aa1c02311c33b2549172e05086f68b4f0a0405d459da312183431187388aa307c410f42bf87fa241c0ce42a387fe047411cc3d707aa225a0fcc3fb04a907b60dc882683670e4c1849028821300ac0b98b43000a00ac084916f034d04260158173057e2d0a05ac12d1b4d02be07d887b057100ae00281f90b4e1ca45ff802a81370fec344402b95da00142d381f9224a1f7457681f90b4e001489287292312454430785290a861acc151823902de17dc1ac86670dc224c42ea8497094a193421f8bd501324a8c057907d005616742a885cb067a489c3d387a91dda1e2404d9187255205ec0f687b31016477493e9363016202d4084846f00163fcc3c1880f0366191406a8cb69017272c23b89c28f672cbc23b8b148b97287c23b8a16847305bc39485290a864544307918906b244944a78651140a172c2e0846f047212945ea45a7968e2bb40fc880b000a116c0b787b313b628ac2d3887c8f6710dc29486e10f66125c5dd480b968e11ec5964807817207aa0fccb43000a07e43ed81a68fbb09a451547db8c4242fc054824302e91c9e99b81748def029c01441f9857e07e45e842438a6a18b20fcc00506b20afc5a086e10902090c5868437077e14cc7c981f90c4e18b437b821b24111c6e29b83590dc221fc31386f70e351c46246886a8c5b0d64370862c8daf14d40fc469181da04a403882528c2f18a430b81808c0b03e401445e786f2455a2b3c2e90d362db228cc3c709610b4637185370dee1c9a082c519020a091639291788487120c594420b8416056435c87691dda159c3c787a70c762242105c36105fe04340ac87690ece3bb43c7879b0f4e0b420f5c36112b900165a5807d0c0e07ac12180050fb6091410582690aa244a42d3c6d70f4d15261388e9a84170cfc51786910416201c3d342458a561b8c21b8663110e14441df827084170d8c8a5885f04d227fc2a48988800b181c121807d03d6082c122816f0e220cfc002826f04d222e44c4865510890016303824300fa07ac105824502de08ac3ee8667000a4ae4596400586c60cfc1c687a7106e287c44689890a2e4594915886d1ba6179c2d3868f0c0a191440580048fbb0d8c19f838d0f523bcc3d388371dda1c4445c915d143e272c47291dd22ca48ac08380b10c761ae47104711867e1a4495c8abd0362272a348ca0703622622122cb2f257228ba105c33f129e0e040b79099117209bc38882450d96082c3d487891de6) (ReplayFast.packedGroup 6 0x4d3c0f888b706121a744fd802d066e0c7e74d83de804b1b840129150849708e404b8ba500ee22dc0e68440832f35ac06a8cbc81b3341406c8c8c812f065c11c80770726247404b4197812e235448e4097812e08e41a48077269e065c18f824b10090c7e18f931d012f025c58245458a2a2d82284c4eb14b500960128616898f177c0c0431f863e01dc11c930707270d249a78f4d100907d60fa92f2863f165c03b8239063e19ec22081d903ae3c3a18fc31f0b2e01dc1c9821d0d190e4e18f8239069201dc9a785970c9a507434683fd04320e4a220c89701be035c64943938dca053c1c983370d2e49d218fc07705d320d42fd8d72837f06fc18f833685b323843984227974a06fc2a240a5974a06dc052419f80d63d1a03bc227047201dc29c81970736067c1b981f1069220fc17484410e6202ec24484f1100a2a1c17282d888830f64296837303e20d2432a93b71fba009c46f850b018e0cdc18f8f4705da1a6c42943df8a5a0dcc0f883490d3a144422080c708c6101c1ef8026888314b47ee8ba50cc2097483a84e285d320fc1cd819f0a5a0dcc0f88349005a0cdc17487310caa3f7401380c7063e1a746af82d708c2101c1efd3cd05d90c7e14181c111050ba61a4837303e200b419b883f0a5a12246af82d7087a0ba40638e9b080e118c15c93cd004e0bb446488ea85db3d1c9f684e285d320fc7ee8ba50cc2060c40f81b705710b6629688c30d3a1a6c41e86d307c6136a113c0770472229c06388e103e21ac439286e306e60d2419b8f47100a08e447090990dc60dcc0f886c90d86089c582429b89120a1e4898a8684531b846af4225891212aa10ac52f26a907ce0b08804832713c421840979dea4c1a03bc077012e018c11c834903263efc7f380cb043e024c0038d5e832701dc04b8239072a23fc298816103e608541148063010a064c01e82230c3e089210ac1f300ee0584298809700c623fc1148085032600f4111868112124e0410a41f380ee058411c8539012e018c1ca88ff069207cc14d8085050e0a6e0c9803d043e088c1988fa105da1cc40de8629129507ce04b823911fe01dc298816103e6020c1ca8287888a1244278875883e7018c0428193007a088c14d81f326fa0856799903c83e724a448483e31e3e40f204bc07704720e5447f83490a72025c0f9821509e2178c98442158a5a06540168215044907ce0cb848900ee07cc278891083e701dc7a68539032e08e447f80970a5a3bd4395872509120e541a4802d03e6214c27282d8845313c41084225844a1b1c367819c844b40f417883e31271065e0b68238812f12241ca834902da14b404b84f112220f6426c88490d9a0b949cc80bb0e61025e2968489005a065c04b8853005a1b341748730832f14b44a4822500da01ac485858d032e2292112c949124e400c2df858c842b01ac0b08f9927720b9c34081e283e706544b088a903e6234c34e85d912163e620f9c52d09ba0c7c14390ae814f14b49aa86cd26d1025e016806b02c2029c06588c9012624842c693b480ef01dc04b81f309e202040418711014907ce48e8096815f12248de87dd0109025e03b8239072a23fc1a48097015e085404080830bc624bc0aa82b901f621ec0f984410cfa187c2fc821f030207241ef85c6842b1cac24483950692085416b8085037648dc17688c105e60cc41e6883927e6184c257814f044902be04b807704720d241148081010624bc0574229812e01dc244823911fe0d2410a822905ae02140dd806905e61b3436784c711d108a624482d70eb10856480924d02a9025e03b8239072a23fc11487250e56025c27284f1042a0b5c04280690a5a12240b584e305b31ae4413851d05b248ac95b870285b321043b5886b0eb5085611c88ff00ee08a404b84f100ca132c7d1907d0326088c33e846e812f1cac1ca834905b202042f185e90a0e1424298821511e623040ee81910bde053c04b45ef82aa152c2e593f322d50856041808127823d147a3914502aa469c19b83c1042a1adc0ee45e989120b64041808110da1d6454383d920064f044a08feb1fb10b66395848905ae0214032806700d2230426f83cd095612a40818ff8845301dc16c85e90a5a1b84244851109e212242f7843d032600f4021803f0452088a2f4c23911fe17a403b4097857207cc04b42d980ee08e447f853905b11f76032806922550b661a483950e6214bc16c85e909e217ba16cc03d05b117be7d1808500d224ea16cc00d03263bfc11182d911f517a624485e9007a1d640328951010902be05781548bd30e5448c806907c60f642f488ec80ef1f742f782b7120224bc0dd807685d31b1c3678617114a1bf417481f503052406090892e8bdf23fc2f784f112a6178c48046b79e6612240388f49126a157c7a286b70959254e278895187b22462435c8891f6244cc4f645ef84720adc47f85ef032a25441e6872b091214e44a9814f095e14b445493f31ff245ac435903c92a708e447f85ef12a206541e68539056e065401688a9029e1cac2448395069212ac25784cb27e64f1c19b821510652546006819310664c2c0ed45ef84720e5447f89491276252424489510a5a11bc2c685ef27952546297929d03c64eec452494b866207d417886c7030124d6298811707aa24d24a4cf331241251620d841d26ed25062378d011182)) (q (ReplayFast.packedGroup 6 0x2272439c48314ed21b6182923690d7005c00246ab84da284a30fc27b060a26b2048c0910c3d13561bb84d50d55187e3de928c837f0df460440c383963db2050c27b060a2e1c2be92288047008c2fc861f07fa0fec9c7402383e20dec1aa8f15004602840df833704a6030c466433585ae0cd40b080c5017e0ffc15c913090cf02c49724865821e051a429c44918fd12fe35f84be909337e41cd8de290734bbc558483586de3082416d10f1361209e1b58c208eeb0d8c1b089d4802f11e43ba801709064c1c86a8b38904b288c19e89d11582147c3eec36110cd1dd629c81750eea165a3d9c48316711dd63ba801709861db23bac16d08f2274479a93068edb11e459f475ba13a18da3a0c301154d1cee18486aa8e27193c65f41ed86e6060c0f6864f0bb2077c12b82550be7018c80a81f705722f522f7c363234907b639581ec8473193c11c45d786c627b22e8c1b51a3632922e3c007037d134e55287f51405133e15c8154898714bc12243df86da1b7c562402581223b8c94a401788f229842678479002e00941ef85130e262cfa1efc16d13a24e8459c4025802e11e40129071167d009600b816d08f2274400b8479004a133c269826103d2145427c80b92246259c35c863b08fe130c39591890a5a0c541ef88a12079134e0b689871e6a11fc50a44cf8b2e005c8388479167e11e400b84d3002e11e474684ce89a71d0479a84cf82da2742261cf351611129e8388a7c888b047c4968444862b1b846af843f01560f8c1f28183098508e62eb868a81ef09841338a3a802f4c1c23c8017167e03dc23c8f3513a103de9838239099e11e42698315094e005c2e885ef071603dc289c515167903de3d787a50f4e20dc59f851d01ee4882253c33d067e289200bc4d308f2005c2f983150a72215c253859d0b8e1d042f7873b0a251d062758b068e77147c8f8823b067e2b0a289c47f1381129e18a853910ae134c23c80170e7613e47d885150a262cec2538ac28e770c5429c885709a611e400b85f313a22ce45608b3d11b63b9a00bc315002e165a236c64708d91c761ea88dc874b13c41d242c18d720b020f9c50b10e505ae0b581f28db3187c448434f869e4512303c6e90c0d0b861b888fc84bb0b8412e46c3804a042235bc41922011a760f88ca4873b0de41ce45818b02231a309c36910490bee17d92588bf70d8446541a987da06a21efc6a90d5e0f7a18ac315260d0e863708d5f087e14b408f83a11c350c5618a8e268be70d7c1b08992862b1b8440283151abd17be17f8ac08b8f0f6429693670b8d17a628a833f047517461af836314c9171e328931d276e3b8c285854b87b214b440284f100d63d144a684d8802f14e442b8017242911b6326846c89a711e457244cf823e2012261c2b9103d11b60c1867d0c190f7e2ad856287270d7c1c943a1818a1b8424482b90156214c432881e8727097c305891a865b0d7c12f912884b70cf441641f383e6294c13689ee83e7099c1308a1082d709bc131826913ed005e29c817503e6009429c816b017e031412d84d3002e1cd480a85d117a905ae0f9816b07b214e412d84d308de1cd4326867d0c8e17ca12dc1f302d614e43b6873a83e714e40ba825b03e605aa12dc16b07b214b429c825b21d21cd42e3873884b705ac1ec85390db214b4012811704b611bc236867d0c8e194421f854b0e69096e18583d90e721cec9ae825b07420bb40ed842712310bb60d1804b008e2f5212dc30b05da0c7c12d81dd12aa1832176c30b03c505ae29c817505da14e40b584d3101a1cd218fc03d0f6505ae1c982ed02d60c7c340832d0e3a14b430682290a16118445f84e2865b0bb418f867f02d6031405f83930a721b642968735070623dc45a84cf26723b8c26186730572162c257431f82d603141c9852d07be0c7c906903c82d70e4c176852d0a7243a40b58735065a17a433f8681278e183493083e3030517a629c839321d21cd4176852d07be171e237903d0cfa3fac30643df9e660f9418f43939e9a047417685390726134c00b8735010a493401e8bd4872714e417683930e6a047408b86d90a5a00941ef831f0cfe1a04238843f087a152e0fd83590c1a3f8c81543df9e663d24326846e872714b432883830ee90bb629c81750a721cec39c852d23264d741c99403018a0bb21c9c539023a1ce49ae91930e7614b4176c2ed101a0c7e18582c685db4eec03b42c783ba44640f141bf83e206fa125c4f1204507d608f86cd0e8102ee79980bb0551066e2db84d883270644902937303ba019c3b880a111e902ee799922c81571b9c82640a58a5a4d5486b821a812f3d7c917822080ef0e842f2402584720d2403b8097116e0dcc01282c7243a07c40e381b70aa248fc2e593cd07f90096012823900ee025c45b837303e20d2405580a50d2a02b42a880070ef2101a052c34903e202ac78e83731fba2e9405285bf038e4f340fa8180804b025c12580c700ee27ec11c88b706924d3c1848645017600940e98085247e15446e5814f0a9502ee1a481f106e61a7406486e1063e02ea012c239012e0dcc1a481f10496032403b8645080e4f349a788b706121a7406389fb0a5a12cc1c983eb07b2064c01381b9038e073c176923f19620cdc6338c53004a066c317419387b215b42f081928727025c11c83730496032403b86450692) (q (ReplayFast.packedGroup 6 0x4f92178c5db010210b2048ce2700fb05b4048807d14a908be2af8f408123024403e816d150902d605a81390266364210dc1dd11de2552104cca9199a04bc64e41778a1605da048c16d012105de40c84ae812305dc1a780230a7208240468537086e1b8c2888b8906a20e0c10d80bf018a024210dc537070643a45a280ef265a4f1432b865d03f61b4414f856f0c4e086a104c6e3041105de03e816d045e14e40bb8022845f05b4234822f000a3bc401181a709a60db489990b50d7220e431d837b04f64fec0b0830505e1134e28a808d156511a60b68b00874f090c85843a5a3f200b41d2880482ef0d4c0bb42438c9a10dc1de855b05aa0f1c22a40ff867a097ca03407d80fa03fc52141778d661fb4a09873881ff090c03e817701fe21ca0bbc07d14fa120c53b8177051b3bd4011417786c629ec4fc82692572249448d83a7045e0a34530407d80fa05dc01187610727120c550417784c601f41af8177154a246c2fb847924da2a420bbc07d070a18e423487af0f4a1ea47798a0309a62a94548851502ee11fc4418aa7151600ac371854c80fb01f4121c0231712090a196c7351d4105de1c9817680fb0cb4131835f045e14e403e851b0af6145419f8c268af72d8407f83b589062d6a1a7d25f00450cb60118539045e01f4131808d0462145419f9281074e1ea42729149063b3bcc31f4231834e2b5a117c017063a2e2400b843707fe23540168d5e82ef0d7c0bb4209a3f2008a0bbc32d04be1e9c3d48925123620dc3c4817682f703e41a741778af60cfc28e870521e6190c320868f0d4e205440b873d101205ec0bc8177076a264412f80d1041108b60a4810d045a0564118822f0f31117636586c508730b5421c429984e60d043d4845d0f2a0a6222ec6dd0f4e1ea43cf8ef30d31116621b84591fda3d4a21cc45d08b20f1c21c414b82961ea2342c6591ed5197e19291088cb31004206840f19a5188e02683cc8ba301cc09245a79ffa0782106c5a71685006e5a9801b1b1604d464b40958302083404a419d833a156c7b0451386de3bb441b91dd24fa02c4083918d0e0e144a2d3c4e9162d165e3c88ffe8877189c37086590cbe10ec2ea818309161c3437e9201095d13fe3d384ff1ead144e1bc85d085db0d648aa82ec89930cc413f84c889ab079c96390d0876f41ac4c0435d90a211c2164c4f326690ace1ab8629120d08ee0f883790b4d089e37182150d9a21a20f6c35506c906f634e8645080d06ce16b82b9028b44c401440238186008c01c84790a721c9c3d940398566008e01c80c308f2089c011848301fe2cea011c479004614e400b807d076e2b0428a88830fde1d445e68ae481231bec04881fa807308ec00b810909ce008c06184790a7200e40de93370f6500e608486e305921c843e78127028a45446f884f7094a12841f58bd51b2237a415380390766371c3dd8749036641546f241b3a2a20a9c2c78359222e07f43c981b321f217b40f68632847711e41db80170212008c30c8ae51522139c28d8ac106760d74289823a876f05b4113c0170212008c23c84e713a22b0428991f0837f188c8d687e2837b11e401180170c3206f45488ae5110227420decabd13962a3456f810d0a3e0cec2fd418f8b06063a0a2c111021e26a2011c1bd011a008c1db8596804706fc0de80c308f2005c29c802b15ca008c0a287ef0ea2486c113402395ca135457284e70a36008c59e8a911446224c180859d84d224aa26ac4e70a36089c3d787a511262cf2113cb3d250229820dfc16d037b389c0de861f08f227440df8479018621ac0a287e51dda48641b591b501621f9c77986e3044d05160a28882837f06f40df80c2837b06f471343b79802030a0dec1bd0567004c06141bd818611e400b81bd09aa00141db801708f2030c0de800509aa220c3f28eed09060aca26ac0050a26220c3f38ef30fca3bb437189d1104e46d40588226897f0c1c26a4227967a2ce45308785044e288a0dec479002e0da459681bd076f14547d88ae711022a4a0dec8830fca3bb40de4369a0e2030a159c9cf196a2b8a0decae5196a27420d3c4e70a3a0da435f84bf09f63dea061c0c30b2d051628a890e818711e459f81a70b3a05b423c80170186042427381450daa06f4159928b26c209e45608a2302221afc1348dd885672a444628ac0837b13ec27c8aab107230ba0a2c1a70b3a11e400b80c3021213e4159836306f6023427386e11522210c180833b0f4e1eac63d88370ebe18ec38186b908fe14d419a8145160e2f5404c83b70bc609ac24b843d030606f492e43b7866a288c30690c90bee0edc44f8df5019229822cec1a7002e11e4084859d15ca1a1430f936110491a164e8888115211676a06859d0d0a266c46289a88d0b4e94560459d8e56275a25fd10f022212fa0d3c59d018711e459f80c308f2228434281a709ce2f2c35f861f15811a164508479002e2cb444187ef0ea2210c54842b388f22272061c479167e1db423c801706c614741c285390e6a2cb4273883511062f2c85a87e70fde1ae435f863b1de61d444e88b3d1582210c19f8f5b12ca0dec548823b0d4217dc1a8827b05f21a1406182b28edb1db4450c479002e042441a89d1113b05b457241a7802e069a44bc111021e269a448c1b9111d07b68a8860f03da4622011c37b06aa07c401148838a36) (ReplayFast.packedGroup 6 0x139c413810f09f6145425e8317147910be0098545104d0c5e13081e90a990b8614680f68137008c04d80f7890603dc4f342d1802627b207bc09501ee21ca14bc01314f903de01180f7094e03dc01186e1030f10dc22240f781ee4e840c3851516b6008c273845b01ee4e949d0818709f6222423f87670e9a1da43c780b906d6147c51c810f04c207a42a684bc830f03dc9d080231d1a0e946ff40f791121d943c480230026120c551847f1642226c9328d0f147603dc2fb80990682460a009c01305c201f48a780228073145428d833b00460c0427388830d2a02b42f487e701e60c5c3ca8ef3052e1bc40c393f48027004c011871b05c1004e00b82e100720d0c28a80130056220c3f38ef30de217dc011843705a2115201cc42f13d6008c2418b5b0dc611fc5918437007110be0098aff067614e428f88810fba2d2c42b8ad685c3004c7134039877e0d1c49e4027869242643318027061a0d92009c483002641c404a8aa080270b84009914f00710b8600992870906004c83882e1000a279c28f909911c21ae43518ad485c300e40099071085e220c23f8515163e343c33182e1015209c2217d07113ce146c1a580130fca10bc77684be8027004c0b68468894f0e940024469a0e21b8c23484830a2a00e453b89e71d1a47e46ff4469a0e20ed2222cd5f021110be3f28eed24c62b5220bc4e710c90fce32a931c875b0194092434f869e2c021cec30106be17a21a7c4b310710c361f9830c831f14d40c743478a6a1bb2189c37b08890a961528a4081230a24048429b8912152a132c4f105350536132814c861b0cc42b3418f90fe18b201bc037031d0c261848d23040a3462184ce2d173a39aa181c9ed105a276a165c483137109ee31d8844848b14d421b83bd04860c4c235423995de1e1457542318ae217d2109c48d05c1070e1308714832f15b4203825882ef19549db4105892a480207ec8290b7e4ed2050c06b211d025604a8022813714e437940958596025427383aa812b026c28a82890122025428f853b0fce3bcc050827b06061c3c91486a1020e1bbc18690948143026c28a80950a3e14ec3f38ef30fca3bb411c82890122028429c928b02060e940848127184246d495a830d01620e8c37886ef0bee1a840bb929709ee12b4258848b078e0fec0e140959712026c11c828901220dcc1a380a101fa09ec1818cb12516040c38780a321b2495435086ad2452025431581d7020a433c2fb819681fb08e4144809106e6028407e8c0913d903f605086ff0c720e944ed409b847245bc04d84e7069e129c084409b84720c2404d83030512024413d8b8906e64a2c38780a3073a48a435686b9020e18ac07e81090162084c27d8f8281370a2404880a10a7208c4392824509861414084812709ce043c6f884f70776026c0818d6c846345bc11883aa869f13ac5914309847245bc05089ea8597028471342a19dde21f211cc239004509fe24682ca847314e40508175051202441a7853901420a24048817506e60d1c0fb839b04721cc494580a3171214cc3318473091a23e40144239a516028c5c4810324e61acc313880d135a185422984b10ee209fc26484f7056a242a0e1d11104ae070c2b8420987f23ae20cbc5150e963eaa0bfcbc3032d02d605a820882cb1ad4150857281fb1c4c1a880fd04a6096432483d10d6a15a204dc23905aa177404d40a18142008a07ec33125aa15c2050c0a105124c4404840a18512024406480230512024490180fd0512024426984b31a3a028429c816502062e24144817f09ee00b445186b50a3105fe1f583bb02fe11cc430863482ff22ac0bf8c44856b176c2f0818081fb008c14480910a7203f48a7873881fb0a24048920302c203f20fbc6e30dc21cc207ec2890122480c184828901220d1c26984b306fe14e40fb83ad229e4b541bf87310daa1b843598337056a3f5407e91f70ae204a420b81b90b1a4afa0fbc309068e09ec89781b5194a095c0fb8dc30f89105e0dc85db03c50eb6198869087570e94084434f868e1cea178c1f71e310a7e61a8ca68123134c04882a500fa0a7a170c6e30a6611ca14fc02309ce0d1c2598539069e0dac087882709f63e0435c829f06e209ec181842f24aa44fc35986ad0af2105c398925f05c10a7e273834f06d6043c41384fb1f021ae428a8023096614e409382f122de0a7c118c23116c10a7e1a383770e4a37c41d6871709ee192c28392971f260b5487c829e85e3209c28a8023096614e495a82f107690d3e011925f0c7e008c1a784b305c311a4181827b068e4a2c081870f0146436400382e1204243e40fd855d21060eac0e586868c7f0d3c8388638869f18fc1a785390c3e1cc420b463f869e18e64d881a713d90bc694583a302064a2c3f692730d660e6c30a84530ad212c427b894505e10d3e31c834f0a2a220c3f38ef313ce1e144c64639a79e27aa2bdc65108dd1536865823c8a134b8c65a442f81e60dac28d84b3104e043c27d879d1f020be435c8d3b085e3db2269c0170211129e08192de88d30d1c2344017874a005a1b4c0991a1d0c768b78368854b290c03e8091004621cc8b78999068e29ec28a82a513f21b0c312928927ca20d453e42a5a2de29ec28a8345063a293413d8303094e20ac15244a786e222cc253431d8a2a251c8f8876509ca0c7428444698612))))) (q (q (q (ReplayFast.packedGroup 6 0x14d60098f2e8a67004c4fa451f8026265a28ec01312ad146e0098b548a33004c59944ed802613b228ac0131495141e0098a7e8a0b004c55f44fd80262ad227dc013155913ae0098ace89cf004c56844d380262b4a264c013144d130e00989c48983004c4e644bf8026267a25ec013136d129e00989e08933004c57b448580262b82241c01315b511fe0098af488fb004c500447980262a3a23ac013150511ce0098a9c88d3004c54f44558026282221cc013131510be0098a20882f004c50743e3802628c21eac01314650ef60098a5e876b004c5a743ab8026278a1d4c01315f10e760098b368727004c5ac438980262d5a18ec01314e90c5e0098a368607004c58d42d180262c5a105c0131511057e17f810d06c2098c05c820a824b14940af407d80fa4f6404d835505a101f634e808b06aa01f49fe837906aa07c42fc86450d3a022c9ec81b5057a0c0c18b8733063a15f403581250502119c2b68337120e16446298c4518060fb4865431d836a0de44368317060600149ec863b063a05bc1c4839306760c04440845713aa11ec4f443938d3a02c41c98b0315fa26fc57493970ec646d21c9d3e313750e265428aa706c64f8c4d089a50fee266a18ec0130fa10c5e43b84e086071a74063892e85c321dc39942d183e2505c78a42cb8d924d0214ec3fb0ae2096214cc58721890a5e37286e703010a4e03483e88523248c10182051a250a363b98f5e84e31184260414382861aac57d40a9802628645448b1901522ad211cc6850cb210442028eaa844332ec06d8d1e843f03546b441d58026494a0e9d1d904b5070606b80df1919069e1aa83d50b96087a0cbc01314e102560098094831f004c2c441698caa23e2054c2690151050e13782691471030e294851081530d0c1c48bcf09fa0a6204acbf10061000e00980028123004c0b440238a4622ea00bc6bf1361004e00980c3002e008c98880a88047008c04a89a3002e004c06180a90122050c0548023012a14e40ba831d1549050e28a81d28153008c04a83928123008c04a8013154d00e621b90648047005c00980c301224c4400980c3074a008c18081090a36139c01c83630bd20ed400980c3002e1b5c048c8d1004500e6273851b00460c04009809109062d7c01c88930b3a28ea048c0a90122004c24189e88153235c011c0170026030c0d381c10046065c0a180a9118a05b44d84023802e069c00980c30046063a0cbc1970286145400b81a70026030c0e9c8350381065e00b81a70026030c01181d30152069c18e8143021223140cb818f8152005c0d380130186025432a843702da0a741a58373060e06d48c688f904aa030419882b9245205542ac82710ea6063c8f541d38152069c00980c30286088418e8017118a45d456b41c18212008e32a8022834f050c00980c3090607040d38ad48383005c054816d0906050c8ba89e6832f05b44d940a98152005c00981c1018502a60cb86e90026030c05484e7094d02a600981970dd20d0c0a185150a3a030c00b853b05221f9c2fb8ef303aa02a41d281d28153050c28e8197002e004c0618343052217dc28a853b0fca1f344628835059610dc932802d019214d49018d1d08e60ef40838485097a0f3c23a856d078e4c5405486db155211f455741d586aa07c493741d3847228320e0d3111c4d069e0d383aa832f2bfc00980c3002e1b5c713414383a607540cb81430c0e004c42e80c282870d0c28a88830fca1f9c41b8ef30dde1bc42fb828d0382220c3f4875f09ce004c061814323e201fc9328aba851b220c3f28eed002e004c0b689ed10ce46d20a1c4e7021e050c20b41d583a6004c06181d50686145400980c311061f9c77986f10bee120c932847f1641050e149814283ab0e9430341d383a60754009831d16c1088642e810883ab004c0e980c3160614e43ed41d38026120c5ae41c1802612cc0b68302832f004c580418f860e06d40ed81dd084e238a0b5c37906aa07c42fc8695015a087c2c9800700961de40cb40f7860e4ba204dc355107e01f632a81f106f217e479081c10b8e0ff411040238a5a442c063828c802f005c01185350026030c12183bd05a1005e00980c3086e11e40c780230a6a03dc03e853902da005c01588c509ce026c39b829702d6307473688590932125c7308da31cfa160414982950f6a396c70b87b1038e07540e98e3d1ce6437c6614297804605b400b802b01ee01f419a8a450072293a0c7c0f70026120c53c40f7804605b401185350026030c1de80f704860b4207bc0230026030c07b83a50056063c24188830a2a2d6a07bc0130186008c29a80f706da147403e87e50fde20dc3a88705108618ec1de829705a33d0c858824505aa0f6c016834701520f247a942459ac649941e48244852f0ea457d428da16210dc46f925107c614441d1848f08710916016834681ef008c0b6802300fa03dc374801301860e94002851b09ce0e7458040f7851a004c061802301ee11fc59383bb048a358a146c0130136120c5af40f78026030c3b080228137008c048c013031e030a011c02307560b4407b809b052e0244146802309ce26344d18341052217dc932847f138d0b4607b809b0046389c8b789ea852f0b4404dc09b05c2134c14b88350a2a29ea170c4d305c2026c444842f274a11fc3b3874d0ed21e3c05c836b0a3e) (ReplayFast.packedGroup 6 0x7c35c811d02e60c2c3498630823b130c18184fd0a4a44dc7c740c985b60694083816d02de000c06440fd80a617142e180fc81eb048c07784d90a4e0b4205dc05305b602ec0e680f4817714bc038935d017603bc09140f580a6073c98481cf00a6059407a812902c20a242a6909909ae0714124811c838b0e0412c87091129059610484d7213104a607a82db00e2014c80681230dc60e0400f852f0596071c318835102c903d602980f50a5e0b6c1bb929d0dc60e6c1cb91710e2e09243a740f585b60c2a064c4fd0906216c105405385b609d40e38f3300a6426480989fb213201c416d8f65024e1ac41cd90511469014e13a80c90a520b6c79981c70b8a01c402986e10a860e6c0948127061607141a981651f79014e13a8ff3019224c413a80c9039a073c7f9843300a60b6c79981cf219a433c394859105b63ccc0938d5526224dfc8e680f4819309d40e682db1e660a741da812701924c449bf8279056d0a7613a82db1e660a74333839b0e710a760e790cd006109d60e781cd086209d416d82d102de049a13ac1cf039a082207ac37f0e260a72072c10b04ea03d424380e4854b0e6c72841658d5a05920fcc52512c5025628d81f9012a0a92154cd6902c2373a152c47f0ae205d41da933708d902561a6851b03f202541da82a508d207540018479265211f413484bd05520ea223ec439004a132223cc47504d211f2152c17508f24dfc00182a488f34dfc144830b111615cc012802b01221b546bb8f071bc60444275446d89d6009401580910f450d3628d81f902ea0ed499b802501ae0d32234c4fb04d211521a6c003012215cc36a830b1cb1083e04f816d098107e62df8095876a11b47b3851b281a11a404a916f069a4eb48b386f90bee186c0fc85050a2a141c22a823f03d2098404f8341041d07e623985251f1e1d9c3cd8765021a0dbc37f827305fa4ab40fc4469a81a4eb417691510c1e0dcc8b7834d0baa193c38981b90bb209542f981de812b41c42698003012a11a2236c15702ea0ed4395851a83cf0d9c0a4879f03ce19e2231c39b0061091e198824687bf0c1c91441458102020c15c857d028908262ee82090bf2336a1ebcb5d223a2b521e5c55711310f168728e0c87432d7491589e6868b0d0c37885170a310c9673786691ce10c4e1a1834514050a461488ff0855f10e498b8316818710dc06142a9918a0094015428f8b6e462a026c04d0a0508a62d590ac809b21e40268ef6823b153c012811d112907d61ef8cd907da338a0b1c1df03ca0b74906415b8bb2131a08fcdf1110e36d208ec5412671045e17f83010a0d02a61aa85548067052c23c4025806608a418a843f004a02a408b8101078a464c236846e822f045c019881f0156060c0b68531059622442a541178066207c5ea8229087e0e841ac86e10156000c08e811702c6202c7f18f9c823b00cc40f80a9004a0e8418a84890a62138c7f5846e815305b4001803307420c2c114843f062a02ac24485730a6203140b082b9055220142718bd5103e128483e81830b6a0abc1684025806608a421f831507420d6437080ab074a000c298803123122fc42ea86a90d5e19342b180c5019200940b382b9066e2f543c98fe2806712240b6800302b6189c21f80a907ca118422f82b91c3600cc48a830b21521cd405a8323051d02a60b68489031e056c313843f0a1e02ac00185310066138c0548735023a386c36386cf018a118c0c082b9255e0c4c1e58f30823b1cd42b9830b1d220b4403f83f707da333474c884f1d1102a624480330a62138c901816d031e056c313843f01560e942b9800308fe07d4328867321d214e406282b901520ffc8b5832502aa1b647f240a985ae0f2c45e86a1015211dc28c403382da12240ad8627087e02ac001811f023a0c2c15c83d70c5a0e0c2b78673099a00cc478462d8ae61cd40b08d7901aa0344666907d1a51189e298875682b714c41ec8805103a056a152c2a504c611d21c9c6df0dba0e4a12dc21b1ca5052e1af81e90296096a30ac30516c9181e1b09035243117e62ee83f719c91776104840d07ea3372104c411081e082225cc4b91d1d0c462ee8403062117d627a8f5e8bd3165437e45dd8bba10141f68cdc8bbb334c1fc8ea48b8f0d8c90b422d845a0bea264c47d062e13244628454869f20e41a78af0824b13cc09244ff8a4a0dbc965815c85f7043448b84ff05f516fe0b684a68b3b0a5c288459786d602e42cb859a8b1336e46f9812f1d310a7e2c4829f027e04f464a45899946378409d8d8c87bf0fe42028ea8859f043c08889ae85630ccc00382b0812b02540ccc5250711025617e810d1f1e1a8c3b386b90ebe02549ba80910912211c16840958d460244139810d06ce0bf47c787670f360b3c0d287650696066401880951e5a1be430d81f986ce0524139838907aa1aa436f834107be1d0c0cb81e706e607e20ccc4e504e604341b382fd1f1e1d9c3cd82cf034a1b841ca839b0e5616740cc80f30b120bb40ee81db109e08922cec07903b60bb42c4c389076a4dbc2c0d3a1032d0f8e133826107c515ce23f83010ae3000c23945698b1616443464567870623da2aec6750cde19dc76a420d864a4eca009c01304191536009884a8a97004c5e8454580264532190c013064100c600980308633004c18c453b80264f8229cc0132565)) (q (ReplayFast.packedGroup 6 0x38342d181dd01060aac16287ff1e563714688808b00520d1c6e28d111162000402f806103523e7c6e08dfb1c1e110c076901506aa0864173833702ce049a162c2c1251e3832155c5a30aee1efc3e18f2b10060ddc23d8366845313c40ee405583ba108c65580551c0a04e41d8405583ba108c65584151c120b0470684a309423654709812d0aea370465580551c1a077c06a8ec705b6353c68a8e1083bb0b0470681dd053232aa0eec1dd1c0a0b0470688b106220b547038e090942010c0e690c700d2384c6fd8e150d1e08a41f480890aa6119442c83cc84530b0470685a50966132c6e08151059a1fca0eec2c11c1a0be418882d51c0e382425090c71c26385434781dd0b423fcc2e28ee1096608a46e08591058a383c36086710fc20aaa160c2c11c120b2c655842705c60a74703804309de42f404442e3859632ac21382c11c120b8c14e8e0685c70b2c655842709ee22c442742cb9c2e15041608e0905de176c16584211c0e00bc02a83b501aa11ec6a782e3068e1efc795835285c7385c45885ad0b5216c470a8e111bf61c241288d150e72199417185f102390b2e1608e090bc60bba160d00f1b82106c1d98e7711621bdc458806908360b2c70890c71c2a403c6e08d4f03b207446fd825705820bcc84643b399560c940968e070763128c6ca43a98e8e0ea474584bb1d250ea625b84b887432cfc5b0860b147d0e663d3915e872f42841a341af845606bc3c183878f860d1a1bfc58b1c5506162dd818484030c24168820086ef0fac2e7436787d60ec21a9c3eb07650d361f584ec868f0fac1e9433d87d63ea2064c40901910cb623b80c8865312040644325880a0322188c40301910c0e20780c885f713a406442ef87f2032216ac3f701910b461fa80c885630fc406442ad87de032214ec3ed01910a6620880c8851b1034064422d845a0a72130ce31078908d6130859684530a5c156405980b208a20d8c67b0531059619482b082bf162c311411392aa077a03fc4010191002657d807f16b6044c19f86dd05fe2f343ee8c2b0f4e1ea427c8b470f2e3bcc9ab86a100122a840b2845125d629da004c0090769044e57d807f16b60cfc0d8407f82ae01fc0898b5d26c61dac42083a1101a4472089c07f046a0ed203fcafb15420cec0af807f16ba27ec53b880105f501fe550836715f64d8c77687a713be0bfc0898b47076a149c19d815f02860d5c03f854282bf0ed438f81b080ff0bfc1da810d09ca150427980c900fe13fc5ae817102be29da0d8c1b116b901ae0359184851307c41a48373066d09d603f80c8838315740e08324843f09d414441c18cd619c473a40758382087c65d404f800e0a3420a81c70b321714156807503960bbc02782d505a207040a7881285ab013c1778099000e0a3420a81c70b321714156830305aa32ea181c0df1c9e04d46e7404f85de001c14684150b321714156804f02fe04f409f814f0585013e02782ef800e0a3420a81c70b32171415682b71db20a7a110c2ef04410a7e409829f05df037c961429f81be0a7c09e92f0853f037463c427584ea0a7a027c075009e022c0148007051a10540e385990b8a0ab40a7827505de0a7a16ac007009e071c2cc85c5055a01d40e08c7d01160b5401442ef81de3a6a16ac48d1d350b460b08fe7261220ba165c5b704e20fa20fcc1f91e123412161cc9701ae3222151c061237d07d62a0918922a215fc29e86e1092e13d425086a90bd6032417785b70b6611bc0ad863305ae42f40fa429d9d2e19bc7284289853e23640988135193108e611c8433019108b633b822c84f312344b8904284eb04bc09b81331935096638580c8816b049c05a42499c56233c2f2422d8cd63952102d06d0bd20f32101c61d05aa0a5c35e4201974e080468b82031a61080610082051c49082e27582fd08e50826048832c83f303540688c7c838b10c410480c8806f1a3c01b41ab885a0c4406441158c421ba433380950356046c08a83a3217d06ae3748667012a0dec854887f0dc20d1a0c3c35126b6069a0b2c27306c20c0419d822c82530ae43a2411d872a0e6419b40fd86c6217c3d3883706020e142928881245617ec08386b9004200aa064c2d101fa047458e8129164a059456e82d101921f4c77a87a70ef6287208ec2d10a5204a4592816515ba00b408e89c701921f4c3d382a30bde28720b2c17305a104a608e8129138e0b440b980c915b904a6168817315ba10dc16889c70a561b8c1518a1d0ef61e9c7768cb5088904760b782d081fb05bc4e340f58586393472583ed156d032607a80c9160d03d658380f508f62c7207ac2d101ea0e1c59240f5960e0b4429280f51646449450e833d0ef622ec3d3851314b503d695c884d143a4f8c52d40c985a22adc0648a5b01ea09bc1348b1d143a253c8928b25120a2c8a07ac2d106c207e4592894f0f422c743fb8b2281932adc1318806817732d40c34053839a014c0e7930905b601c40e68053039e02ec104823909a20324012900d1e8a03d401c90ee81eb06ac62a840f16f103260e681cf0176082402984d104720b6c038816f201a3d14064802d0185032694883cc81770b440b782db00a601c407e80bb05a2134426b8f45019202ac8ac8ef7095616540c040c986160e6c44a40bb85b601c407e81c70176014c0d2810705f20324806812301ea) (q (ReplayFast.packedGroup 6 0x58a0d7c72d0e5605b40d781ff076a000c39084a7017205b4133839b031235a20d7c72d0b7e06bc31487210e5a09140b680030e560ed40c4826303f202e411e4263873635a211ec7210e5a1b8411e41f98e5a1cac1da81af0c524e840fc42458e5a1cac1da826703f108f618e883f1fba0a245d281e9050a15b20fcc72d0696065c1b9883f1fba2e940f8856d279a07a632281b7005106be396872b076a06bc0eac26d07a906be396800305da17dc39583b50e4205b40008189035e0e6c8b1829506ce02ca0d7c72d0ae106261058389094e45d42c041638e5a16fc39687210e5605761da810907124e949d084eb22ea065a0a9c7290a85027e64f91dc811b027c04641458612062c51140cf86060b4403f8cce80830cf478f403f86c20a840ae403b9d2200ec671813f02723b0c6d984a305c500ee748803f1b6604bc6f680651f4641f402080431a6638a4754858520aa1ddc7ae8447007500fe01f90bd1b02053c69980cf1ccd046e009810f194d045628f800b0a2903fe74c8e8905623a42045cbd50ff218641858e4d011638da072c7091fb22042030c061072d031654387fb0922123c077840711ce15e45ea8732813f01fc1468e5e811b39741888e68806713cc842400b82da002c0da888f01c9002e07285730066002c874856705be0cd4328811b011a14dc371837b0af61e04238909306fe10fc59a814502a607e2019c00b01ca4cdc0cb80330932027c242916d035d027e072800b0ace031410983a308b900ce00580e5011a00cc2fb809f03fa03fc08a403381ca15cc0cb80b10066027e19a83d48067098c333808d001622140e9863b0132027c7ca928d08ba00cc29a4115818a02fc15c8155064e002c2b386c50ca249840ad868681ff15cc0ea838f0f5a1d5405885670ca20264070807904ea178c34382a702c5039600583b5031e1c6c23d8518801705b400540b39a3e053c6cc407b84ce065a005c38908fe000c239833b0a3a15cc15e8387032e098c012833500560f54290800b0a3631ec0a592b90c7617dc28c824527f5002e0f4836304c6277c3d4802b01ca14843d687550f121e9c3c6833b0ae6152c08a8519013e074c07f86090bfa062463d85c70c861aec3dc87df0efa01ec059800a80f708f4070807b20f50e1e968854a81c741f4071437f83f64a548704377867a38aa1b3c0d11ad102de9098220801702dc00541af866a105a045c08b0b6201840d780ca865b0ca41964207840e288a1a9c32322250d362ac8fa2807700ec1dc4347898a418a19ec5e10bbe0cf41a3832d865a2ce21a3c5870b16358a1a0c07f064a33dc2a08ce6867b1784194406d80da076a18cc319064a0c446654319998a0a6474242fd999a0c9474442ab8c320c2c15542f199ce0bbc75d42eb996a0cfc776839885c70b8c14e82ef19b10b8e67183251d510b6e19283031d590b2e69a84491d990b164298ce68557049c6f24261a2a20aac0ba81ff832e09848a881ff094e1c84160d175071107fe8a88721076a000c176839b08e6129c0a4831907aa09b41a080010416301c72982910c0607fc0a78d9905161d0c41d87652432042416083a507390b06334916485571cac0ba426182ea065c30683590cb61b841b982890d2e241c2b69231030108a601284a68433159484d930c841b13d41dd8711085208e40348083074600a47c9809305e1045e08b84fb05fa11d2077c0ef278107760a7821e8353114c0d441cd98fe0a3464041a98d0208e209ac2d119c103ae075828d05a235fa075cd7d05aa360a02aca13224a2bea029c03d00820832022c3b507c609b4299403585f60422017d22506fe4212000c02f195600d46e08001026a382a01ac02f1956000470580db01aa34446a7804502763652017c1dd006a106470484251c1a168c017800101d6382a01ace07005e07740008e0b006a34440298e0900aa03ae07587c10fb20d32075c02f067a077202ac00103ba381c01a8d1100a610a470485b103a237ea029c1dd00a60f64044405383ba107c70682290002434c70540359c0e00bc0ee80011c1600d4223834d0fae0d4a017c055000200bc70280eb1b82014c6fd84b3011209840d48e090b56086202ac0eb1b8207740178e050966022420c8e0900aa419a0d4c4b30112077470381cd1a220984704841f08ce06a47064261805e38140ee8001079e250a0e6c0eb1b8200bc70284b30112000470580451b2a076480f8e0c81d707740008e0b096e382420f8e0d0832381c2bb802f1c0a07346fd85a509660224233826106ee1ff43d88111201100be259808900c607740008e0b116200bc704841f0832119c7068e071c22098409e859f10423654688803f011600a40758e9a805f07740008e0b096a12dc70a8dc105560bac0178dfb0f0601842d883868557000470584b71b8212cc833808880ab000470584b5096e015470a41dd8002382c0ee82d11c110a8e2d882a283bb000470588b100fe0a3470391fb1c1906a61308820805f0af4175802e80bf47f45da405585be3702017d0471bf5000602a8e0703ba0004704841d195600bc1608e0d0aee06a402f87fe8453167c10cc4671c2106a60d480011c120b0470680551c0e15dc0ee846721ca38442cf8376835307740008e09083a32ac06a8d4e80bf3cac8ef400180aa381c16083cf035608a404480630582) (ReplayFast.packedGroup 6 0x4240888115008a00c40ba814d00161a5422a4045803e04240888115020e012c0018019008e05d41af83b515961e9c3c6883704de005400f81090016011487480b10d2a2f5422a809903a619a47ff403180620eaa025c51908f60ed2023c1170602002c25f4015803205d400a802721d203ec08083fe808b002c0ab83b509a64e149018114802b007c0058011168a005408380030032045c079814f061601140368140808b000c00c800b022e0ed43af87ab159611fa01cc019031d00c600584e6803300642df401f803e08a2013c0310e720174398401f82ae05d400cc01900620e6c1da8003000e01740b681f70e62009c10584eb021a0114023801f07aa09b465d8f4f01de4f0401c8792803f007c0f64047804e000c10584eb021a0114001820b00ba00c4398839b0cc6012c02380dd1a15011e1a5816d0142011a025c0310736001c1a5816d19763d3c03280479e8a0552022c03107360ed40cb826701723d3c7a68d68804f006402e80310e6214bc1da800706961b340138197008a092c194404586d602e41da826700621cc410a863b0d9a07dc1cd810702b21da43aa878f01c213547ff847b01320b9c02285930149011622c842e804f017416c8030803f02ac003834b02da229c0cf80c70536038c6514019876a000c02e816d000a043c00c8127003e05741058f4f04ce009c0cb401f824e001408783b50006082c0ea8f4e8033011c018839b00ba05b40258019003e03dc1ef917d048e0a0c7ef85e6803f0af4002810f076a00c402281970b3602e43b483290f1e007c1798dc900c2375c11a8709055d018631e866b00c2375473b8dd0803f06940e882410cd6375200cc04b008e0174002810f00620e6c1da801b0032065c1a5816d04ce02e46a38063221a4ee40d381d703923754179866b23c6375a00cc01f003206ca025c04702da15640328085075a0a04018839b072a0ed4001805d069607dc398811d009601c40da8cb10576435c15a821b038101c601881f7003e0e541da80451e0e065c09581fb017235c42f686691add012e0b6804722a6017400283b5000e0d2c00d819704ce4ac4038404780ba00141da8003000e01e4023820b0036012c783819704ce02e4645404b821e0ed403d8ca0808f01e402e80310736000c003804b008e082a025c005021e01146508f07191602e40cb4047869606d402581e303b645cc023815480f30174002810f00620e6c001800702da328c093855900f206d400d917e80f30ed403d8cba80e302e464f859a803705ac03e400782e6001c02e800502da006c08784a6803705b400380cd013a006c0b98079060e000c0438eb51fde01c40254087813a05cc00183070036001c03c816d029e02cc03a8139010d02ce2ac8f071fca06d421b875303b5027606f816d02e6001c00181270642082c7a7401b82e6001c001827502da006c1838321024e027423180790bc6077c06f839b01b61a341538d08813b001c0b68307024e05cc19081cf013a037c1cd80d50d1634546a3409d82e6118a00dc1730006001c13a807900ba05b400d817d0bc6078c05980d30272082c03e809d01823c1c04340d383ca01d4110890b043a433c7f340b380f204cc1908075044201f40dd8fe6803701e400d8133025a088404c80df0165006e003816d0036049c066c0df013a04e47a7401b80ba001c03c801b0272027406080870d2a01f478340c181f6053c84482b6813b037c6c580db029e342200dc17300ba0ed4003807900ea0884056807d032e3c1c1338dce800f001c2788274800f05cc0018275013a030403c816d060e001c066801b009606d4411404b83b6078c025917280370c1c03c801b02420a7c7f38fe5036a4cf2066c0c1013a09d40b9800300ba09940b683710696053c2448805150e4e6417286cf0b260a5c19b400789c2033400391f8819b0c1c41981db067a16e414b91f8818302740b98275000601740b680c1003650242488286818309d40b688751009006e03c80df0035027603c82b702fe053c09d808781aa037c69f406d80f2033406980d880bb01740b9834b0dd24d3c018866701290176370816d0e5a06bc02e822b06e6098437a806d0c520a240f880c70182021c2e582850e0215b40dc8254810f05b4094406d8e5a1cac1da80030e4205b40c481d50e5a000c1768001073605b402e822b04c21bd42fb81af0e560ed41a58e570b0601b403180e3010e38dc12d8425083e392c0d08e4c810f09440e8822c80db05b4396805d0456098437a839b1cae000c176800108e60a540438d9880bb06bc396872b076a000c390816d00ba1bd40ff809d05da129c9d08317073606241488fe700c601b204ec72d0e560ed40b6872108b611ec04e405d8696017437e409d89820e749d083bc80bb058c02e816d0e5a1c84001872b076a06241cd81af0696021c0aa8fe7054e01b2043c14f044101760b6872d0e42000c39583b5031206bc22d8961221a1b8403180cb1fce069c043809317aa075c0e48d5f088a03cc844807b073602cc1528e371b9e05e402e85a50a8a043c085907b09821df404e873e82c705b40d78961221a1cb439583b500061c8437080450736058c85e806301963f9c0498d0f1abe111484481891b9e347c087820f0871058e1cd816d035e4434396872b076a000c39081631fca06241104163874a)))) (q (q (ReplayFast.packedGroup 6 0x10dc2fa83188063000400d8019036a00441858619037206dc1aa81f102de0cac199825d00621de441f81e8806300041aa816f02aa172c14286d30042009a00fc08500160c6200dc001003206d41aa816f0dc60e041b292e104ba426418686630e323cdc2a0805c80330064008830b00b6007c00d81f103c601542f18061121a00c4170406180020064008830b003e078c02a85e3067a016c1aa816f029e3c5403580610a86149c093406b8022006c02d814f00320d543998efb06ca0864074862f07760c6a02ac01900220c2c00f81e30c32016c00d835503e201ac036858d04aa3bec340805480db33341818e9480d700040b7801900b6007c008830b043e076c34a8f5f121a163412b856b281101869cd880f027e491a02ec0011d362ed202dc001003e0064008835503e205bc30c830b00ba1a542a0805b0002150418584f30169017600084f500020064008830b0c32007c1aa81f1009601740569271005a14f4431844d05f901760f8805b812e0bf202ac14f1e29012e2a08000803f000400f84f50c8a007c00d801900220d540f890bd010a3e8c12b825300d2015434a804b061600042a0858905aa00ea02ac01b003200442518619061605a43308efb001603fa025c1d7036248fa00fc001003600640b78645003e012c9e0806501ce0994042404b803e19142448758803f07c4322801f002a0cbc025854904ad012e00085290c8a07c400a832f107e119c22f82790a21007e00c801103e200c4185801e80630e04997401f8002004400c816f0c32007a00dc001003605bc00c8355006207c43708011008a00e49e080ed066e0acc02d835303ae1834073831f00ca02140238107224a07f406283d90d723fac12b81c10116012c02a405ba782039c02280470dea207a025c26f15aa06fc5504047a10a0002022c4ef000100e60188001062a481a018c00100220c2c30c835502e244940b7802780561b5409380271bc6396444b826f059d009e093834f07ae47d41378dce8037000400c8011061621c400d81f503c5006e000801b00320044185861906aa05c40b7801f038a00943c585b50da61a4c7ec940900e900969038000803f00ac09386d50751006e000801900220c2c892801b20a6078a00dc01900220c2c523800100360064008830b06aa05c40b7801f0c8a20fc84283dd059200a409386d503ba3c5430b86f52235007e00084f50037000400c80110616186443891250036007c03b8318803f006c18586190b6e0c6200dc35505ae081200cc01b047606f200ad1e704a9004e0008541038900460b9800080170cf42f24007886e14b410140039fae00348824001802a00440038307002600640cb851b00220dc400090710016000c18983d503860e2200cc0150022001c00090710581005600a84a6800f005425384eb0002199c04a86e9002a00448388019000a14b400184730686082c003834b04e6007c08680270d721d740a0814701e613942448a87095612b40f9805b1ee5004e02e8010801700040089071004a002c25380250002004402e809b032e3bd405c80390ae2004c2f183891efa0dd431d882b0d0e17dc1a2851a802700040088025060e002c270809b1dea004c88690bd032a0f341c4802500160004008809b12c2443485e80450a5a00b40cb80b9000e0d247be91230c761ae4018848904e201ac801403192c200c411c829f0d0222b443d40458022001c084908909ee046a009c0390002009404d819701720e247be863b046611bc0228ff309ee004c6b24045804a002c921846f087e0f9449781288073000c239802500160004008805d0136065c29d830700723bd41c98389068602e40a48011004a001c1b88349047e027c891876501321ae477992ab223e0d1201cc01100ba146a018c14f11ce05fc161813d00e90096008800120e2000c00a8473004a129c00880010cce0254001801508e63bd427582730d7200640848343000e082c08680270eba05040a380f309ca0b5c24484ad09562a1c89a4027821a1b740088af3032e0dcc0f3402589d6007e25381990d450066001820b002212cc190812701221b54424401582da00460ba85730002199c00580950dd2000c18580250412004400984f704ea33245d7921320fe010c258822f1eb2159a008c0010ae6199c00580950dd2000c1858025041200542b3866700160254374883d25423fe400881ed004d004641e81610022178c1c1853726ba00640d181e10ca215ec23891f7218e3cfa00cc5e3111a085c9c04015800215cc333800b012a1ba4001830b004a082487480bf0002000c005830b0ae6199c04a86e9004a08242b380010bc615cc333800b012a1ba4001830b004a082400c801506aa22340aa8501054e4e0200ac0030002199c00580950dd200949508ff90f7a0c2c2b982090a6e009c00a801e804f002c95087bd0cce02543749277262218da00fc5e30a6e4d74328846b0a163cfc25784230b4d00660a780b70571005623085ae800300647b3801908fe00640c780010ae200c4005802706b20ed41378015003e042427587a30d724a3423d843b0a3100c600c8174800300640ba800b0006006400a83b5008e2b2c2b8804b006200e4185853906761ea4137869505da0004013819726ba36646038c05055238dc14582368063012c2b880030032011c1da8015003e) (ReplayFast.packedGroup 6 0x171a08ac44b13a502a6054819c81db1c4c07640d580ea0e9a068c0d101aa0732085cecb05de33fa080c5a10b9a3ee40a840ff81fe0bbc14c8c4881ff2de416a8b7481fb10dc03a835d0169006e03490db0036022a075d07d1ea503a61888df281c7377c14e8ddc811b02346f64035809600d414e83111d89038602582e281b3038c06c82ef19e5036616a80e2806b3aa416a8eb2805f11241034027805e009c18182f0805f009c66f82d101c20bc2013c0d901d200d40758059086e358c07d80271abe214401740fb8192358a02cc0e900b203ae62f8c390b1619b202cc03500b20b6c0258eb680b301d401a80e900b2357c00185110606125476640599ebe00d4074846108be03ac7f9800306063b3425084a31c5e361476a8e451dae36dc02c80f38fe2449a075c461006a03a40228027220a012415b403581d233546778b7b0b1600d41e6800d00923f5c64184891d360344648403596f610dc06184951abe00d467340e9853203841468ce681c3012c67b4073879e2ec46d082d100e6367c88380c9892a030a039cd9b053a367202bc02100ae3b02020c041004201cc16a8ec080e7010416a805780963b2a020c0211d9e012c76e4021804200d4272807a80430084146830319e1008602b804105f601cc010810880830cf4272804100ae19b48fc8fd680af015c13a813480af1394020805720fa02140218f5280af139417d806500d2137c08440418082441c0ec807f01d5010613a8ceb008233ac03f8cd6808303248828f5f001a01247eb83030912162c3368caf190a357c22f804119f203840c68056819303a407982d119c204ec0648db102be3a9a079d10703b203ac1568e8f026e04f46f5924d1b6103ae7438137027a379c9268daa81d33b040748ceb220e0a7475740e985de3b02071cec50532338a057cb0110aa26ea055c48d20d1001e0038d62815300c4345409d8b66002a046c29d1bd101362b483cc8063013401880e906ee012c04680cf1df21a0400589030dea09da046c04d01d2161c3408031217218cc31783570492018c071404d8062012c01680eb009a1bd405480fb00d21f5401a83e921b608bc04e8f77217a023401e80dd01e502a602686f50b1e03ac02580af04723be483680ab015218da057c031009602ba07dc04d01d6012c016823920d6126c07bce9b056d027628891bd095610fc302404d81d6012c02685530b2208e4034809d07d103ce69583111a69014e8b486370bd6331a026c0eb009603dc034804d2232014a026c04d1fe5014e02580eb065a19f407b87d5009a012c034807100aa0fa417a828f00a63ddc254405380a641f4079405383de2944042907d00a6059c83f82c705ee2ddc18540f784723d7c0268ff303bd03ce2a883231e4103ae2db8681001503a602580db0faa004a073c04b01ce062c07b82cb01f60b5407940e781ce012c07480db008603ec06890bd01d503ee69782d51a6903a6073804b220e075c07440e78096033c7af80e681ef441c0258275058903ce2248eba81cf08041118a2280f701ec05740db81ce036a059d0bd016503c6023803106ee42c2067c0cf01e2334414e8cda81e30bbc1928ea281df398c7208e8b1c4636bc75e8ec120aa1fc40d640ed83020fec11840e984460512073c28d05a201fc752404180f6002c020819a81c31a04050404f83c6013c0f240db81b63a8c16a8eaa81b70a741888eb88003054c00040338066000206cc3410001017e02f800081a70834000402f805e0002066c0fd0001031e0fa8000809b013400040c59f820002061c0c3000103060928000816f17fc00040218042000205ac76f000102ce8088000814b24fc00040a1912a000204fc9310001027643c800081372eec00040959dee0002048d1b90001022e9128000810f4494000407b8a4e000203cc4f5000101de279800080eb14a400040718e520002036c723000101ae295800080c31c7c000405b82de000202ac72f000100e62a18000806314fc000402786063b3200dd0bd007a1adc7a94019800200641aa81f1036a006c4a7803127da1b9434d8337049e093401391f308dd009e0008019036e06d40b7801b004e00c44a793ed00723d1424781b90d2619145da8055034e013c43c4055800200640da801b0062253c9f681b90d263f6201cc35503e205542e58547279a135c127824d08dd00c60008027003600640db81b502de00c401c805503720d5415f405586aa05542e584910dca357c54381f2807300042938f45204500c600084ef004f000400d8019036a00441aa816f004e15440e581c70392186406940278002006400d802702de06d409381b700220d542e5803100720c2c0ee4039836a049c0dc81c9247e0ff42498285029e03c2018c03103720ff491f81cb120e0fec343403189260a1434f84a501e1009e000894f20b9007e1ec84288037000400c81b7036a1914008835503e205bc30c830b003600c400f850b0a1a0cdc126871d0922009a00fc00102de004400d8019036a06e40db8645003e1b5427780010032006c0da816f002219140db81b9003e4fb436a85270d2600e426d8fd9024500e6000801b003206d436a85270022135c2a180390e65007e000830b0c3201540938527008a136400f804f0d6e414c0f2401f87b2007a02ac001004e149c26e84f3010a00b4005851103ca)) (q (ReplayFast.packedGroup 6 0x9fa006c0790e21002e02280248007097c0a5400180060004025800b010e010406383b704b1002e0008045007a012c13a805b001a002c1a68ce2801b000c000804500960034589800a801b00342af85530bb216f41f380a900a61a0a006c85108ce1a2a001c07500020114025824301fa1a2a000c00301aa01d400182750072000408482fb001a0f247f986b70142004c94590bf0c4a044a009c07504ea000408482fb0072000c00686b707920f1c016801100b641a422780ad014606a4055848b005217440378ca701da043c4c18cbc801b003421b8f530826004a006c0f101b5000e03a800102120bec01e803900da09d401880030a160034009802101b6039c33f81d703a207640a78ea309623874077402180ea00e4018805b052639dc03490cf0b7a019c042401380ea00f466d82390cfe0d72006c0750006000401c803102120bec0368275075e3d7c24e849b001a039c0aa86b700b20d5463f802f195900367af803d157201242a983cb001a42f414980891b5e015c01b8ebe801b32b464d8ce9006e0082001c075000200e4018810905f609d4009800d00ea00e4018810905f600b407386b71d36000c0688c8e802701d401c84ab0206053c0c5812d15210006016807b0912000411280cf029e03da000c91d09120004006c14f0092174a000c075123a01ec01c84890eae000413a928b0166004c1f2843f0572133c489833906aa137403a8039002600b474d8031219e009c068800c804f01d408380390062009c03680010022016c17c80750742027403f8525246a17ec3c38aff14aa194c572407f80fe26ea04ec09d131902ce03a928b00f62474244802d0002057c48980f721f5028633f80fc813b284c51e884d13f1025e08380770009024608d8a90811b30ac4c6807f93d64ae44e8405f87b2084402f407380ea0f64457931d200604847a64067a21a11c2031c07705a5010e0418081005100fe1b780c080771b9424980c2806b043c01f400d991a323c09e8c888017027c002c005001600d40ec800d20fe01a4031803b1cc2035c6bd403b853a00ea006c00b006a07640028007001a047c0218067025e36cc14e8dac80cf3a4414e8e88808700b40348e7720fa09c41744035800a002c01a806920fa010c1888d2d01ba3982021c005001600d4034907d1a720374739400d826201fc6d64005811a002c02186b7010a42f4033800503b2024403984a3012e002c35b805f007a003419640918016010c35b859501220f3204bcec5051a3b0a039c0731c5236cc7218d811d923b1404b8e6680e70b54039409781e64292039cedb1b0e391c7198db91ce6449c2d88e34800b028404b800b0086021403390bd0d6e02340038089008e12840028111013a35046d982d501ae01ca04ec12f1d223a7c09a8e3e812f002c02186b7001a01ec88284a30076042417d8124812302cc005400d801a002a046c00b1ebe003602186b70165002e023802d0016172406c808d068e0a641888cd90122028424a83e90a22003422f906d0d060cb2048c31119b2172406c802d068e2162046c00b008e001c14c85c901b217042e285bd19f632e467f83110cd633642508cfd0aea0402005c00704ea33cc00585b90b6e16d465c8ce3021612ec1668136801709d4679800b011a338c050885108810236050803c800f02440038de917b2027c0468ded05a203246f8408d811a027c0038de917b216dc8fd8ca9060637c43f580970cf603ea04bc08d0b6e001c6f4809f17b247ec65483031be20d1c3f581050d11023604f80071bd237cc14c82d5195244046f64007813a024404b83af064a023465485b70036001c005409d813a32a406f8dda813b025c2138046812f027c0744091813e02446548299064a0bbc6f98de91bda02840014091813e02446ed806920fa037468640919bda023416a91071be5013e11c804f0389019604e80b4809b00d402580d9008602cc19640418ac22f5201ac03501b500f608483cf008201d4070804d007a42e4032833d0bb219ec0ad846f0916018c85e907f095e060c16b8636810f021c8c483590d4a102a032c0e1007a00c40208047079e00d201ec0e100b600f4032804d0d12195452882e880cb0f3c17d80e6807b01341e7804101c241f4031904308de15ec326803d2106053c257403d829e0f3c83e80632086019403386a5007a00442e9804b0d1a076445c82f30c3203d407184bb01ae35da020c0e1009a0f3c0218f5f0faa42f404283cd0af6019c03285950796004402086a511820d5404b835306620bdc185810320a1010602680e100860f34008805b220e021403283cf217a15ec1e580410976019c945809109460554025865f0555038602683cf00ea18d403190bd008603aa026c3cf01aa01341e780e1019d013607f804d0b162ae40848091879e0bec023803101cd00160158091000903fe026858b1572012c643404d879e07140d58495094203fc06180750a2210f40258f5f03be07943458569009a0f4432a800d123e0b7486441378546411a09ac0f3208d04b60368b3f025a01b402d877510be1e9c4e881339dda21543bf8108825b015457240cf8856033a095c1771e9904a62db800a824b0b54768407b808a01ea010c02119d5048e04081c480d701b403580a4823b26ec11a8a5482370c04572411786c2175a00bc521002e) (q (ReplayFast.packedGroup 6 0x1c4f58329000a1b8c0618437077e004c4c6827d00121804002800d13320da444f401391360012003c00d070a00141d2802b0dc6030c004826f0a46001c4b180351102181c56b8a3d154a0be449986150322127c96b4007801a002413782ea800b001c3708004800f00341c2800700560024137801313a20bac59e401388f60022002c00908f600140038127001a0e140158107001209bc4e880130c0e187c0484007800a041c006800904de0e1423d832913a200cc03b83d9007e001c59f806100262b040f580b10ff61c2423740078dc61b84000400580120ca40048007000a11ec006800904de0e1456082ff03d6181c0588063005500160068009002e001c0028385002a0004371847b002700341b0800904de2cf419f88e5071a288c3d380131dda298405c8158802b00340048007000a012c04d861f08f62cfc00a8a90802f00140258009001a0e14003810f021a00ac23d8ac100c600fc0538b3e800f002423d89d0800b00240068385008e00140038077005611ec08789d0802301d424b400180021cca004c001001a279c1c2800915aa00445ae86e306fa02dc5ad833f0032004c53b8023002e00aa00cc00100222d741c2800915aa0df405b8b5b067e1b8c1b0814314720e3495c87a716723bb405d401180020d8400c87a70022007451c4011802200661c28eed003232d493e804b012e00aa008c001070a002456a83610f4e217c9b88aa0801b0004006801115f50036008800d13750066776877f10aa00aa006c011001a11ec572400d8652003403c82131a1e0eec1d18081253d00360088b012742295423d8ae5086e0e94015810f262e18ec0458329077e003420340179f22012c113401586760332009cf050031003e0238d0f24ca0eec37a814f0961002e0008129008a006c0124003800201940264001801e002c084800100d6000c009805b002a007c00b8269022e14244f6401580b6004c0078015067e002c084800100d60be461589ec802f004c000806b147d004e00b80210026040c0014021804e012c00085e3009d004e0018017002605941a88155003e016c0078015067e009c005810900e2000404080430746023c04682ff004244fc50592b91581008603a80270a22122c02580010bc61ad42ad826a80270d440aa801f0002004c3c9401f8002178c0c89205010602040bd81a6802f016c001800f002a0cfc005810905f20c1461580168007003c00a833f004e002c084801f00aa016c00183010c32268c426810f148609ec98b400380b6003c00a833f0016042400f83630002178c61584570716268c31d87a91de600844e88ef501a60eec4c68999000617dc6b14021802a003c00085e3238221ba00fc00f002a0cfc0058109000201ac00f8c2b00b627b200fc00f000201ac3a04015802a003c013800b021201c4552888100b627aa00ac03d001e009c0058109009601c400085e300b627ac09993a50f4e2b5c3bd8305147a481430a808101f200a2007c015001e009c005810900e2015400085e300d62c0457f801f15ca145c02d80af13761d9405c93a51de63df4558863b0d0e17dc37886eb06861a8454283050325007e007802700aa00040358b0106da002c0848521002a008431d870510821dac017401580ea003c11580270016042403880550002284c57f916d15ca10dc02d83910239003e013805514aa003c013804b00e2015400085e3142607c400f8ab106f206d403e8015077610a200fc02700aa00040358b01001604249d288c5137602f4542400f804e002c084807100aa0004035800f003e2b9457f87f510563bb4017c05b015d007e03a80010bc6433c32a9223086e42c430e861107b6060401d83bf080d003e013805514a9002e01b802700e200042f18031001e016c005900d033e3d340958875219e007c2878265012a17dc0178191030e1a8478182f906b600e4020833f1e223eb2020c039001e0004018800b0256143c013807100b621d4132819f1e9a178c867801f005e3c0c1ad900d006e06440c382f9126e02641cf86b9075e17dc21a8107074a00f401f89b3008213e408a87c700a21f2a020c07500b6009c038800f0062002c00085e3007200f401f89b3201a3d34867801f005e00dc43a82650322061c17c839f0d720f64244804b0b8e0c3c309403d804e01c4000806b16c100e600780010062002c095850f004e0154038805b10ea09940cf8f4d0bc6433c00f802f1e060d6c04a86a1126e02641d785f7086a041c1d280b100d600f401c89bd007e2c0a01cc517007100f6000802700aa016c1d2806b136a00fc5744039804e0154375882b10623bb43e48159089626d2005c0750912003c018802700960004005824b16ce0172007c031001e00f4013804b0002178c020801f00e6193401c40418062003c05f8037004e012c00080cb02c2017a01ec0370002142c04980cb02c21eda007c001001e124408c87b6801f06d40188037080e009c02580010bc6003c041881b047100e603a8001078212242ce4037804e012c00085e307c2048a018c03107e60002018c05b004e012c00085e307b24c24031801f00e61fec32380c50786061421f80430c560392017c0750b22009c0388001077612243ad40298002178c90293b10322069a013c075014a0002012c04b04b100862f18d42803f01dc00f401380f2) (ReplayFast.packedGroup 1 0x16c00080050012000c025800f0651000e3708437231200440234001801a0e140038001000a011c04f802d0006032400540078012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33778 : (runProg 6 (evenMask 217) (s33778,get4 s33778 0) p33778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h64 h72 h76 h78 h80 h84 h88 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,Z5438,Z1107,Z1107⟩,⟨(R u40 Z1829 40),Z6444,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2749,Z7494,Z2749,Z2749⟩⟩,⟨⟨(R u84 Z177 84),Z4316,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1292 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 (R u8 Z2049 8) 40),Z6725,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2877,Z7688,Z2877,Z2877⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R (R Z4544 u60 60) u124 124),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u12 Z1425 12),(R (R Z5751 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2305 45),Z6887,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z6024,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),(R Z7144 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3855,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u88 88),Z5476,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1858,Z6500,Z1858,Z1858⟩,⟨Z2774,(R Z7530 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z281 78),Z4374,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1337,(R (R Z5647 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u106 Z2176 106),(R Z6767 u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2946,(R Z7732 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z558,(R (R Z4580 u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1483 29),Z5785,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),(R Z6973 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3294⟩,⟨⟨Z929,Z5243,Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6152,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7232 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1171,Z5516,Z1171,Z1171⟩,⟨(R u109 Z1917 109),(R Z6565 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2802,Z7598,Z2802,Z2802⟩⟩,⟨⟨(R u103 Z342 103),Z4416,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1368,(R (R Z5677 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2217,(R Z6827 u88 88),Z2217,Z2217⟩,⟨(R Z3023 u60 60),Z7780,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4619,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5853,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2480 80),(R Z7052 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3320⟩,⟨⟨Z980,Z5268,Z980,Z980⟩,⟨(R u106 Z1752 106),Z6244,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2615 113),(R Z7308 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4231,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1204 8),(R (R Z5556 u60 60) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2016 103),Z6660,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),(R (R Z7651 u64 64) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4504 u60 60) u124 124),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1400,Z5720,Z1400,Z1400⟩,⟨Z2240,Z6854,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7846,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),Z4704,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1556 29),(R (R Z5872 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z7093,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3439⟩,⟨⟨(R u84 Z1039 84),(R (R Z5304 u60 60) u124 124),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1800,Z6364,Z1800,Z1800⟩,⟨(R u84 Z2670 84),Z7346,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3813,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1116,Z5449,Z1116,Z1116⟩,⟨Z1833,(R Z6452 u88 88),Z1833,Z1833⟩,⟨Z2753,(R Z7503 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z195 1),Z4330,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z5612,Z1307,Z1307⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6731,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7696 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z513 12),Z4551,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u84 Z1450 84),Z5759,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2320 109),(R Z6920 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3242⟩,⟨⟨Z900,Z5216,Z900,Z900⟩,⟨(R Z1628 u64 64),Z6059,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2550 113),Z7165,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1147 u88 88),Z5495,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1865 u104 104),Z6520,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2778,(R Z7538 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z291 78),Z4382,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1347,Z5653,Z1347,Z1347⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6778 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u106 Z2978 106),(R Z7740 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4599,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),Z5802,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6991 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3304⟩,⟨⟨Z954,Z5249,Z954,Z954⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6168 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z7250,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4196,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,Z5526,Z1187,Z1187⟩,⟨(R u40 Z1940 40),Z6580,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2817,Z7625,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4459 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1375,(R (R Z5695 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2223,Z6832,Z2223,Z2223⟩,⟨Z3042,(R Z7795 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4682 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z5859,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),Z7057,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3328⟩,⟨⟨(R u84 Z1018 84),Z5275,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u106 Z1756 106),Z6256,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2628,(R Z7320 u88 88),Z2628,Z2628⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4238,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1215 8),Z5573,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 Z2023 103),Z6676,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u40 Z2843 40),(R Z7667 u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u65 Z440 65),Z4516,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5724,Z1404,Z1404⟩,⟨(R u12 Z2251 12),Z6866,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3158⟩,⟨⟨(R u80 Z759 80),(R (R Z4711 u60 60) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1566 29),Z5976,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R Z7107 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3464⟩,⟨⟨(R u29 Z1044 29),Z5309,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z6392,Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R Z7361 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,Z5460,Z1120,Z1120⟩,⟨(R u40 Z1837 40),(R Z6472 u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2763,(R Z7508 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z232 65),Z4352,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,(R (R Z5622 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6743,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2908 49),(R Z7704 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u12 Z522 12),Z4567,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1470 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6947 u88 88),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3255⟩,⟨⟨(R u84 Z920 84),Z5224,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6100 u64 64),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7187 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1154,Z5499,Z1154,Z1154⟩,⟨(R Z1869 u104 104),(R Z6532 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2782,Z7553,Z2782,Z2782⟩⟩,⟨⟨Z300,Z4402,Z300,Z300⟩,⟨Z1354,(R (R Z5660 u60 60) u124 124),Z1354,Z1354⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6806 u88 88),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z2990,(R Z7753 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z569 12),Z4608,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1493 93),Z5807,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z7004,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z960 u20 20),(R (R Z5255 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1733 u42 42),(R Z6188 u88 88),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2591 49),Z7263,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4210,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,Z5537,Z1193,Z1193⟩,⟨Z1960,Z6596,Z1960,Z1960⟩,⟨(R u103 Z2821 103),(R Z7637 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4470,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1383,Z5700,Z1383,Z1383⟩,⟨Z2230,Z6841,Z2230,Z2230⟩,⟨(R Z3046 u124 124),(R Z7822 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4691,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5864,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2505 49),Z7084,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3339⟩,⟨⟨(R u84 Z1025 84),(R (R Z5282 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1786 u39 39),Z6276,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7334 u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4243 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z5578 u60 60) u124 124),Z1254,Z1254⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6700 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u40 Z2852 40),(R Z7674 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z455 u77 77),Z4530,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1409,Z5742,Z1409,Z1409⟩,⟨(R u106 Z2270 106),Z6872,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 Z813 80),Z4720,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1580 93),Z5988,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R Z7114 u88 88),Z2522,Z2522⟩,Z3489⟩,⟨⟨(R u93 Z1070 93),Z5421,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z6408,Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R Z7382 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,Z5468,Z1131,Z1131⟩,⟨Z1848,(R Z6488 u88 88),Z1848,Z1848⟩,⟨Z2770,Z7517,Z2770,Z2770⟩⟩,⟨⟨Z247,(R (R Z4360 u60 60) u124 124),Z247,Z247⟩,⟨Z1329,Z5641,Z1329,Z1329⟩,⟨(R u106 Z2166 106),Z6753,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2933 113),(R Z7722 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,Z4575,Z554,Z554⟩,⟨(R u29 Z1474 29),Z5781,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z6952,Z2382,Z2382⟩,Z3261⟩,⟨⟨(R u84 Z924 84),(R (R Z5232 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u80 Z1648 80),Z6128,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2558 113),(R Z7227 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1161,(R (R Z5503 u60 60) u124 124),Z1161,Z1161⟩,⟨(R u109 Z1905 109),Z6552,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2786,(R Z7568 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4411 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1358,Z5670,Z1358,Z1358⟩,⟨Z2199,(R Z6817 u64 64),Z2199,Z2199⟩,⟨Z2999,Z7776,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z579 12),Z4614,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1500,(R (R Z5811 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2435,(R Z7026 u64 64),Z2435,Z2435⟩,(R Z3315 u124 124)⟩,⟨⟨(R u84 Z969 84),Z5264,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1737 u42 42),Z6208,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2605 113),(R Z7282 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4216,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1198 u88 88),Z5545,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6640,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2828,(R Z7641 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u8 Z365 8),Z4492,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1390,Z5708,Z1390,Z1390⟩,⟨Z2236,(R Z6847 u64 64),Z2236,Z2236⟩,⟨(R Z3050 u124 124),Z7835,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4698 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5868,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2509 113),Z7089,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3412⟩,⟨⟨(R u84 Z1035 84),Z5299,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z1796 103),(R Z6292 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u84 Z2661 84),(R Z7341 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3729⟩⟩,⟨⟨⟨Z141,Z4248,Z141,Z141⟩,⟨(R u29 Z1267 29),Z5583,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 (R u8 Z2045 8) 40),Z6714,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨(R Z2862 u64 64),(R (R Z7681 u64 64) u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u78 Z491 78),Z4538,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1413,Z5746,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6879,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4726 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z6008,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R Z7127 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩,⟨⟨(R u93 Z1083 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1825 40),Z6428,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2742,(R Z7397 u64 64),Z2742,Z2742⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R (R Z5440 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u40 Z1830 40),(R Z6448 u64 64),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2750,(R Z7500 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u84 Z183 84),Z4326,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1293 93),Z5603,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 (R u8 Z2050 8) 40),Z6726,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨(R Z2887 u104 104),Z7690,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4547,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1440,Z5752,Z1440,Z1440⟩,⟨(R u45 Z2312 45),(R Z6889 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5208,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),(R Z6028 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),Z7152,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),(R (R Z5478 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1859,Z6508,Z1859,Z1859⟩,⟨Z2775,Z7532,Z2775,Z2775⟩⟩,⟨⟨(R u78 Z282 78),Z4378,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1341,Z5649,Z1341,Z1341⟩,⟨(R u106 Z2177 106),Z6768,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2953,Z7734,Z2953,Z2953⟩⟩,⟨⟨(R Z559 u76 76),Z4584,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R Z6975 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3298⟩,⟨⟨Z934,(R (R Z5244 u60 60) u124 124),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1172,(R (R Z5518 u60 60) u124 124),Z1172,Z1172⟩,⟨Z1924,(R Z6567 u64 64),Z1924,Z1924⟩,⟨Z2805,(R Z7604 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z343,Z4420,Z343,Z343⟩,⟨Z1369,Z5678,Z1369,Z1369⟩,⟨Z2218,(R (R Z6828 u64 64) u88 88),Z2218,Z2218⟩,⟨Z3037,(R Z7781 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4620,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2482 u104 104) u110 110),Z7054,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3325⟩,⟨⟨Z981,Z5271,Z981,Z981⟩,⟨(R u106 Z1753 106),(R Z6247 u88 88),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2616 113),Z7311,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4232,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1209 8),Z5557,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2019 103),Z6664,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2833 103),(R Z7653 u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z406,Z4506,Z406,Z406⟩,⟨Z1401,Z5721,Z1401,Z1401⟩,⟨Z2241,(R Z6855 u64 64),Z2241,Z2241⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z756 80),Z4706,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1557 29),Z5956,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R Z7094 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3460⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z5305,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u103 Z1808 103),Z6380,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u84 Z2673 84),Z7351,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1117,(R (R Z5451 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1834,(R Z6456 u88 88),Z1834,Z1834⟩,⟨Z2754,(R Z7505 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),Z4332,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R (R Z5614 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6736 u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7698,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z516 12),Z4552,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5760,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),Z6921,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3243⟩,⟨⟨(R Z905 u20 20),Z5217,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6064,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7176 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z1148,(R (R Z5496 u60 60) u124 124),Z1148,Z1148⟩,⟨(R Z1866 u104 104),Z6524,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2779,Z7546,Z2779,Z2779⟩⟩,⟨⟨Z292,Z4386,Z292,Z292⟩,⟨Z1348,Z5654,Z1348,Z1348⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6794 u88 88),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2979,Z7748,Z2979,Z2979⟩⟩,⟨⟨(R Z563 u76 76),Z4602,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),Z5803,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6994,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3305⟩,⟨⟨(R Z957 u20 20),Z5252,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6180,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z7255,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4198,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,Z5527,Z1190,Z1190⟩,⟨Z1949,Z6584,Z1949,Z1949⟩,⟨Z2818,(R Z7633 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4460 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1376,Z5697,Z1376,Z1376⟩,⟨Z2224,Z6833,Z2224,Z2224⟩,⟨Z3043,(R Z7796 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4683 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5860 u60 60) u124 124),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2493 49),(R Z7067 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3331⟩,⟨⟨(R u84 Z1019 84),Z5279,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u106 Z1758 106),Z6260,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2649 u60 60),Z7323,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4239,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1216,(R (R Z5574 u60 60) u124 124),Z1216,Z1216⟩,⟨(R (R u103 Z2024 103) u104 104),Z6680,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u40 Z2846 40),(R Z7668 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u65 Z441 65),Z4518,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,Z5739,Z1406,Z1406⟩,⟨(R u12 Z2260 12),Z6867,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z776 u77 77),(R (R Z4712 u60 60) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1567 29),Z5980,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R Z7111 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩,⟨⟨(R u29 Z1050 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1818,Z6396,Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z7368,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R (R Z5461 u60 60) u124 124),Z1121,Z1121⟩,⟨Z1838,(R Z6476 u88 88),Z1838,Z1838⟩,⟨Z2764,(R Z7509 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z4354,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1323,Z5623,Z1323,Z1323⟩,⟨(R u109 Z2128 109),(R Z6747 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z7716,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4568,Z531,Z531⟩,⟨(R u29 Z1471 29),Z5777,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),Z6948,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3258⟩,⟨⟨(R u84 Z921 84),Z5226,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u80 Z1638 80),Z6108,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2555 113),Z7202,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1155,(R (R Z5500 u60 60) u124 124),Z1155,Z1155⟩,⟨(R Z1870 u104 104),Z6536,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2783,(R Z7556 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z303 8),Z4404,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1355,Z5661,Z1355,Z1355⟩,⟨Z2189,Z6809,Z2189,Z2189⟩,⟨(R u106 Z2991 106),(R Z7758 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4610 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7008 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3312 u124 124)⟩,⟨⟨Z962,Z5256,Z962,Z962⟩,⟨(R Z1734 u42 42),Z6192,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2602 113),(R Z7264 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4211,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1195 u88 88),Z5538,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,(R Z6600 u64 64),Z1969,Z1969⟩,⟨Z2822,(R Z7638 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u8 Z359 8),Z4471,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1384,Z5701,Z1384,Z1384⟩,⟨Z2231,Z6842,Z2231,Z2231⟩,⟨(R Z3047 u124 124),Z7825,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4692,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1533 93),Z5865,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),Z7085,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3385⟩,⟨⟨(R u84 Z1029 84),Z5283,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1788 u39 39),Z6280,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7336 u88 88),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4244 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z5579,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6708 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2853,(R (R Z7677 u64 64) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z459,Z4531,Z459,Z459⟩,⟨Z1410,Z5743,Z1410,Z1410⟩,⟨Z2273,(R Z6873 u64 64),Z2273,Z2273⟩,Z3183⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4722 u60 60) u124 124),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1581 93),Z5992,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩,⟨⟨(R u93 Z1076 93),Z5425,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z6412,Z1822,Z1822⟩,⟨(R u113 Z2726 113),(R Z7387 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,Z5469,Z1139,Z1139⟩,⟨Z1852,(R (R Z6489 u64 64) u88 88),Z1852,Z1852⟩,⟨Z2771,Z7522,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z250 8),Z4364,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1330,Z5643,Z1330,Z1330⟩,⟨(R u106 Z2170 106),Z6757,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2934 113),Z7725,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z555,Z4576,Z555,Z555⟩,⟨(R u29 Z1475 29),Z5782,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),Z6953,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3263⟩,⟨⟨(R u84 Z925 84),Z5238,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1651 80),Z6132,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2574,(R Z7228 u88 88),Z2574,Z2574⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,Z5505,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z6556,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R Z7576 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4412 u60 60) u124 124),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1359,Z5671,Z1359,Z1359⟩,⟨Z2209,(R Z6818 u88 88),Z2209,Z2209⟩,⟨Z3011,Z7777,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z580 12),Z4615,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1501 29),Z5812,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7029,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u84 Z970 84),(R (R Z5265 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u106 Z1749 106),Z6212,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2612 113),Z7285,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4218,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),(R (R Z5548 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1975 u110 110),Z6648,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u103 Z2829 103),(R (R Z7642 u64 64) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4494,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1394,Z5712,Z1394,Z1394⟩,⟨Z2237,Z6849,Z2237,Z2237⟩,⟨Z3051,(R Z7841 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4699 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1553,(R (R Z5869 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z7090,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3417⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5300 u60 60) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u103 Z1797 103),Z6352,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u84 Z2664 84),(R (R Z7342 u64 64) u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3733⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4251,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u93 Z1281 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 (R u8 Z2046 8) 40),(R Z6719 u88 88),(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2867,(R (R Z7684 u64 64) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4539,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1414,(R (R Z5747 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2298 45),(R Z6880 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4727 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z6012,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),(R Z7136 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3498⟩,⟨⟨Z1091,Z5432,Z1091,Z1091⟩,⟨Z1826,Z6432,Z1826,Z1826⟩,⟨Z2743,(R Z7489 u88 88),Z2743,Z2743⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3800,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1111,Z5441,Z1111,Z1111⟩,⟨(R u40 Z1831 40),(R Z6449 u88 88),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2751,(R Z7501 u88 88),Z2751,Z2751⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4327,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1299 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z6729,Z2083,Z2083⟩,⟨(R Z2888 u88 88),Z7691,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u106 Z505 106),Z4548,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u84 Z1441 84),Z5757,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2318 109),Z6890,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5211,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z6048,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z7158,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1145 u88 88),Z5479,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,Z6512,Z1860,Z1860⟩,⟨Z2776,Z7534,Z2776,Z2776⟩⟩,⟨⟨Z283,Z4379,Z283,Z283⟩,⟨Z1342,(R (R Z5650 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u106 Z2178 106),Z6770,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2964,Z7735,Z2964,Z2964⟩⟩,⟨⟨(R Z560 u76 76),Z4588,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R (R Z6981 u64 64) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3299⟩,⟨⟨Z936,Z5245,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6160,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z7241,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4194,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1173,Z5521,Z1173,Z1173⟩,⟨(R u40 Z1936 40),(R Z6568 u64 64),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2810 u39 39),Z7618,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z344 103),Z4434,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1370,Z5693,Z1370,Z1370⟩,⟨Z2220,Z6829,Z2220,Z2220⟩,⟨Z3038,(R Z7786 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4677,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1509 29),Z5855,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z7055,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3326⟩,⟨⟨Z988,Z5272,Z988,Z988⟩,⟨Z1754,(R Z6248 u88 88),Z1754,Z1754⟩,⟨(R u113 Z2617 113),Z7314,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4234,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1210,Z5558,Z1210,Z1210⟩,⟨(R u103 Z2021 103),Z6668,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2835,(R Z7655 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z429,Z4514,Z429,Z429⟩,⟨Z1402,(R (R Z5722 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z757 80),Z4708,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1564 29),Z5960,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z7100,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3462⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z5306,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u103 Z1809 103),Z6384,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2675 u124 124),(R Z7352 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1118,Z5458,Z1118,Z1118⟩,⟨(R u40 Z1835 40),(R Z6460 u88 88),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2757,(R Z7506 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z226 65),Z4345,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,Z5619,Z1316,Z1316⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6737,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7699,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z518 12),Z4555,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1468 29),Z5774,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R Z6931 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3245⟩,⟨⟨(R Z906 u20 20),(R (R Z5219 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6068,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z7177,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1149,Z5497,Z1149,Z1149⟩,⟨(R Z1867 u104 104),Z6528,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2780,Z7547,Z2780,Z2780⟩⟩,⟨⟨(R u78 Z293 78),Z4388,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1349,Z5658,Z1349,Z1349⟩,⟨(R (R u106 Z2185 106) u110 110),Z6799,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u106 Z2982 106),Z7749,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z567 12),Z4604,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1490 93),(R (R Z5804 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7000 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3306⟩,⟨⟨(R Z958 u20 20),Z5253,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6184,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R Z7256 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4200,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1191,(R (R Z5529 u60 60) u124 124),Z1191,Z1191⟩,⟨Z1956,Z6588,Z1956,Z1956⟩,⟨(R u103 Z2819 103),(R Z7634 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u8 Z354 8),Z4462,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1380,Z5698,Z1380,Z1380⟩,⟨Z2225,(R Z6838 u64 64),Z2225,Z2225⟩,⟨Z3044,Z7818,Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4684 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2497 49),Z7082,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3333⟩,⟨⟨(R u84 Z1023 84),Z5280,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1761,Z6268,Z1761,Z1761⟩,⟨(R (R Z2650 u20 20) u60 60),Z7325,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4240,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1217 8),Z5576,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6688 u64 64),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2847,(R (R Z7672 u64 64) u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),Z4519,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R (R Z5740 u60 60) u124 124),Z1407,Z1407⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6868 u64 64),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4715,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1568 29),(R Z5981 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),(R Z7112 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3467⟩,⟨⟨(R u29 Z1051 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u40 Z1819 40),(R Z6400 u64 64),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2714 113),(R Z7369 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,Z5464,Z1127,Z1127⟩,⟨Z1846,(R Z6480 u88 88),Z1846,Z1846⟩,⟨Z2768,(R Z7510 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4358 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,Z5638,Z1327,Z1327⟩,⟨(R u106 Z2164 106),Z6748,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2927 113),(R Z7717 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z550,Z4569,Z550,Z550⟩,⟨(R u29 Z1472 29),Z5778,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2332 45),Z6949,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3259⟩,⟨⟨(R u84 Z922 84),Z5229,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u80 Z1642 80),Z6120,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2556 113),(R Z7203 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1158,Z5501,Z1158,Z1158⟩,⟨Z1871,Z6544,Z1871,Z1871⟩,⟨Z2784,Z7559,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z305 8),Z4406,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1356,Z5667,Z1356,Z1356⟩,⟨Z2197,Z6811,Z2197,Z2197⟩,⟨(R u106 Z2992 106),Z7761,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4611 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1497 93),Z5809,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7016,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u84 Z967 84),Z5259,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1735,Z6196,Z1735,Z1735⟩,⟨(R u113 Z2603 113),(R Z7277 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4212,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1196 u88 88),(R (R Z5539 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6632,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u103 Z2823 103),(R Z7639 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4476,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1385,(R (R Z5702 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2234,Z6843,Z2234,Z2234⟩,⟨(R Z3048 u124 124),Z7833,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4696,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5866 u60 60) u124 124),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2507 113),Z7086,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3395⟩,⟨⟨(R u84 Z1030 84),Z5284,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1789,Z6284,Z1789,Z1789⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7337 u88 88),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4246,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1260 29),Z5580,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2029 103),(R Z6712 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u40 Z2856 40),(R Z7678 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u12 Z462 12),Z4534,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1411,(R (R Z5744 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u106 Z2279 106),Z6876,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3195⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4723 u60 60) u124 124),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1582 93),Z5996,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z7123,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨(R u93 Z1077 93),Z5426,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1823 40),Z6416,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2731,Z7390,Z2731,Z2731⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3850,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R (R Z5470 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1853,(R (R Z6492 u64 64) u88 88),Z1853,Z1853⟩,⟨Z2772,Z7524,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z260 8),Z4368,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1335,(R (R Z5644 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u106 Z2171 106),(R Z6763 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2939 113),(R Z7729 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z556,(R (R Z4578 u60 60) u124 124),Z556,Z556⟩,⟨(R u29 Z1476 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),Z6955,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3292⟩,⟨⟨Z926,Z5241,Z926,Z926⟩,⟨(R Z1654 u88 88),Z6136,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2575,(R Z7229 u88 88),Z2575,Z2575⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1169,(R (R Z5506 u60 60) u124 124),Z1169,Z1169⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6560,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2794,(R (R Z7577 u64 64) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z340,Z4414,Z340,Z340⟩,⟨Z1360,Z5674,Z1360,Z1360⟩,⟨Z2211,(R Z6822 u88 88),Z2211,Z2211⟩,⟨Z3012,Z7778,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z581 12),Z4616,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1502 29),(R (R Z5814 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2468 80),Z7039,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3318⟩,⟨⟨(R u84 Z971 84),Z5266,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1750,Z6224,Z1750,Z1750⟩,⟨(R u113 Z2613 113),(R Z7289 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4219,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1200,Z5553,Z1200,Z1200⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6652 u64 64),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u103 Z2830 103),(R Z7645 u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R (R Z4502 u60 60) u124 124),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1395,(R (R Z5714 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2238,Z6850,Z2238,Z2238⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7842 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4700 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5870 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z7091,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3432⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5302,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u103 Z1798 103),(R Z6356 u88 88),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2666,Z7343,Z2666,Z2666⟩,Z3735⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4252,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1286 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2047 40),Z6720,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2868,(R (R Z7686 u64 64) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4542 u60 60) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u12 Z1416 12),Z5749,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2301 45),(R Z6882 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4728 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z6016,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z7138,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3500⟩,⟨⟨Z1095,Z5433,Z1095,Z1095⟩,⟨Z1827,Z6436,Z1827,Z1827⟩,⟨Z2744,Z7490,Z2744,Z2744⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3810,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1114,Z5448,Z1114,Z1114⟩,⟨Z1832,(R Z6451 u88 88),Z1832,Z1832⟩,⟨Z2752,(R Z7502 u88 88),Z2752,Z2752⟩⟩,⟨⟨Z194,Z4328,Z194,Z194⟩,⟨Z1304,Z5606,Z1304,Z1304⟩,⟨(R u45 Z2096 45),(R Z6730 u64 64),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7695,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z512,Z4550,Z512,Z512⟩,⟨(R u84 Z1444 84),(R (R Z5758 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2319 109),(R Z6900 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3237⟩,⟨⟨Z883,Z5213,Z883,Z883⟩,⟨(R Z1627 u16 16),Z6057,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),(R Z7162 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,Z5494,Z1146,Z1146⟩,⟨Z1864,Z6516,Z1864,Z1864⟩,⟨Z2777,Z7537,Z2777,Z2777⟩⟩,⟨⟨(R u78 Z290 78),Z4380,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1343,(R (R Z5651 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u106 Z2182 106),Z6772,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2970 u42 42) u60 60),Z7739,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4597,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1486 93),Z5788,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z6987,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3300⟩,⟨⟨Z953,Z5247,Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6164,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),(R Z7247 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4195,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,Z5522,Z1186,Z1186⟩,⟨(R u40 Z1937 40),Z6576,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u103 Z2816 103),(R Z7622 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4458 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1374,Z5694,Z1374,Z1374⟩,⟨Z2221,Z6830,Z2221,Z2221⟩,⟨Z3041,Z7789,Z3041,Z3041⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4680,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),(R Z7056 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3327⟩,⟨⟨(R u84 Z1017 84),(R (R Z5274 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u106 Z1755 106),Z6252,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2626,(R Z7319 u64 64),Z2626,Z2626⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4236,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1211 8),Z5572,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u103 Z2022 103),(R Z6672 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2840,(R (R Z7659 u64 64) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),Z4515,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,Z5723,Z1403,Z1403⟩,⟨(R u12 Z2249 12),Z6864,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z758 80),(R (R Z4710 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1565 29),Z5968,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),(R Z7106 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3463⟩,⟨⟨Z1042,(R (R Z5307 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u103 Z1810 103),Z6388,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2682 49),Z7360,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,Z5459,Z1119,Z1119⟩,⟨(R u40 Z1836 40),(R Z6468 u88 88),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2762,(R Z7507 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z227 65),Z4350,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z5620,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6741,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z7703,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z519 12),Z4556,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1469 29),Z5775,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z6946,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3254⟩,⟨⟨(R Z907 u20 20),Z5223,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6088,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z7181,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1151,Z5498,Z1151,Z1151⟩,⟨Z1868,(R Z6529 u64 64),Z1868,Z1868⟩,⟨Z2781,Z7552,Z2781,Z2781⟩⟩,⟨⟨(R Z296 u72 72),Z4398,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1353,Z5659,Z1353,Z1353⟩,⟨(R (R u106 Z2187 106) u110 110),Z6804,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u106 Z2989 106),Z7752,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z568 12),Z4607,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1492 93),Z5806,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z7002,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3310⟩,⟨⟨(R Z959 u20 20),Z5254,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1712,(R Z6185 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z7258,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4206,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1192,Z5530,Z1192,Z1192⟩,⟨Z1957,Z6592,Z1957,Z1957⟩,⟨Z2820,(R Z7636 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u8 Z356 8),Z4466,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1381,(R (R Z5699 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2229,Z6839,Z2229,Z2229⟩,⟨Z3045,Z7821,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4688,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),(R Z7083 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3335⟩,⟨⟨(R u84 Z1024 84),Z5281,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,⟨(R Z2651 u20 20),(R Z7332 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4242 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1221 8),Z5577,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6696,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u40 Z2850 40),(R Z7673 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u65 Z447 65),Z4520,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,Z5741,Z1408,Z1408⟩,⟨(R u106 Z2269 106),Z6869,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4719,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1569 29),(R Z5984 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),(R Z7113 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩,⟨⟨(R u29 Z1057 29),Z5420,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1820,(R Z6404 u88 88),Z1820,Z1820⟩,⟨(R u113 Z2719 113),Z7381,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3845,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,Z5467,Z1128,Z1128⟩,⟨Z1847,(R Z6484 u88 88),Z1847,Z1847⟩,⟨Z2769,(R (R Z7511 u64 64) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4359 u60 60) u124 124),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1328,(R (R Z5640 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u106 Z2165 106),(R Z6752 u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2928 113),Z7719,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z551,Z4571,Z551,Z551⟩,⟨(R u29 Z1473 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6950,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3260⟩,⟨⟨(R u84 Z923 84),Z5230,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u80 Z1644 80),(R Z6124 u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2557 113),(R Z7215 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,Z5502,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6548,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2785,(R Z7567 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z306 8),(R (R Z4410 u60 60) u124 124),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1357,(R (R Z5669 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2198,Z6814,Z2198,Z2198⟩,⟨(R Z2994 u124 124),(R Z7762 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4612 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5810,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2424 109),Z7017,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3314⟩,⟨⟨(R u84 Z968 84),Z5263,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1736 u42 42),Z6200,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2604 113),Z7278,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4215,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1197 u88 88),Z5542,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6636,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u103 Z2827 103),(R Z7640 u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4478,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1389,(R (R Z5705 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2235,Z6846,Z2235,Z2235⟩,⟨(R Z3049 u124 124),Z7834,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z724,(R (R Z4697 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1535 93),(R (R Z5867 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z7088,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3403⟩,⟨⟨(R u84 Z1031 84),Z5298,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1791 u39 39),Z6288,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2660,(R Z7339 u88 88),Z2660,Z2660⟩,Z3726⟩⟩,⟨⟨⟨Z139,Z4247,Z139,Z139⟩,⟨(R u29 Z1266 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u40 (R u8 Z2043 8) 40),Z6713,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨(R u40 Z2859 40),(R Z7680 u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4536,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1412,Z5745,Z1412,Z1412⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6877 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4724 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z6004,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z7126,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩,⟨⟨(R u93 Z1082 93),Z5427,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1824 40),Z6424,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2734,(R Z7394 u64 64),Z2734,Z2734⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),Z5475,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1854,Z6496,Z1854,Z1854⟩,⟨Z2773,Z7525,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z263 8),Z4370,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1336,Z5646,Z1336,Z1336⟩,⟨(R u106 Z2172 106),Z6766,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2942,(R Z7731 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z557,(R (R Z4579 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1477 29),Z5784,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),(R Z6971 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3293⟩,⟨⟨Z927,Z5242,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7231 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1170,(R (R Z5507 u60 60) u124 124),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6564,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2796,(R Z7587 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u103 Z341 103),Z4415,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1362,Z5675,Z1362,Z1362⟩,⟨Z2212,(R Z6825 u88 88),Z2212,Z2212⟩,⟨Z3018,Z7779,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z585 12),Z4618,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1504 29),(R (R Z5815 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2471 80),(R Z7041 u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3319⟩,⟨⟨Z979,Z5267,Z979,Z979⟩,⟨Z1751,(R Z6232 u64 64),Z1751,Z1751⟩,⟨(R u113 Z2614 113),Z7307,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4220,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1203,Z5554,Z1203,Z1203⟩,⟨(R u103 Z2015 103),Z6656,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2831,(R Z7646 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R (R Z4503 u60 60) u124 124),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1396,Z5719,Z1396,Z1396⟩,⟨Z2239,Z6851,Z2239,Z2239⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7844,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4702,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),Z5871,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z7092,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3434⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5303,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1799,Z6360,Z1799,Z1799⟩,⟨(R u84 Z2667 84),Z7344,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3739⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4314,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1287 93),Z5593,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 (R u8 Z2048 8) 40),Z6724,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2871,(R (R Z7687 u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4543 u60 60) u124 124),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u12 Z1419 12),(R (R Z5750 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2304 45),(R Z6883 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4730,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z6020,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z7139,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3501⟩,⟨⟨Z1102,Z5437,Z1102,Z1102⟩,⟨Z1828,Z6440,Z1828,Z1828⟩,⟨Z2748,Z7492,Z2748,Z2748⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33778 ok33778)
