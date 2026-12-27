import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s38295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 129756331606096) (lf 57349)) (node (lf 8412526040113556504708) (lf 1008905283517022260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 8265096200508301541416) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 2056248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068316684945203691532) (lf 1080987063388209219) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040648847) (lf 1080959575597252654) (lf 16040648847) (lf 16040648847)) (node (lf 139104127590573) (lf 1044909887320424456) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6420178585566483398790) (lf 3539313) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579221) (lf 9150404794865009737744) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672326) (lf 8855446061760190873654) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528305913909) (lf 8781541973183208931348) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429708439) (lf 900827138461597726) (lf 14429708439) (lf 14429708439)) (node (lf 172627352502314) (lf 7379517371482252951582) (lf 172627352502314) (lf 172627352502314)) (node (lf 17248821457) (lf 1130531058946473992) (lf 17248821457) (lf 17248821457)) (node (lf 141303956300009) (lf 17181212708) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1335435) (lf 3359007) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 1116992774085738550) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259987013) (lf 7379508371979579588652) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 13288824902) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11342585993) (lf 3244363) (lf 11342585993) (lf 11342585993)) (node (lf 25841409253391) (lf 6715326490739862650896) (lf 25841409253391) (lf 25841409253391)) (node (lf 1974481) (lf 9150593962542034059310) (lf 1974481) (lf 1974481)) (node (lf 16040943791) (lf 90169349013516) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940559) (lf 3506557) (lf 14026940559) (lf 14026940559)) (node (lf 846776247694688404) (lf 8265096187314162008080) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 778323) (lf 1080981565829988416) (lf 778323) (lf 778323)) (node (lf 136905641205973) (lf 7305658333195195957270) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269907) (lf 819747502097350696) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 9298059819944828796958) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 882790748645785614) (lf 1990891) (lf 1990891)) (node (lf 141304224719085) (lf 8560226090190170095654) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 9463472261) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 123158389325888) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128107132035269) (lf 1080958476085624876) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 16846258284) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3020038157) (lf 3539291) (lf 3020038157) (lf 3020038157)) (node (lf 131403384938639) (lf 6420241635954756255760) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353681) (lf 8265042163909842763828) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363561) (lf 7305586271203111387150) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013723795) (lf 756694357259911184) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 7379454321087469649950) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369941) (lf 9150593976835685220424) (lf 8389369941) (lf 8389369941)) (node (lf 8121147479) (lf 114359276273686) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 810742501865848876) (lf 1302673) (lf 1302673)) (node (lf 12819292335) (lf 6641602578033813061672) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 1130531059885998102) (lf 6778560549) (lf 6778560549)) (node (lf 141304224686305) (lf 15570108472) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 1543626759) (lf 1543626759)) (node (lf 3020251147) (lf 963886881576763476) (lf 3020251147) (lf 3020251147)) (node (lf 15906513037) (lf 9298167914032467279916) (lf 15906513037) (lf 15906513037)) (node (lf 13429788193594314408036) (lf 140754334695542) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 25840603750407) (lf 3211625) (lf 25840603750407) (lf 25840603750407)) (node (lf 131952939434128) (lf 8855220860888101011472) (lf 131952939434128) (lf 131952939434128)) (node (lf 102762974726246480931749908) (lf 954863182198341686) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 8707754993589701623822) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 1008895936393117712) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813353) (lf 6715398556030482104350) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321431) (lf 9150666047623862812768) (lf 15101321431) (lf 15101321431)) (node (lf 1117028513516142806) (lf 1044925280483213348) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 29140078338053) (lf 963865983540641827) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 8855256902879259574312) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 137999849816102) (lf 7986864231) (lf 7986864231)) (node (lf 3326211) (lf 134153572876356) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548871) (lf 3358995) (lf 8781695128555888640080) (lf 548871)) (node (lf 30239724199943) (lf 1135006073083625524) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504384708614) (lf 8855446054063609479208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642313) (lf 138005219033144) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 40134926016521) (lf 3547567) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068532865973856010252) (lf 1117015865977405536) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130855843971214) (lf 8265042160611307880494) (lf 130855843971214) (lf 130855843971214)) (node (lf 1957999) (lf 108860778528776) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898505) (lf 3342709) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412501) (lf 963849490866372624) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 954873077803057216) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187077582389300) (lf 8781587009179482718228) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 100615985488019) (lf 1008895937332641822) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 900806791725056030) (lf 1548443) (lf 1548443)) (node (lf 942183) (lf 140747891343368) (lf 942183) (lf 942183)) (node (lf 136905708437736) (lf 1153055656032239652) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 109962102112320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 9150395803058917769260) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 1130534361642156102) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3244369) (lf 1138699) (lf 1138699)) (node (lf 1360112928808026126) (lf 7895918111459421437968) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 14027399313) (lf 819754092523339828) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946281) (lf 1153011673955860492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697043081) (lf 3408255) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857884217955877012) (lf 8265105194513416765456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 1117015860944044096) (lf 2056413) (lf 2056413)) (node (lf 139104664461493) (lf 10066788374) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 156136825651220) (lf 954870334661230632) (lf 156136825651220) (lf 156136825651220)) (node (lf 532541) (lf 9150539910550412492830) (lf 532541) (lf 532541)) (node (lf 1990819) (lf 16845488142) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345131228) (lf 17181229094) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 131954482479168) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249747652) (lf 8265042159511796252716) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 16510050422) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940491) (lf 3440993) (lf 9731940491) (lf 9731940491)) (node (lf 16174669997) (lf 7379472327789397770256) (lf 16174669997) (lf 16174669997)) (node (lf 16309199059) (lf 8265096207105371308084) (lf 16309199059) (lf 16309199059)) (node (lf 17248952559) (lf 90169483231246) (lf 17248952559) (lf 17248952559))) (node (node (lf 1220629) (lf 810727102260609040) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 6420241643651337650206) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843421) (lf 9298276015816687157320) (lf 1843421) (lf 1843421)) (node (lf 7986896951) (lf 134150485868566) (lf 7986896951) (lf 7986896951))) (node (node (lf 15033680016) (lf 963864889196724268) (lf 15033680016) (lf 15033680016)) (node (lf 175926223011896) (lf 783718698434543656) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241445) (lf 140754333909014) (lf 15638241445) (lf 15638241445)) (node (lf 141304157634784) (lf 2097208) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 4764917767) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 1080980471888609364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960239304844) (lf 810743594733699118) (lf 120960239304844) (lf 120960239304844)) (node (lf 16175177963) (lf 7305586267904576503816) (lf 16175177963) (lf 16175177963))) (node (node (lf 9961448981879698046982) (lf 3342697) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3691405331) (lf 810727102059282448) (lf 3691405331) (lf 3691405331)) (node (lf 134705007206597) (lf 1116992771199598646) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 134149948997646) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371475) (lf 1080953530431176720) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524279136297) (lf 7895990176750040891422) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826975) (lf 698136016694919176) (lf 1826975) (lf 1826975)) (node (lf 1117028512710705334) (lf 107763145932836) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88255274378863047984037892) (lf 1080959575597105187) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 954855485616947240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 11141341222) (lf 7986798631) (lf 7986798631)) (node (lf 3482023) (lf 1153035867104346182) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 130857453863016) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 954870335600754742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 9298275998224501112872) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 13154607172) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9740205152083120300038) (lf 3162439) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11611185293) (lf 1117024657037197347) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192777) (lf 7896161322331974303790) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449960495) (lf 134149546344456) (lf 7449960495) (lf 7449960495))) (node (node (lf 1225023080250851336) (lf 3449251) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64324987297813) (lf 1134986279256588304) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 1117002666804314176) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028083) (lf 6125057705276382412822) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782210711) (lf 1116982328389730334) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 1080950779504230430) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 936833944040112140) (lf 1925349) (lf 1925349)) (node (lf 2056435) (lf 1044926379994841126) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 116553870237760) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 7822239236948668891180) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 16846028880) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722763) (lf 3539285) (lf 9597722763) (lf 9597722763)) (node (lf 11745452199) (lf 9297870661063897497616) (lf 11745452199) (lf 11745452199)) (node (lf 15101206729) (lf 900818886352961588) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992464) (lf 107761535320076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940553) (lf 3539327) (lf 14026940553) (lf 14026940553)) (node (lf 31339772796951) (lf 9150593946049359642640) (lf 31339772796951) (lf 31339772796951)) (node (lf 1826971) (lf 1135043453861691456) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513076) (lf 107762206408726) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 157236471259158) (lf 1008898681950724136) (lf 157236471259158) (lf 157236471259158)) (node (lf 8389107765) (lf 9150548917749667250206) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 137998641856532) (lf 7852597349) (lf 7852597349)) (node (lf 9335178535360133824700) (lf 140750642249784) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 138546787123235) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044949476249747592) (lf 8855392013067104190508) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 1130534363923857512) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988677) (lf 3539297) (lf 11610988677) (lf 11610988677)) (node (lf 11611218065) (lf 8855211853688846254096) (lf 11611218065) (lf 11611218065)) (node (lf 16309182611) (lf 8855401024664405458996) (lf 16309182611) (lf 16309182611)) (node (lf 16175177961) (lf 91268994875406) (lf 16175177961) (lf 16175177961))) (node (node (lf 5704425477) (lf 79169334018064) (lf 5704425477) (lf 5704425477)) (node (lf 135801968320663) (lf 7379472335485979164702) (lf 135801968320663) (lf 135801968320663)) (node (lf 2072797) (lf 8855446078252865290324) (lf 2072797) (lf 2072797)) (node (lf 113038991888536552793096246) (lf 7305658340891777351716) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 352291) (lf 1008913530458210348) (lf 352291) (lf 352291)) (node (lf 21475369016) (lf 6715425583125804515368) (lf 21475369016) (lf 21475369016)) (node (lf 16443547845) (lf 137999715598372) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 140753461166136) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 1008923970718318659) (lf 11745452171) (lf 11745452171)) (node (lf 14966988999) (lf 7379517380278345973806) (lf 14966988999) (lf 14966988999)) (node (lf 15906726061) (lf 90169080578056) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745239183) (lf 3342701) (lf 11745239183) (lf 11745239183)) (node (lf 12148170899) (lf 8264952072126085890064) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 8265042165009354391606) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880243) (lf 90169885884436) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256632915856606773254) (lf 756694358199435294) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524816023593) (lf 9297942726354516951070) (lf 66524816023593) (lf 66524816023593)) (node (lf 193520556818524) (lf 1130494775062216712) (lf 193520556818524) (lf 193520556818524)) (node (lf 66528440393785) (lf 114360215797796) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 99517145063557) (lf 819754099167117364) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490495621) (lf 1116985074618204200) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 1130533259983028262) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 135253218738246) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 17181802604) (lf 1204359)) (node (lf 100616656707719) (lf 1008913531129298998) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503777927) (lf 7895990184446622285868) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487591464) (lf 1130534361507938372) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13490004103) (lf 3342663) (lf 13490004103) (lf 13490004103)) (node (lf 15906218125) (lf 6198817656675055681552) (lf 15906218125) (lf 15906218125)) (node (lf 1513271053890756680) (lf 9298113871936450363438) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192090799) (lf 6051207673089068548108) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731956873) (lf 3391869) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025196665124454420) (lf 8855337954478412857360) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568553853078) (lf 1080980466318344256) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664576181) (lf 90170020102166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237129) (lf 1135014319085289502) (lf 1237129) (lf 1237129)) (node (lf 2056371) (lf 7896107270340352737310) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 1130537656284774412) (lf 1925351) (lf 1925351)) (node (lf 1711436585663037500) (lf 107763280150566) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 117653516083264) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 900814488306450476) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 140754334384208) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 7379454313390888255504) (lf 12819226767) (lf 12819226767)) (node (lf 15101206673) (lf 1080962874132135988) (lf 15101206673) (lf 15101206673)) (node (lf 1657386792527921232) (lf 127552744914956) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3422740499) (lf 117660831105059) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508503) (lf 9298275985030361579536) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 8265105225299742343240) (lf 1810525) (lf 1810525)) (node (lf 9298276040562678857908) (lf 8707754997987748134934) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966579351) (lf 1080956277062393896) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 9298167906335885885470) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 1130494776001740822) (lf 7315693637) (lf 7315693637)) (node (lf 25636487262) (lf 13959299128) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (node (lf 15637749897) (lf 1008916280780783688) (lf 15637749897) (lf 15637749897)) (node (lf 15906513093) (lf 8855401020266358947884) (lf 15906513093) (lf 15906513093)) (node (lf 68726792478765) (lf 140754334613612) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 25839664226315) (lf 3260771) (lf 25839664226315) (lf 25839664226315)) (node (lf 95669055717520) (lf 7379481334988652527632) (lf 95669055717520) (lf 95669055717520)) (node (lf 64327135043605) (lf 9150666023434607001652) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952553) (lf 7305793436785970806798) (lf 17248952553) (lf 17248952553))) (node (node (lf 14295408787) (lf 954870333050617872) (lf 14295408787) (lf 14295408787)) (node (lf 1107986125593821334) (lf 8855211861385427648542) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338079) (lf 8855446079352376918102) (lf 6510338079) (lf 6510338079)) (node (lf 136905775440055) (lf 1153012775078117412) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1400995) (lf 819750800632234030) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 8855247895680004816936) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1130537657895387172) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 114362363281476) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 1135024764781297750) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966988943) (lf 900815587818078254) (lf 14966988943) (lf 14966988943)) (node (lf 16980517101) (lf 7305658325498614562824) (lf 16980517101) (lf 16980517101))) (node (node (lf 96217938911367) (lf 3375473) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308920467) (lf 7379517363785671557136) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 8265096208204882935862) (lf 1761367) (lf 1761367)) (node (lf 68727329415253) (lf 140747420925972) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159251) (lf 819744752982736926) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242388008) (lf 8855247890182446678046) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101321425) (lf 936833943771676680) (lf 15101321425) (lf 15101321425)) (node (lf 1693419988264583224) (lf 129753378816036) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6641602578041397330052) (lf 954862087988478004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295801989) (lf 8265042157312772997160) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 140748629696550) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 1153051260267364422) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 134154378182736) (lf 155653)) (node (lf 1368103) (lf 1008905279020490804) (lf 1368103) (lf 1368103)) (node (lf 47833655336967) (lf 8855392010868080934952) (lf 47833655336967) (lf 47833655336967)) (node (lf 1908841) (lf 127553751547960) (lf 1908841) (lf 1908841))) (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059428) (lf 1080987068958376032) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040845455) (lf 1116988373153087534) (lf 16040845455) (lf 16040845455)) (node (lf 15906676909) (lf 1098953083654176776) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 3178869) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 9297978747454954586128) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672278) (lf 9150593966940080570422) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329300533) (lf 9002902902068126203924) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159239) (lf 954849988058832926) (lf 12282159239) (lf 12282159239)) (node (lf 1564861) (lf 8264961087021922041886) (lf 1564861) (lf 1564861)) (node (lf 1153045214564942032) (lf 1130533257969762312) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141303956283625) (lf 1153049058962374692) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1597579) (lf 3408159) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 1135007172595253302) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 40136939708425) (lf 7822230229749414133804) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 16845946950) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490069641) (lf 3293515) (lf 13490069641) (lf 13490069641)) (node (lf 61026049810471) (lf 711647910256951312) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712273) (lf 9298167915131978907694) (lf 1712273) (lf 1712273)) (node (lf 16040911023) (lf 8560027917512914272268) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940559) (lf 3539325) (lf 14026940559) (lf 14026940559)) (node (lf 1098981675319574692) (lf 8855391997673941401616) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1558297154291384394) (lf 1117010363385823296) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 136905641205941) (lf 7674593214670058078230) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269899) (lf 92369916002344) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 7896161313535881281566) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 1130512367651176462) (lf 1925315) (lf 1925315)) (node (lf 141304224653501) (lf 1153035864956862502) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786378440740) (lf 131948912050211) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 114912455598217) (lf 1116987273641459756) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150634525732254580904) (lf 15973179502) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3020005381) (lf 3318163) (lf 3020005381) (lf 3020005381)) (node (lf 8781505959233624260750) (lf 6641602564839673528336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 8855337974269622157364) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 7674521152677973508110) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161207443) (lf 774708755769425936) (lf 14161207443) (lf 14161207443)) (node (lf 11437233557518980268054) (lf 8264898036627138740254) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 761941) (lf 9298167929425630068808) (lf 761941) (lf 761941)) (node (lf 8121147447) (lf 1153035863883120662) (lf 8121147447) (lf 8121147447))) (node (node (lf 1843359) (lf 94562295316515) (lf 1843359) (lf 1843359)) (node (lf 12819292319) (lf 8264916056523206393896) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 1130537656955863062) (lf 15906709733) (lf 15906709733)) (node (lf 141303956250849) (lf 15972810808) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 2617368583) (lf 2617368583)) (node (lf 7181017131) (lf 1008922875703066708) (lf 7181017131) (lf 7181017131)) (node (lf 15906611397) (lf 9150666019036560490540) (lf 15906611397) (lf 15906611397)) (node (lf 13429734148749317144620) (lf 666607515399782408) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961448974183116652550) (lf 3228009) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 9150368766067990708240) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 963870381587300406) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 9076689875064563744782) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087049461892) (lf 1008885487811190800) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136309) (lf 783713200876404766) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 9298240000213807661152) (lf 1843423) (lf 1843423)) (node (lf 1117028513516142774) (lf 1062939679261130788) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 55528894341157) (lf 1008901984982138926) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9150404808059149271080) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1130511269750145062) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 135253084520516) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 9076870055333542608976) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 100059853537315) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430052551) (lf 9150593959243499175976) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642281) (lf 17181925432) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9740061023700435124228) (lf 3178821) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611234469) (lf 1135030262339436640) (lf 11611234469) (lf 11611234469)) (node (lf 130856783577230) (lf 8855337970971087274030) (lf 130856783577230) (lf 130856783577230)) (node (lf 7584211051) (lf 114358336749576) (lf 7584211051) (lf 7584211051))) (node (node (lf 44531361882121) (lf 3252619) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 1008885487811166224) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 963880277192015936) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676557187077582258228) (lf 127553281785876) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 118208171532435) (lf 1008893184392585246) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 954849988058808350) (lf 2056381) (lf 2056381)) (node (lf 942147) (lf 140754333794312) (lf 942147) (lf 942147)) (node (lf 140754200477928) (lf 891803990382542886) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 1089541) (lf 3522847) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 109964249595968) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 9297969755648862617644) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 1130538759688732742) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 3375445) (lf 1006739467) (lf 1006739467)) (node (lf 1360147563759878182) (lf 8264852992934283558928) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 16175079633) (lf 7379517383576880857140) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 1153012773467504652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187981) (lf 3441023) (lf 1187981) (lf 1187981)) (node (lf 1098981675319459988) (lf 8855401004873196158992) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810587) (lf 1135030259721961536) (lf 1810587) (lf 1810587)) (node (lf 139104664330421) (lf 1044917583901818902) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 156136825651212) (lf 963862690173468712) (lf 156136825651212) (lf 156136825651212)) (node (lf 8389140541) (lf 9298113863140357341214) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 1130533258372415502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131196) (lf 1153049059096592422) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 136347495432227) (lf 128104447402149) (lf 128104447402149)) (node (lf 936859236700815496) (lf 9150485875051465343020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742795) (lf 16846340214) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988683) (lf 3473761) (lf 11610988683) (lf 11610988683)) (node (lf 11745435793) (lf 7822194185559232315408) (lf 11745435793) (lf 11745435793)) (node (lf 14295916691) (lf 8855392017465150701620) (lf 14295916691) (lf 14295916691)) (node (lf 16175194321) (lf 1153011674090078222) (lf 16175194321) (lf 16175194321))) (node (node (lf 3556941843) (lf 819744752043212816) (lf 3556941843) (lf 3556941843)) (node (lf 100617327796375) (lf 6641602572536254922782) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 8265105231896812109908) (lf 16980386013) (lf 16980386013)) (node (lf 7986798679) (lf 17181098006) (lf 7986798679) (lf 7986798679))) (node (node (lf 1335331) (lf 1008900880973791267) (lf 1335331) (lf 1335331)) (node (lf 175926223011896) (lf 7822203205952626606120) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443613413) (lf 747687708499165220) (lf 16443613413) (lf 16443613413)) (node (lf 141304157569248) (lf 1108013059601662008) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 4765048839) (lf 3178809) (lf 4765048839) (lf 4765048839)) (node (lf 11745468587) (lf 1117009266760155220) (lf 11745468587) (lf 11745468587)) (node (lf 129756332327052) (lf 8264952088618760306734) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507057873069) (lf 82472499068936) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956875) (lf 3178861) (lf 9731956875) (lf 9731956875)) (node (lf 7717969971) (lf 7379508356586416799760) (lf 7717969971) (lf 7717969971)) (node (lf 121510330671253) (lf 1135007169977516086) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 135249460641806) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 1116982327450206224) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953542185) (lf 8264925058224903012382) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 1130485978969063432) (lf 1843297) (lf 1843297)) (node (lf 1112522164304265398) (lf 108862657576996) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88255274414891845003001860) (lf 1116988373152940067) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940565910645915652) (lf 963862685005905960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 16845684774) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 127556637229126) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 134155988795496) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 963870386754863158) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 6715398563727063498796) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820840) (lf 16845930564) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9740205152083120300036) (lf 3211591) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 15906218149) (lf 1117024659922944112) (lf 15906218149) (lf 15906218149)) (node (lf 53331750363153) (lf 8265096203806836424750) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449927727) (lf 135249057988616) (lf 7449927727) (lf 7449927727))) (node (node (lf 1225023080250834952) (lf 3187075) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93089501971846011145191444) (lf 7822320286348798918672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 999917328870719638) (lf 1135017065582231616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641320661) (lf 738672806019235862) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7896026205551422750854) (lf 1116979577060089886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 1116979577060065310) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 10403020812) (lf 1990885) (lf 1990885)) (node (lf 2056427) (lf 1071947978161717286) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 116561319460928) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532530700077006856) (lf 8264961094718503436332) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108474212521) (lf 1044949473161969744) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476770955) (lf 3359063) (lf 11476770955) (lf 11476770955)) (node (lf 12819226791) (lf 6346436645261274316816) (lf 12819226791) (lf 12819226791)) (node (lf 16174948553) (lf 954862082686713908) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662171752) (lf 108861046964236) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1712273) (lf 89619861889040) (lf 1712273) (lf 1712273)) (node (lf 65424767508531) (lf 9298167898639304491024) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056403) (lf 7896161336625625464904) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618382004) (lf 7674737329858134196246) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 157236471259150) (lf 1008913530189774888) (lf 157236471259150) (lf 157236471259150)) (node (lf 499757) (lf 9298122870339612098590) (lf 499757) (lf 499757)) (node (lf 7047258181) (lf 16845537300) (lf 7047258181) (lf 7047258181)) (node (lf 210014640652382) (lf 13288128568) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 13221798021) (lf 13221798021)) (node (lf 11342749833) (lf 138549404860480) (lf 11342749833) (lf 11342749833)) (node (lf 1044949476249731208) (lf 9150539918246993887276) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1126030764565946538) (lf 1130538761970434152) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 774698310208405636) (lf 3162467) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174653609) (lf 9150359758868735950864) (lf 16174653609) (lf 16174653609)) (node (lf 8929188018558074372242) (lf 8855446060660679245876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248952557) (lf 891790796243009550) (lf 17248952557) (lf 17248952557))) (node (node (lf 5704687637) (lf 900799095143424016) (lf 5704687637) (lf 5704687637)) (node (lf 855784546461073558) (lf 7822194193255813709854) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 9150593983432754987092) (lf 1826911) (lf 1826911)) (node (lf 136905775538391) (lf 91270471270436) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 417827) (lf 1080958479508570156) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 810740296198815784) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 11007123492) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 140753863868472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 1008923977362178134) (lf 15772016811) (lf 15772016811)) (node (lf 16040730823) (lf 7822239238048180518958) (lf 16040730823) (lf 16040730823)) (node (lf 139104396091621) (lf 8560027915313891016712) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96217938911371) (lf 3211631) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 8855247882485865283600) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 8855337975369133785142) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16309182643) (lf 747678905762365460) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777031044682629126) (lf 774708756708950046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11511056563710617616424) (lf 810734798640676894) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1585320401457348688) (lf 85221278416904) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440295481) (lf 8560226089090658467876) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125906229469349) (lf 98960341893155) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111478853765) (lf 1134999473396121640) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 17181491270) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 135256305746036) (lf 1335431)) (node (lf 127005875314855) (lf 1080963977066709046) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 8264925065921484406828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 1130537660042870852) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9731907717) (lf 3457353) (lf 9731907717) (lf 9731907717)) (node (lf 130303739076749) (lf 6346391609265000529936) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756624) (lf 8265105211006091182126) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194343) (lf 1153003977374351372) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956873) (lf 3416479) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593222676) (lf 9150485859658302554128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798001593970114710) (lf 1117009263874179136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 8560027923010472411158) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220745) (lf 774711505823563816) (lf 1220745) (lf 1220745)) (node (lf 1400987) (lf 8265042151815214858270) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 1130538755796418572) (lf 1990887) (lf 1990887)) (node (lf 1711436585662906428) (lf 108862791794726) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 123151745286179) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 954857684640202796) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 15570526312) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1140957195) (lf 3391835) (lf 1140957195) (lf 1140957195)) (node (lf 16040583343) (lf 8264898028930557345808) (lf 16040583343) (lf 16040583343)) (node (lf 16174948497) (lf 1116991671687970868) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107241) (lf 17181016076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10109185075051545919507) (lf 136350381572163) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 30239992635415) (lf 6420223629252828135454) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321749) (lf 8855401035659521736776) (lf 6510321749) (lf 6510321749)) (node (lf 2023543) (lf 8781541974282720559126) (lf 2023543) (lf 2023543))) (node (node (lf 12819095695) (lf 1134999476013858856) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 9150666011339979096094) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 1130511268676403222) (lf 7315693605) (lf 7315693605)) (node (lf 210014640652382) (lf 1044949469739221048) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 1543577607) (lf 1543577607)) (node (lf 1044928033423917192) (lf 1080973869248479267) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027366541) (lf 9298122878036193493036) (lf 14027366541) (lf 14027366541)) (node (lf 68727060930661) (lf 140754334629998) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 25839664226311) (lf 3309923) (lf 25839664226311) (lf 25839664226311)) (node (lf 131953073684648) (lf 7822203192758487072784) (lf 131953073684648) (lf 131953073684648)) (node (lf 12544308438262509879364) (lf 9298239976024551850036) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175145169) (lf 107761669537806) (lf 16175145169) (lf 16175145169))) (node (node (lf 12147925125) (lf 963849490866135056) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974220062870) (lf 9150359766565317345310) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778327) (lf 9150593984532266614870) (lf 778327) (lf 778327)) (node (lf 136905775308983) (lf 891802890870915108) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1466531) (lf 95661806960675) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 9150395800859894513704) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 140748495478820) (lf 7986815079) (lf 7986815079)) (node (lf 3260675) (lf 127556503011396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964965) (lf 1135024766928781398) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040730767) (lf 954858784151830574) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091565) (lf 7674593206973476683784) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480967) (lf 3408241) (lf 10671480967) (lf 10671480967)) (node (lf 8929043885775664726162) (lf 7822239221555506102288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 8855392018564662329398) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329415221) (lf 7305793440084505690132) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429642899) (lf 89620801388574) (lf 14429642899) (lf 14429642899)) (node (lf 499763) (lf 9150395795362336374814) (lf 499763) (lf 499763)) (node (lf 17248821471) (lf 10402988040) (lf 17248821471) (lf 17248821471)) (node (lf 1693419988130267192) (lf 130852890460196) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 8412526040113757855906) (lf 954870335466537012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369543813) (lf 8855337967672552390696) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 140754334040102) (lf 16577781959) (lf 16577781959)) (node (lf 3195149) (lf 9076870049835984470086) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3408145) (lf 135253889826896) (lf 90119)) (node (lf 30239724216359) (lf 1008913530995081268) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 8265105207707556298792) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738633) (lf 138004279394360) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 22541129293831) (lf 3506497) (lf 22541129293831) (lf 22541129293831)) (node (lf 11068532857727317475340) (lf 1117015863829921888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130856783577286) (lf 1135002771931004974) (lf 130856783577286) (lf 130856783577286)) (node (lf 16980484269) (lf 140746615619592) (lf 16980484269) (lf 16980484269))) (node (node (lf 9346855575561) (lf 3195253) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 900799095143661584) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038389123694614) (lf 9298167919530025418806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 114359142055956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 963859941058854942) (lf 14429642887) (lf 14429642887)) (node (lf 1548467) (lf 9150404802561591132190) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 1130534357481406472) (lf 843877) (lf 843877)) (node (lf 1153058410315284712) (lf 1153051257985663012) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1335443) (lf 3440927) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1135014320695902262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 8264952087519248678956) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915945) (lf 1130531063107223622) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13490266249) (lf 3178833) (lf 13490266249) (lf 13490266249)) (node (lf 61026049810447) (lf 7379409277394614468624) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206729) (lf 9298239972726016966702) (lf 15101206729) (lf 15101206729)) (node (lf 1080995317913796782) (lf 8781388846397831544844) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675319574676) (lf 9150539902853831098384) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827037) (lf 1135024762163740736) (lf 1827037) (lf 1827037)) (node (lf 136905641074869) (lf 91269531746326) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 156134677839884) (lf 900812295390167080) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362575925) (lf 8265096195010743402526) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 936833944174329870) (lf 1925283) (lf 1925283)) (node (lf 141304224522429) (lf 127554489745446) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11074084997) (lf 3408169) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786378440712) (lf 131952334995520) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128106595131529) (lf 1135001672419377196) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 16846274670) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745468585) (lf 6715389541134645952528) (lf 11745468585) (lf 11745468585)) (node (lf 5839167571) (lf 9150485879449511854132) (lf 5839167571) (lf 5839167571)) (node (lf 16175194345) (lf 82472901722126) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161436819) (lf 783715955024183312) (lf 14161436819) (lf 14161436819)) (node (lf 11437512781245968695334) (lf 9150341752166807830558) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1024093) (lf 9150666034429723279432) (lf 1024093) (lf 1024093)) (node (lf 66528440148023) (lf 127553416003606) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15100797073) (lf 94568939257900) (lf 15100797073) (lf 15100797073)) (node (lf 12819226783) (lf 9297933724652820332584) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 1130538756467507222) (lf 16443580645) (lf 16443580645)) (node (lf 1157563659344281824) (lf 16375513144) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 4764852231) (lf 4764852231)) (node (lf 3154468875) (lf 1008922871206674499) (lf 3154468875) (lf 3154468875)) (node (lf 15906414733) (lf 9298239971626505338924) (lf 15906414733) (lf 15906414733)) (node (lf 13429788191944845590572) (lf 81372987424776) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961448981879765196810) (lf 3260777) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3691421747) (lf 9297942718657935556624) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 1008906378532094006) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679251) (lf 114358739402766) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 7379481342685233922078) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 9298276029010826690656) (lf 1827031) (lf 1827031)) (node (lf 1117028513516011702) (lf 1107975676205924388) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 88253503491431971867082756) (lf 1008901980485607470) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734143692805) (lf 9297978760649094119464) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449927719) (lf 1130512369261789222) (lf 7449927719) (lf 7449927719)) (node (lf 3416479) (lf 17181474884) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1153055658985029712) (lf 1106053)) (node (lf 56628003266567) (lf 100066497396790) (lf 56628003266567) (lf 56628003266567)) (node (lf 15503794375) (lf 9298167911833444024360) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 1130512371275055172) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234445) (lf 1135030259721961539) (lf 11611234445) (lf 11611234445)) (node (lf 130856783495310) (lf 9150485876150976970798) (lf 130856783495310) (lf 130856783495310)) (node (lf 7584211047) (lf 127552476479496) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224988445433233416) (lf 3342711) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 1080943082922835984) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653068487) (lf 1008916274136809536) (lf 135804653068487) (lf 135804653068487)) (node (lf 112434528969722038816768052) (lf 134150351650836) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 100615985488007) (lf 1080950779504255006) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 963857187447767070) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 698136016963354636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140754200461544) (lf 936839987327336486) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 872488965) (lf 3178789) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 116553870213155) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 819749694476828716) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388457) (lf 140754334302278) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885787659) (lf 3391829) (lf 2885787659) (lf 2885787659)) (node (lf 1360147563759878158) (lf 8855148803294062952464) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 15101206673) (lf 8264961099116549947444) (lf 15101206673) (lf 15101206673)) (node (lf 62129856913489) (lf 9395699724) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187977) (lf 3473791) (lf 1187977) (lf 1187977)) (node (lf 1499191) (lf 9298122862643030704144) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 1117024657037197376) (lf 1827027) (lf 1827027)) (node (lf 134705544077493) (lf 140747555143702) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1279072875734794252) (lf 1008898681950502947) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4094074925) (lf 8265105202209998159902) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 140754333843470) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 1153051258119880742) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221601413) (lf 3326251) (lf 13221601413) (lf 13221601413)) (node (lf 11342766217) (lf 136350381572160) (lf 11342766217) (lf 11342766217)) (node (lf 8560226109437932765320) (lf 9298059827641410191404) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 2097307) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940485) (lf 3490145) (lf 9731940485) (lf 9731940485)) (node (lf 16174669993) (lf 7895981161854204739600) (lf 16174669993) (lf 16174669993)) (node (lf 16309215443) (lf 9150539922645040398388) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347177) (lf 747675607227482126) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5704425491) (lf 819734301515366416) (lf 5704425491) (lf 5704425491)) (node (lf 105015642742935) (lf 6715389548831227346974) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810645) (lf 8855401042256591503444) (lf 1810645) (lf 1810645)) (node (lf 7986798647) (lf 747687701855387684) (lf 7986798647) (lf 7986798647))) (node (node (lf 303139) (lf 1008900885470511148) (lf 303139) (lf 303139)) (node (lf 175926223011896) (lf 8264925063722461151272) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906676933) (lf 1130494776941264932) (lf 15906676933) (lf 15906676933)) (node (lf 141303889133792) (lf 140753058463800) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 1135023665269669972) (lf 11611234443) (lf 11611234443)) (node (lf 129757137731724) (lf 8855247898978539700270) (lf 129757137731724) (lf 129757137731724)) (node (lf 16980484331) (lf 6125057697579801018376) (lf 16980484331) (lf 16980484331))) (node (node (lf 96217938927759) (lf 3195245) (lf 96217938927759) (lf 96217938927759)) (node (lf 92487031301390908245950482) (lf 7822230214356251344912) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 7822320307239519846454) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 17181032462) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 1116971880478695440) (lf 47830836371463) (lf 47830836371463)) (node (lf 66524816023605) (lf 8855220868584682405918) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401457348688) (lf 738675560167014408) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2039929) (lf 8781541981979301953572) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414894044026257412) (lf 1135002771930857507) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14295834821) (lf 1008898681950699560) (lf 14295834821) (lf 14295834821)) (node (lf 16040927463) (lf 1044926383417786406) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 130855172161606) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 135255500439656) (lf 1597573)) (node (lf 100617059377319) (lf 1008906383028650038) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503909063) (lf 783720897457799212) (lf 15503909063) (lf 15503909063)) (node (lf 108807456308923179341512744) (lf 1130531062973005892) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731907719) (lf 3260743) (lf 9731907719) (lf 9731907719)) (node (lf 12684992653) (lf 1135039058432458864) (lf 12684992653) (lf 12684992653)) (node (lf 62127843385361) (lf 8855392014166615818286) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995246) (lf 17180983304) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79724190736521) (lf 3219847) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 7896107262643771342864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 963886874261880896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641320629) (lf 7231862349700968775702) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237141) (lf 1134996726899245086) (lf 1237141) (lf 1237141)) (node (lf 1466539) (lf 1134993975837982750) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 16845471756) (lf 1876163) (lf 1876163)) (node (lf 2072701) (lf 1107976775717552166) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 117653516058659) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 8855256905078282829868) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 1130533262801600592) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 6715371526736136437776) (lf 11745419407) (lf 11745419407)) (node (lf 14027399313) (lf 963869282075672628) (lf 14027399313) (lf 14027399313)) (node (lf 1657386792662171728) (lf 1153030365653811212) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1543675923) (lf 92369916026920) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 9150666003643397701648) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728667) (lf 8265096218100487585864) (lf 1728667) (lf 1728667)) (node (lf 9150688575524852891828) (lf 108861718052886) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1288081172555022350) (lf 1080956277062172707) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8389107757) (lf 8855446048566051340318) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 1130537656821645332) (lf 7047258149) (lf 7047258149)) (node (lf 25636552814) (lf 1071965570347876408) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 7231862348606289805445) (lf 3359023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637749925) (lf 138546787147840) (lf 15637749925) (lf 15637749925)) (node (lf 1486246156182241290) (lf 9298113870836938735660) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1941613) (lf 140754334580840) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3195235) (lf 1171471) (lf 1171471)) (node (lf 16174653585) (lf 9297933711458680799248) (lf 16174653585) (lf 16174653585)) (node (lf 1744981) (lf 9150593965840568942644) (lf 1744981) (lf 1744981)) (node (lf 16175177937) (lf 9529917454) (lf 16175177937) (lf 16175177937))) (node (node (lf 10182981059645083369476) (lf 954852740864573456) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107989974220161190) (lf 7895981169550786134046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338135) (lf 9298167936022699835476) (lf 6510338135) (lf 6510338135)) (node (lf 136905775538359) (lf 8560036937906308562980) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1351843) (lf 1135001672419213347) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 7379508369780556333096) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 16845668388) (lf 15369543845) (lf 15369543845)) (node (lf 3195139) (lf 140753998102584) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 10134610055) (lf 10134610055)) (node (lf 15771984011) (lf 1080981571400237142) (lf 15771984011) (lf 15771984011)) (node (lf 14027382927) (lf 8264961095818015064110) (lf 14027382927) (lf 14027382927)) (node (lf 16175177957) (lf 1153011673687425032) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671480971) (lf 3285391) (lf 10671480971) (lf 10671480971)) (node (lf 12282388627) (lf 9297969740255699828752) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 9150485880549023481910) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056519836713138) (lf 91269397528596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777044238822162438) (lf 774706001822973982) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11511308765289750364200) (lf 7379508364282998194206) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 193520556818512) (lf 1130511267736879112) (lf 193520556818512) (lf 193520556818512)) (node (lf 66528306077753) (lf 8781587017975575740452) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99517413499013) (lf 98966985769012) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 7822320299542938452008) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 1130537658029604902) (lf 16577847527) (lf 16577847527)) (node (lf 3293449) (lf 8781695123058330501190) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 17181868148) (lf 1597575)) (node (lf 100617059360903) (lf 1080963973643788342) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 9297942734051098345516) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 1130538759554515012) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11342520453) (lf 3162443) (lf 11342520453) (lf 11342520453)) (node (lf 8707709974640019669132) (lf 6420178585559972954128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712329) (lf 9298122879135705120814) (lf 1712329) (lf 1712329)) (node (lf 132507192058031) (lf 6125057699778824273932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114908697059465) (lf 3441021) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 9298059812248247402512) (lf 134702322573461) (lf 134702322573461)) (node (lf 778333) (lf 1135023662652096576) (lf 778333) (lf 778333)) (node (lf 139104933028053) (lf 9076536757075279380502) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10067542152) (lf 783718705078321192) (lf 10067542152) (lf 10067542152)) (node (lf 2056363) (lf 8855337962174994251806) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 140747891376140) (lf 1892547) (lf 1892547)) (node (lf 1711436585126035516) (lf 1153030367398641702) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 123156241842240) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 963864884029161516) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 16846225512) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3020005387) (lf 3440987) (lf 3020005387) (lf 3020005387)) (node (lf 16040452239) (lf 8855193839290336739344) (lf 16040452239) (lf 16040452239)) (node (lf 132506252353737) (lf 1135006070465888308) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363565) (lf 1153055654421626892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 734173610343907344) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 6715371534432717832222) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389402717) (lf 9298122893429356281928) (lf 8389402717) (lf 8389402717)) (node (lf 8121147507) (lf 9076689879462610255894) (lf 8121147507) (lf 8121147507))) (node (node (lf 14966841503) (lf 783720896249823267) (lf 14966841503) (lf 14966841503)) (node (lf 16980091053) (lf 9298239963929923944478) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 1130512368188047382) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751857) (lf 1071971067906097208) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 1135017068199903304) (lf 1400875) (lf 1400875)) (node (lf 15906611409) (lf 8855446056262632734764) (lf 15906611409) (lf 15906611409)) (node (lf 68727060930605) (lf 1130538762775740532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603766799) (lf 3342691) (lf 25840603766799) (lf 25840603766799)) (node (lf 131953073684624) (lf 7895990169053459496976) (lf 131953073684624) (lf 131953073684624)) (node (lf 12544200348022960848916) (lf 9298276004821570879540) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17248952529) (lf 108861181181966) (lf 17248952529) (lf 17248952529))) (node (node (lf 14295408773) (lf 963859940119330832) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 9297933719155262193694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 9298167937122211463254) (lf 6376054815) (lf 6376054815)) (node (lf 135805995245751) (lf 936838887815708708) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 95668450885678) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 7379517376979811090472) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 140754334023716) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 129755526299716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 1080987063388209187) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845511) (lf 963865983540789294) (lf 16040845511) (lf 16040845511)) (node (lf 16175177901) (lf 8560036922513145774088) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222791) (lf 3457393) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 8264961079325340647440) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 8265105215404137693238) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727597867093) (lf 107762072190996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546503) (lf 86865915412510) (lf 10671546503) (lf 10671546503)) (node (lf 499755) (lf 9297969747952281223198) (lf 499755) (lf 499755)) (node (lf 15101305041) (lf 16845438984) (lf 15101305041) (lf 15101305041)) (node (lf 141303956300021) (lf 134151425392676) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8412490009117514285188) (lf 963869287243235380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 9150485872852442087464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 138001997414456) (lf 16577781927) (lf 16577781927)) (node (lf 3162383) (lf 1153055658313941062) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286727) (lf 3457297) (lf 17181573200) (lf 286727)) (node (lf 56628003282983) (lf 1116991674574110772) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 8855401018067335692328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139051561) (lf 138005084799032) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 40133315338247) (lf 3522881) (lf 40133315338247) (lf 40133315338247)) (node (lf 11068532865973856059404) (lf 1117015860944044099) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 122059750949006) (lf 7822320302841473335342) (lf 122059750949006) (lf 122059750949006)) (node (lf 9298240007368016167084) (lf 107761266884616) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44531361898509) (lf 3277173) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 954842291477413904) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 9298239977124063477814) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389332) (lf 8560226080294565445652) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429905047) (lf 963857187447791646) (lf 14429905047) (lf 14429905047)) (node (lf 1548459) (lf 9297978755151535980574) (lf 1548459) (lf 1548459)) (node (lf 942181) (lf 1130538755527983112) (lf 942181) (lf 942181)) (node (lf 140754200477940) (lf 1153052357497307172) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 1597587) (lf 3473695) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 109955995140131) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 8855247897879028072492) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608430249) (lf 1130533262130511942) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049777679) (lf 7822131135164449013776) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 9298276001523035996206) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 9076536751577721241612) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 1098977826827436180) (lf 9298113855443775946768) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810643) (lf 1080987063388209216) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 891795194289520662) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 156136825323532) (lf 954855490918711336) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362575917) (lf 8855392005370522796062) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 10403037198) (lf 1990851) (lf 1990851)) (node (lf 139104664527037) (lf 129753513033766) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 13221568645) (lf 13221568645)) (node (lf 11342766245) (lf 131948912074816) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035209) (lf 7822320301741961707564) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052578913616040) (lf 16846323828) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745468561) (lf 774698305040252944) (lf 11745468561) (lf 11745468561)) (node (lf 14430150867) (lf 9298059832039456702516) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363537) (lf 7305649321597894688782) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7748434236364146507923) (lf 810737552788455440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512781245968695318) (lf 9297915704756752678942) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15101305045) (lf 9298239987019668127816) (lf 15101305045) (lf 15101305045)) (node (lf 7986896983) (lf 129752439291926) (lf 7986896983) (lf 7986896983))) (node (node (lf 1843345) (lf 954870334929666092) (lf 1843345) (lf 1843345)) (node (lf 105015575691422) (lf 6715398561528040243240) (lf 105015575691422) (lf 105015575691422)) (node (lf 15638241477) (lf 140747891458070) (lf 15638241477) (lf 15638241477)) (node (lf 141304157634800) (lf 16509747256) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 2617434119) (lf 3408183) (lf 2617434119) (lf 2617434119)) (node (lf 7181033515) (lf 1008922877850550356) (lf 7181033515) (lf 7181033515)) (node (lf 129757137731780) (lf 9298276000423524368428) (lf 129757137731780) (lf 129757137731780)) (node (lf 139104396091627) (lf 6124994647185017716744) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961448981879765196806) (lf 3309929) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7717953587) (lf 6715425569931664982032) (lf 7717953587) (lf 7717953587)) (node (lf 134704470319253) (lf 1080963973643763766) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896947) (lf 127552879132686) (lf 7986896947) (lf 7986896947))) (node (node (lf 30238650327059) (lf 1080943082922598416) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023607) (lf 7822203200455068467230) (lf 66524816023607) (lf 66524816023607)) (node (lf 14967038111) (lf 698134917183275016) (lf 14967038111) (lf 14967038111)) (node (lf 9150697582724241866934) (lf 140748494667812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274414894044227608610) (lf 1008913530592428078) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940559313576148996) (lf 900812289283194920) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798663) (lf 1130517866820010022) (lf 7986798663) (lf 7986798663)) (node (lf 3449251) (lf 114362497499206) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 129757942218856) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 100060054945846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512007) (lf 9298239969427482083368) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 1130517868833275972) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9740205152082650513412) (lf 3293509) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12684992677) (lf 1135030264486920288) (lf 12684992677) (lf 12684992677)) (node (lf 1712209) (lf 9298059828740921819182) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 130851011411976) (lf 7584210991) (lf 7584210991))) (node (node (lf 1225023080250851340) (lf 3424633) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325255864341) (lf 1116971880478670864) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 1080973869248479296) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187076642734132) (lf 17181081620) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 118208171532423) (lf 1116979577059827742) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 1008893184392560670) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 1130484879725854732) (lf 1892581) (lf 1892581)) (node (lf 2072827) (lf 11140530214) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 116559171977280) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 7379517379178834346028) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 13959913552) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5033287691) (lf 3424597) (lf 5033287691) (lf 5033287691)) (node (lf 1360147563759845390) (lf 9150296708473952649232) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16174948497) (lf 8855256909476329340980) (lf 16174948497) (lf 16174948497)) (node (lf 62129722695761) (lf 140746884055052) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026940553) (lf 3506559) (lf 14026940553) (lf 14026940553)) (node (lf 31339772796967) (lf 8855446040869469945872) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056415) (lf 1135039055815114816) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 7305793441184017317910) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302559) (lf 1008898686447255592) (lf 1302559) (lf 1302559)) (node (lf 499765) (lf 8855401012569777553438) (lf 499765) (lf 499765)) (node (lf 7315726437) (lf 1130493676355878932) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513899808129212) (lf 13153894456) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 11074183301) (lf 11074183301)) (node (lf 15637749927) (lf 136347495456832) (lf 15637749927) (lf 15637749927)) (node (lf 1044945627757707400) (lf 8265096202707324796972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960523) (lf 2097403) (lf 7449960523) (lf 7449960523))) (node (node (lf 11611021453) (lf 3514795) (lf 11611021453) (lf 11611021453)) (node (lf 16174669969) (lf 8264916043329066860560) (lf 16174669969) (lf 16174669969)) (node (lf 14430134419) (lf 8265105214304626065460) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 7305658328797149446158) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3556941829) (lf 89619861864464) (lf 3556941829) (lf 3556941829)) (node (lf 135802505322663) (lf 774706001621647390) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353237) (lf 9298122900026426048596) (lf 16980353237) (lf 16980353237)) (node (lf 7986667575) (lf 7231871364596804927524) (lf 7986667575) (lf 7986667575))) (node (node (lf 319523) (lf 1008900880973979692) (lf 319523) (lf 319523)) (node (lf 21475369020) (lf 9297942731852075089960) (lf 21475369020) (lf 21475369020)) (node (lf 15906676901) (lf 90170355810340) (lf 15906676901) (lf 15906676901)) (node (lf 1157563659344281824) (lf 140753326932024) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 1008923975214694486) (lf 15772000427) (lf 15772000427)) (node (lf 129757137633420) (lf 819750793988456494) (lf 129757137633420) (lf 129757137633420)) (node (lf 139104127639725) (lf 738665109437841416) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671497359) (lf 3244397) (lf 10671497359) (lf 10671497359)) (node (lf 12282405043) (lf 7896017190651223769104) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 7896107283534492270646) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880275) (lf 82473304375316) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 1134996725959720976) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524279119913) (lf 9150368773764572102686) (lf 66524279119913) (lf 66524279119913)) (node (lf 1585320401457348688) (lf 747682759421771784) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393833) (lf 1153030367264423972) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99517413531813) (lf 1135002774548742190) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369576645) (lf 1080956277062369320) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 1130531060959739942) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 134153707094086) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 17181769832) (lf 1138823)) (node (lf 96218610196615) (lf 1008906378532118582) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430036103) (lf 7379481350381815316524) (lf 14430036103) (lf 14430036103)) (node (lf 108807751456828358694338600) (lf 1130533261996294212) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11342520455) (lf 3293511) (lf 11342520455) (lf 11342520455)) (node (lf 15906349229) (lf 1135043456478969976) (lf 15906349229) (lf 15906349229)) (node (lf 62128917192721) (lf 9150539919346505515054) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 1153049057083326472) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956877) (lf 3375485) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 8265042144118633463824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 1008922871206674496) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664576213) (lf 7305649325995941199894) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659209) (lf 1134993975838007326) (lf 10134659209) (lf 10134659209)) (node (lf 1466523) (lf 7822320294045380313118) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 1130533258238197772) (lf 1876131) (lf 1876131)) (node (lf 68727329366077) (lf 140748628885542) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 117658683621440) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 9297978762848117375020) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 1130537660848177232) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 765696608578928779) (lf 3490135) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 16040452263) (lf 756683906530738192) (lf 16040452263) (lf 16040452263)) (node (lf 16175079633) (lf 1008905279020466228) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662138960) (lf 114358605185036) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3422724115) (lf 116561319460899) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 9298239956233342550032) (lf 65424767508519) (lf 65424767508519)) (node (lf 1126021967398977690) (lf 9298113886230101524552) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 9298262528114529304756) (lf 8560181045397803286550) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546511) (lf 1080956280485314600) (lf 10671546511) (lf 10671546511)) (node (lf 1024061) (lf 9150593953745941037086) (lf 1024061) (lf 1024061)) (node (lf 7852630117) (lf 1130538756333289492) (lf 7852630117) (lf 7852630117)) (node (lf 25636552798) (lf 140750776483896) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 1105927) (lf 3408175) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 138551552344128) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832771269) (lf 8265105209906579554348) (lf 14832771269) (lf 14832771269)) (node (lf 68727060930667) (lf 1130537662727225452) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 17043571204107) (lf 3228003) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174620817) (lf 783705504295010320) (lf 16174620817) (lf 16174620817)) (node (lf 64327135158341) (lf 9298167918430513791028) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419314385) (lf 140747018272782) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147925139) (lf 954842291477438480) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974220161174) (lf 8264916051025648255006) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794719) (lf 9298276022413756923988) (lf 794719) (lf 794719)) (node (lf 136905775440087) (lf 9076545771971115532324) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1368227) (lf 1135001675037114412) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 8264952085320225423400) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1044925283906158628) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 1117010366271782998) (lf 1417261) (lf 1417261)) (node (lf 16040845521) (lf 9297978763947629002798) (lf 16040845521) (lf 16040845521)) (node (lf 132507057823917) (lf 747672308692598792) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 3342703) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 819734301314039824) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653250196) (lf 9298059833138968330294) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007157) (lf 9932570644) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 810737553727979550) (lf 10671546515) (lf 10671546515)) (node (lf 11511308769138242404392) (lf 8264952079822667284510) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 193520556802128) (lf 1130512367248523272) (lf 193520556802128) (lf 193520556802128)) (node (lf 1693419988264583272) (lf 127554355527716) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 125906229502117) (lf 98960543318068) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 7896107275837910876200) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 1130538757541249062) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 1153049061244076102) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 1153051262549065832) (lf 1204363)) (node (lf 127005875364007) (lf 1080971125167358006) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 810742495222071340) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 140754334285892) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13490004101) (lf 3195211) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 6641539514444890226704) (lf 1433647) (lf 1433647)) (node (lf 1843409) (lf 8855446057362144362542) (lf 1843409) (lf 1843409)) (node (lf 16175194287) (lf 738667308461096972) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187983) (lf 3473789) (lf 1187983) (lf 1187983)) (node (lf 134702322458773) (lf 7896161305839299887120) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 1008923970718318656) (lf 761939) (lf 761939)) (node (lf 139104933028021) (lf 747680005273993238) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302683) (lf 810740302842593320) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 9150485867354883948574) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 140754333827084) (lf 1892515) (lf 1892515)) (node (lf 14020088509751603462204) (lf 114360350015526) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 123151745310784) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 1008900880973955116) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063144) (lf 15838961772) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1140957189) (lf 3490139) (lf 1140957189) (lf 1140957189)) (node (lf 96218744414351) (lf 9297915697060171284496) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178546321) (lf 7896107282434980642868) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194349) (lf 6124994650483552600078) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 711647910458277904) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 756691603112132638) (lf 65424633258007) (lf 65424633258007)) (node (lf 794717) (lf 8855446071655795523656) (lf 794717) (lf 794717)) (node (lf 8121147495) (lf 1153030366324899862) (lf 8121147495) (lf 8121147495))) (node (node (lf 8191210140077751713934) (lf 783720904101576748) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138551150149804) (lf 9298275992726942973982) (lf 138551150149804) (lf 138551150149804)) (node (lf 7852564517) (lf 16845553686) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751841) (lf 140751447654456) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764803079) (lf 3326259) (lf 4764803079) (lf 4764803079)) (node (lf 3154485291) (lf 1135017070347386952) (lf 3154485291) (lf 3154485291)) (node (lf 14832771213) (lf 9150593961442522431532) (lf 14832771213) (lf 14832771213)) (node (lf 68726792429613) (lf 140753864188020) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25840603750411) (lf 3178857) (lf 25840603750411) (lf 25840603750411)) (node (lf 131953073651856) (lf 8264925050528321617936) (lf 131953073651856) (lf 131953073651856)) (node (lf 12544308438262509879316) (lf 900819985864589366) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445818464107210014928) (lf 8560181040999756775438) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295670933) (lf 963849490866397200) (lf 14295670933) (lf 14295670933)) (node (lf 35737953558581) (lf 6641611579735509680158) (lf 35737953558581) (lf 35737953558581)) (node (lf 778271) (lf 9298239994716249522262) (lf 778271) (lf 778271)) (node (lf 135805189939383) (lf 11006312484) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29140078370853) (lf 95662008434734) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 8264961092519480180776) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 91269867438118) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 130855037943876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 1080987066810892384) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966907023) (lf 1008901980485582894) (lf 14966907023) (lf 14966907023)) (node (lf 16980484325) (lf 1153012773199069192) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745353871) (lf 3482023) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579237) (lf 8855256889685120040976) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 8855401025763917086774) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 108861583835156) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282224791) (lf 900806791725080606) (lf 12282224791) (lf 12282224791)) (node (lf 417835) (lf 819741997895434270) (lf 417835) (lf 417835)) (node (lf 17248821469) (lf 1044920334828765192) (lf 17248821469) (lf 17248821469)) (node (lf 136905775554793) (lf 135250937036836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412526037914533249156) (lf 1008905279020367907) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 9298059825442386935848) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1269816) (lf 15503777959) (lf 15503777959)) (node (lf 3244303) (lf 127557308317776) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p38295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac17e830d06163c0c77d85d10dd6138c39a4ec38db6093c16f42bf80120214043805f02060ad423d81d7030e3fb485d40b5816a0afc08040098012042c02e8ec31f3d3b162a6846c9d8700247684da187be10ec2f8841a90df0bbc1aa41e59db214da02ac3ab079d00266d0835100aa00240858085010e01640ca8ee50bfe075c02b800700020ad42408225049e091c77081e520163dd47848fbd20121f762ed8ec483cb3b84081800700023b0c35381e51eba3eec2da85d90c3223843eb882f018207a20f2cee1000e00043ee8f071ee60c2c1ba886d0fae20bc06081e48fbb1a9c77085d90c3223943ee886f06ea3c141858f709dc33ee47ff877320093b0e00380011dc23d747dd85b50bb2185c47082dd0fae09dc7614ee1800e00047828f711ffe0c2c2da837503d63b06864886c9b430154085805900ae430c85540558bfe016402b847500aa368476090aa9d8720bc0f44ec187be015c0c3841b086a3b6a6d0c10300ae36842ff83df030e05fc85e841a9b4317fc02b81d7044e0b1402a81030012021c05c8059010636840608c2e80ab17fc1ef805700aa127420d40558172015c02a818721550156205818700a90ac647a886e80130cb40858085010e016c02e805f00b2015c003800100120ac47618f331d823cbc79082b503ae08a411085d70bfa17cc1238f3d1e6e3c5c79385b50ee6185c47087d7105e07a413f84591e713b0e196805b00ba016402b88371e463b0c855483780b6016441b42b18216017c79d8fe71e760ac402e805f1f353b7e1ee90b89db315f40e44ed387ba075402980289d8f131c29b42b19e7600241968085010e040c02f805900ae001c00081d7056208a411085d70bfa17cc85d8ed91dc63b7c1238ec71da616d43b9861711c21f5c41781e904fe3b8285dc1d700ae08a42fe81b7020211e4007801f032614442638fd70b3a163c85cc49d07f90ac679d82b09dc311647704f3b865a042c02e805900ae3cec8558f9f065a42e279dc05d02163cec7cf8ed180ba016476850b38a9a14da79dc10b00b2430c02c80b9020600242ff832d00ae020c6d083df1e76106a6d0c2b5032a0f7c25284351b4242cc0bb81c89e77060424f81c89d8b16d4185861703d63afe86488e0911f230c44740099d8a0cb4004810b00be3f9c085805d00ae42ac7cf40099d8a0cb4042808700b6017402f805721763afc79081d7045217f42fc85f31e7a3cec79b80091e4d3afe1968ec52176016c02e805900ae42ac23a8ebea1770214043810300ba017c02b90bb218a06dc080802108f63fb4866cf9d219716040e44fed80ae08a42fe85f31fd6431c7f650c9922a20ba863cfb31fe200263b98008a18b017c02c8edca177017402c8057217342ac768c4751da13b16196810b00b6017402f805921723b0c85d883788ea3b123f1c7e3106d42e685c810b00ba01647cf90c3856a3b9285cc1030172017402f8059217201541588ecf218606dc0e450c380ba017c2c08f9c8563017c02c82b51db901560ca83e300ba0164041805708ea3b441ef81d7056217fc113841b048e05ec02a90bf805202de0d180b6a17306541f180b900ba017c02c808300ae42fc0cf80ff02ee430c85c844ea1870f8c02e80590106015c1ef8ed12167075c15890b3016e091c02a8028a183040c0e442b385660ac41d050bf820642f625281c8a1773b0415a8f20a17342e47674ec39d860ad479150b9849e42ce0eb90b2a16f152424f8468a167089c2f985ff089d208685988208fdf20843f788c50ae542d62fe8226a167249c46250b182b2057401450af8a9a13c2856d09b0ae542ae0eb85ff0451427e33e909e80131764004480d91ea2032477c90b11dd42a6374872ea14f429c6b1867d18c1429e33c868518b942962a583bb21471e3c3d7488d922a2232850c5ff044d22ce49388b2a13f12cc235509d902e231a428c91b10a1426e81e88c6916f233c45b50998fce22d284bc88f118620d284ac55108dd424e31d8452a123218c48888188013002400085b307ce185c446891511c140be331858d205e23aa847c6ff07621e6a846c6510d0d422e47e86b4a113218c488891ca10f17bc31e46478b1e1d8a322c6450b1e191a842c7eb1241420e2fa8762a1031adc47ec925124e23e20b0c16107f213da3f4c7e911f9418e1d99062a0ff40c448b5077875e41da83ec35d072a0b0a83dc1d903b60e8283cc78f077a1a143d850778a8a1bfc3cd50758fd2201c087507390fe205e48d8816a0e3416c1e5506f87560e9c626506d90fe218648d8860a0d70f8429b5069898a140a833c0d103ea0a7281fd03f0d7141960a486f709e5418e2a2865d0f394186177905f84d60ee41d0505d8a8a06a282dd03d10fd41660f782dea0af0b941a350558a8a1e6a829c5d107f94146416904f922620e2826d02b07a1234e498888787961fb63f688868fa71f4c469858ca097411c3dc5049855a411e496885991fe216242ac92710a904f609e8028a08b131c279504383e2096a820c6b50f3a40fe47d903d9236246281dc3cf207306cc81bc87d206b249c4105033925e20a64678828a063249c492502f9226234a816c3cf20572494493887ca0530ea41e780c1204f22140d587eb8fd62072812c0c10356043c811c81712362012810c53f075206a22bbc559036115d62bb851d0ae9) (ReplayFast.packedGroup 6 0x7fa0fdc1d503f507f60ea81fc8443075c11046538f26194a3d6c78f0f591eae3c787aa8f531e3c3d4441b87be106a17dc1db05f5134e1f084d283f307540fc41bf833e06fa3d8c78f0f6141561db905486a301ec1a851558bf64552896c077225942ae03f90aaa0f3154483c518b82ee00a28c4c7cd0e3a1f2a7b9c7a30f9508462ef81cf1ee608428c3c5ff230b01c40eb824d056a08928c1c24d014d460606f8170a2ff1aa4308517d8aca122a8bdc047089145e616f905f05c141861e09060903b20741c088cf10ed210e43d8842a26b08d489a51778bea1d828bac651090943e611a90f8a16b08d43b980911ee73dcc30b435183ae0d4485a51739e7a18528b8c4e91125203e40788dea2df159428a516d8ad212128b5c4db22d3231c456c91b1159459e83983c8a2cb138c29b51639e0614dc0a184d2a2c30a64170515f858a034a8aec5690391456e09f8536a2b315443e550dfa21e1d82275c4eb21bd0fa61ea83e8a2af073c1085135839e177c89a510987760e82114c07b03ae0d4411450d18bba101245ec0f7005122d62808523116a244445e4f6d8bba44223fecf6d0ff91fde3fb90d10c2944ae286912a88ff11fc29b515587be01f4287841a91ab1a542c688f3122a2352409c0671025454e2a684f28ea309648a845e9846601742f487710ea10d362ab834ca2a31b14320514f861e1dc48a448ed922a23b28a6c04704b2452e09680a6a29308cc19b88390121451e48987fca28b1a5447bc84310f623da438c92710e20e0288fc5f1223d450e16980d2a2830ee4194513f8ac6160a89ec6e90ec144ee1dd8320a1430cd488c490d83ae42823a8c0910dc61d44486884289ef1d6c1ac44f589ea149c27b51398eb6145a1fec3dd07f944de2f7863e901f244c4075135866a0842899c29f0d2902460e78090a2631924331512f826a05d2896c2b503c9444e8898896a23f171c88f512b8a0e14da448c5650a6d0a567fb8295112144a62f18694a24f178c2025125886e1902486c87b1219448e48a88d50b19089e0eb8226a24317c421b90098b8e190a049c1cf00ba02462f49008800302440008092a23f10dc31e511d902e208a88dc6d90c7d44660e785eb0421445e15b81e4a22b01440ce48e991d2210a87cc3350eea0c3c41c90f8852b244c3f8808e851b0a5414683a0a227230c42050cda19a222a888c5f52106443e2d086a4a21b16bc30b510b8c2e44262028f3d9e4e237a28cc3df08723cf228bc5170a5a1462883c4c70a29440e8818174a0a70f74829400380b605d4001808ea20b00cc04748e990f623a4309417387ae101c0b9910386562252880c5e709fe101a87fd0e300be239c04787f591861fd21adc5fb00e6106a1acc359071a0d6a780c1cd1e0143e60e790f8a1fb073c19b823504223dcc30c483d907a1ffe48587fea1f7073c119820f1f6a023a87cc5df00ce0842409c1cf026a0cd41088175107e0cae47a8812864f0cac1c28326a1ef155c87ac7b721e740cc0d850f18aca102c28850a180fe4282877c1810ace1452876d0eb197a0ed460f50eb87560e941d38c2aa1d3075402581f88e73156476747338e72164c39950e7923e214e47f8852a1cb1bfc3808d1ca1c7177430b50e18baa080286fc4e50a6d437605880d2a1b71ba439850d98dd2174439850d787820d4a86ac5a90051434e2c785910d49412e82582aca1a321ec47450cf8b9a4232866c913112210120f4c1cd006e09fc0f450cb816204023b4c78f0f911d963b2859b0ed1431e0eb82298bfa08a2862c93110f30e044448878a1870d1c85ec92b10d3244443450bb8ec61d841a88512a173132437a4905922a2412805c1d904da00a2804c33704213fee00d85aa9fef17ac202c3d708093fd615d86a49f8f406c3ba8fc6920f23d44834fed85de0e827dec7711f813eee0eb85f90b553ed682787f09eeb158c243482f905e24543f94f73a09e237a452cf2711493db648987f0924b249449388aa9b6b381c1858db49ebb136c48e88af922222ba79ec04707f93cee2d587910dde14da79cc5ed0c7d3cde1c0887d124e21c248cc1cd212e07b23f2c9190fca3cce4638570921f0ea41e647e78fce243a797c3ab0f310f9e1ea83e69e4f244c4484f238a5611a2784c33717b93c1e0e681e89e071e447814f0587aa16cc21583e69e071bac29b4f01861616d401d81ea9df7073c0338335041e20e61ba8839122621aa772c72b0f593b8e0c08567037d3b3e76785709dc315341f684689db31c9c38b85aa8f671d043d94ed18ae63b3e1e78ec3919a233c44248378a7615b23eec78f0a9e1c743d847d78a06426441247af8aa21eba3eac4cf08ea144a274c00b0fae1f521a6c57306971ee415fd031118902d62e4824b0c8100262da81e8800f001c02d800900be3cd2043c6dd05bd0026003810b00b63d0441b80078216017c0048fe70012017402f8059000e3b3c08181b72199021627184e90a6d015e2b581c8800f00248628009010a021c081805f00ae06dc05a82bf056a040423d8479003e068c0ca819306a20d341a58e2300ae07940038ff11fd61dcc7d941e583ae17cc1278224800f040c00380010742079476190cb1db23b447fd8ff51eda3c043ee8fb49da33fc47fb8ed11f6d3b66123828f05b13b462f0878b000e00048638f6f0b6a185c47087d7105e)) (q (ReplayFast.packedGroup 6 0xb0482b518387860d5a8b9c4d10de2051a0b8c13502e144f6429884c9d4715c443a88c68c37186c1ff8ea300e2093485084889eff0bbc1904f7d8bfa08927bdc2f721713d4e13985aa81cf14b424540e581ce0014072461b9ef61db4751861b1ea63dac7af85ff0ee61dd47bf913d1ef93dee751824d00e2186c20e8f7122e63d4c7bd85b30bb21ab4308819b11c23bc4446803d1e09460629884869ef742847bd510b8bba16cc8854ff78ad206fa7a9cf6b087e3dda788c5ed0b861aec31f4ec98b8618fa751cec91ea6186c7518445087e10747b58ff71ed13a8e30d8f71083a06647a98f111d463d7c7508f189e23066420e80631d463d7c7bb8f191e2245ca8bbc5fb22793c4619a8f10a2e73dac21c8f689fef3fdc44c8843112a0cac2f583d700c6073c0cc819b1ebe3c647788335007a04d410991810fc145c62a587a8a26b205c81050cd87520f3c81587b8a16b019c89a50258dde45da78ec4050d5a45ca78dc6e90efa45da78bc8df1e2b3c9c7fb4f138a92119a788c5b311b23dfc2ef821122ae1db43ba904f1efa237c374910122ee1ab47bd494d8b621dd430b43e98b7a0fa2493c569078606fa3ecc7d901c5186e764861b129a3c440cd8927024a01041288f6b00ca0f5c7898ef11ebe3d4c09a81cf066a3fdc2f5889511320cac421817104260a9c06f8f7b0fc21d4401e85c71ed13c4e0cc8f189e233c440388927008204948c14f11929a186c0cc8f5f1e323d4c751833521fa3daa750c33521f9253603990ff124e04944a681c90ad2122a4a6c5630915186e7b8861b12993a66360863c8c373b2474c861a84a3094403880a68c373dc485a85c70c353a6649381250336119402081991ee201cc1ad8915123643fc20d80a706b23bc478c8f530bae08ac09a80610916158c7af833522ae20fc827832b11be3a640b88afd01ba125463a82cd1a013a662488f791efe3ddc2d787730c251ffe17a81468fb31ffc3ec4927924e3b224a9c54d08d1249e4a9914d124e3ef423449539ee20664493894d12a63a640308f6b1ed23ddc75080391e0a17748664e9d849a01c48504e999d323c6c78b8f150bba019401c90cd1e09254e7b88927129a0664039835b12363a740308f691eee3dfc7a989531ebd3a7678d8f131e2a3c7478885b300c623624a9c5b311b125368128073122a3da42158f76924f3b2449385c7229a186e3a884888c33186c2c28618924f066c493894d008e06647b88f6b231e080c038812d00ca0f5c0538e9d12a63c647bb8ea11de217740558135006a45c4202518f9ea601947fb889910863c647af91351eed458e03891829eaf02ac2744ea791be1842752c5cd08d93a8e7af8f77046a3d4a58ac4ed20a5249e03990ff091615a448d835b129a06647b88047025a029c58a81071d3a3a8c7528ea7124e3a7a47fc77311fd2c561ac8f57162a2be40b7874f1e3945360398914929b45340398097008e25342e383fd0a9a12242f686410d7611b28a7c19b09e545368a6894d9ee2253403990b4929b011c4a6914aa0fb0cac0054f65878241f24a6cf71216a3b247b88f650332106c1ad85d712993d960838ea0929b0934050822b03363bc44a681351e313d5e1ac8aa915421d3c7b2914f1ead25361ac8f531de23a84055803500c6458c4a68f1306823d928b1c063129a453e19a83371e3925360e7894d22ae45263ef8840a227170c35d86409d3b041c1268e9ca20316cc30a50ff8bee106a87ecff72226446287dc78d0dd21e2a86fc52d090d42ee196876a907b038c41e820ea16b3dac2128f76a1430adc82bc5f9044940967b5841f1ed13ef629284869dcb2034005492780c61dcc35688fe923717fc20d49158be2106a489c53f0ae124468359162921717f485d417380d205ca47fc5df21f923d602e90fa91bb10a487f48db8766409246cc5df2169235e2fa90de919f01748a447518bda1d422f4c3370bd1233602e914e91870f5c88048c180d6428245fc76f1f7922ee3648ff48013073400448b98f1e3b923d9c55b0f65021e099808682c315340b041e7839a079a0f6c1cd03d907ae0e681ea87d70f541f5488986be415a109c1cf0425101e1eb8406841f073c107440987ae1022415c8891055207e444881e90ef233c43b487b919e2332176c87b05d91f6e43d87da8fc321ec3f0485d918621723efc8c30fbd225e46188969003230c400489b91fe226a423c8ff108d201e47f880690c724444314875923621d2425c91b10952276493889c8277249c09d4865924e2192424c8f51091115648584549013242c40448a9921622a2439c91510e51fee48a87fa90bf244c42f47d192261f422c6c8dd0b19228e46d858c914323642c6489f91ae1632291c8c10a45227645c852290ef22fc29148759176148a22ac8a108a921ce44f845490bf227422a485d914611521c0c8770701213643a8380909721cc1c042ed90be0bb2424c85d05d909a642582689013212413447db909a09a209dc8090275002e3ed800a8fb31f6400547d18fa2002a3efc7df00151f863f0800aa31b1684343512780ca449a88cc06b22310d6e1ef835aa1c3075487050b98f2242e20f4c5bb03d13fde0358ff69dc7067c77147af8f1e1eba780c23b1e0102d62f980b4828f06840a346f58f221bd2112c1d70449088e0eb82228403075410041ff83aa) (q (ReplayFast.packedGroup 6 0x39a26b7cd6f1c7d048e6c68077024637a26b7c43f1af638ec11f8dfe9adb372c6b68d6f045a35ca6e9c1a31ba535fe6eb92e31afd373e06684689b97373c11c82331b95373e6ef822f1b9d375e9728ded045e375a972c237047a372a971cd6f046235b288bc6d10be64b426f4c1a3033e0ad40804dd38532034a14dc5cf053607f221fd2e51bfe4ba421f8dd300e2445a6e9c22b1bd208b49718dd2a5d308ac97485c30a6204b4053806d00e64bae3a8848ca5d308ac97592e91bfd4bae36885c30be6027c32052e9808a374c1168de8a5cf4b9c11d82351b954b9e6e782311bbd4b9671d822b25c6374c11d8dfea5c7011493152e18342068c2d185a500514b7e33e80d2a4c70a4c93152dd8b921b6c12a8640a22f14c48969117091904a609492db8082029a96cc1a10346075c03f8028a5af10dc74c52d58a62068c0cf8101057a12128ddc52b0346034c02684669b1b0ad403b90a11b1920f605c846c8bcb0a9c2f2883c9b4b157c0d94d918b5e08dc30a4d8d8a6235a42424d798a8a0edc3ce4d6980fe46ea3fbc4310b6a08f43fb4d6790a6220a085c10b1ace04140838d789acf359c0848d90821735a46c6810b1b494b4e0cf81c89dcb3b940aa4f118ca20e441cb85c31e223eec3aa8356a5a3170c32052cf9c2238ec2108e20a59b0f7c24252cb830e1d6c1ab52c98342068c1ee804700514b1e38886f4a3f3157c8fc52c5a2aa0672961c18703394b0671084231c214a1e0279286a57f1fcc0454001805a000295ec6511f754aee1fc84f0a1ab06840d185a721a94ae611c808ea56f08cc04752b58fc61632959c33717a14ac638e84f2923324641f348218ab220828a2d145041d22e62a783bb117119d60af819c8cd319a433a85aaa55f159c3ad81910a294ab63c98536a55712cc954c3f108a5063e0c5818f00514a9e1f68466a54b131c2785287863e4a1a951c3dd08cd4a8633986670b554a7e38c87290b554a762ab924f057e15c294dc67908dd4a6629f928aa2cb4594233509d8a7e4a2c84e8570a52f14fc945909d0ae54a560448112a527187c2088448904306cc144c8210ae10a16144837d05094a46818903524d206cc34480d509194a3e2b2848ca1ef131c2b2840b21e2144c39d816521ed4a36250848aa5170ecc06081aaa5130e9c92652878ba60802942c6370f154a0e2b2817b0a294a0603c841aa4ff49fc6628367195549fe1b6835f19e949f647d86b6a0d31d04834527b879649e681587b6a4ef215415452758bfa088a939c4cf028d49c620b8486836b157c3a781b4a4df01dc110526d84be0814155526b8d1e49a62af87b8a4cf0bfc438526590c60c5218dc3ad03be0dbc18d52638b9e07f2903c149240d443e2cd910e827f04fc930c6ef09a547ae3bc91eb0f6d06d60b787bb206606d292fc87124bb213c141525b8e3e0c8a92cc07b0441495e2e781fa90b720a442d5255840a0aa2929c37f0629494634787b4a49f155c8f2524d84be0a1a844c7052111492e20c8488a4931efc923c71f0f59491634487b8a48703ac05b524184061cec1ac523f843a435a33bc7df114519ae33b866b0b5548f62ad920ea4771bdc82a523987621c143cd523783de0bc41904925898a1d0426f89250f6d48d62ae874123be47ba908c3bd242148ce1b583caa46307bc190522f8d1e1ee2916c2ef064948ae2e683fca45321dc4905227a0e21e6a912c73b02ca0d62911c55f23c9488682d879ca43f42f43db521d82be13ca844c3b121121e6a90dc869104948462a59210a43317e41115217a0621ee290ac4cb028d484e40f88b0a4231f048fe520f8e821eda906c3b70a8a19543ce520b83de0c8a904c4c70a25481e37b8324a40b08141a2520382920c9a900c68f211547fe20b81850a2d47f633d90a2a117422c3dc51fb90b20aaa8f4c74f05ca47a28fcc7b723ef40cc0d951f59e061cd2844d089062d47ce494903d211d47c62a086fd0f3547be37e9054a3db41fc3cd51eb8fce24aa8f4d0c50f75479e3a787b6a3cb1d0c3db51e385ca21c28f0c1530359477e83f87b6916f22dc4974f2182ca39e639d83569cd317240fd4e679e4239a403580691ccd39a67908e7900ce39a2790c05b00ba017c79051dd8b92476e02281fca29b10fc8a651258b8e44928ecd1c7061a3b0209ec0750279475e2f5820ea2131cd439782ef22110006000808e8d871b0c32043e989b20fa28c7c077231d4756438884f050d474e43e83cea34717548d146ed8dda0bea8e8c2b106e946862ea80532341473e02785d3063e07fa8e6c13f09a5001e08f82de8003001c00051a380a60ff23fbc02d0bb2042c35687f70119464e15391929e3b176478e4b1580a22c52125c24b2345472e08b90dca38f0c348e351c98b8a1e0c31e51c78b7e07aa202c423080947162e083e6a3871b6c2208640a383057c19251bf85de0d5a760cec106e946f614f88f4a37717fc11251b98fa21fe63fc80c4a36f00f418581eaa36b019c19a9156a3671084034910aa3630bbc1e08356a35f149428a51ad82be41128d5c17b028d46a62e481fca34f131c44851a59e2a20b274cc5ed1d31468e2f985c92343089c11281ff20c207f28cfc5d503fd467636d8640a33717540fe41f9808a07e28ccc5650a21465e039843f014d46560238445014d464e2ef8237041d46462928484a31f) (ReplayFast.packedGroup 6 0x3f443da851d0d8a0d043cd8fcd0ede340aa09c65d04be0a0aa08c10305b941660a49058a81f4f0c82e540d83360c9aa05c3b907420c840fa900aa7b71c8c314878c936728649ed89b2a7af07dc3918326a0eb0eac02a887d10fe151442a8817207a481c15481a90f361e741c381490dee1954329832703e64f5a413d075104d502631b82d8a80f4d5462b5405a6aa2d5aa01d355183550069aa8c32a76b03ec9da53ff82de15749fec3c927f740dc0d853db90ca2154102836527b523c605c8ec48fb719343ed88f10cc54fe643f887d240e4fde1718870a7eb0dfc1518344917b30fc9a68d2681fb03f445e53f383420bc482f53f1a4164fbe19093ed8dee05249f5c545076e4f840d453e985520dfc1a440f9890211ec22440f381f203ca9f3c1f502b60c9a7a1cfa31e860cd47df53e583ba0c829f1c0dd26e14f868429054a7bf214c40d53dd896619f436f53c7a7ba4f1c60553dd86e20d9468153dba40a0dfc15453d9902e4172952c3ed25494f5e9d185ab04be279a9eac6d305394ede17783ab276d4f4e1e793d1a40e21fa9e7c07b04494f3602a825f24ef49dc43e53cb8a8a40a29e4c72f06494f1e1b38bdea78b4f040e453c3a0e60f3a9e0c17f25b14efe81b83cea77b0c9c8cd84f4a777194c2d553b9830207229dbc3cf10fe0ee490353b581ea00a29d9d23b0f114ec61779206a75f09741d05059a0b20c9a1cdc395070e0e6c7a953ad832a0c9a9d5c395070e0c8a079c0f300514ea60ab8028a74f0bcc37a53a586460c9402781fca74727344e885aa94ff29fc54185aaa7431e749cfd36b12454e7682d9314a7370bc4014539994320d944d953978772417c83d82f30b554bfe1da854525fe4d529cac0b9102e4c1a9c9c0ff039146ee29591bb08d93d4e83d8f53074146a602591a8a72341cc1e8538f9a2e05948838d1ea71b097414e538b85e60e829c4c0dd03654e1e2c9858f0ecd4e169a38328a707103c2255381874241ec13785aaa24f237c7939126a6ff238486481e6a6fb1bbc2d5537b80e208829bcc0b903ba0a72953c54d254d4dde26484eea6eb1274235537381724c1a9b8c55d03654dbe24e8ee0a6db1274236536b8fda0f3a9b4c3c307414d9e1378652a6cb0bbc986536389664a9a9b0c16f26bf15740d8535d87da4d6e0af84f4a6b321fc40b9354a6af1cec3c453558a8a4a2a9a9c2ef26a305fc1ab534f87da13d29a6d0630a8a4214945534b8b564cfc9a4c21f06a94d1e1ca829ca68b1be48915343829241729a0c1dd05094cfe3aa87590b554ce699c86dea67b215443e533b8d2e1a6c2d5518385de460a99cc5f50d2e16aa34ec40b0a2d1a6634c869d0b55468612491a08bcb018c2f24d918bbe364295bc05d256d3c762128f1ca2171084885517f8bb245fa971d1dd25c54b5e2e392d6880b017c2025283899e4a0a94dc5512535482e1dc920aa387171c8e1519380ba464a176c1d305d921260e9884884d3074413447db83a21f6a404c1d1101111561ec845490e70f64439485d87b2217242fc3d910bd4ca62af87b6a63f158c99453038ac64c0a985c3bb26154c1e1db9306a60b1524982412980e604a235ec5f50d79445e1279116a3af01ac8eb52398a8248e2892c5f122490fa601e83e8918701a44614fc79f8e1dbc3b98fc4a5b315a498f51dd87be4b628cdc0532335095e12b91dc923701fc48d50e180a6438299bd0352062157c3db81b10e76059428a5253a4a60a0299ac92326671fb402a5207876e151440b903d0352481c82a53318776057c3958324a65f085486b51e78ab6479a996c14903494cae3aa87590cd14ca624f848aa64f152497e5325874e0f22991c54325154c862af9035206206c419c87b6a63f0f1407f81bea63b17ec283841aa637155c2b853198e4a13ca752cea508d14c5e2d5879105e6417a6cac5551225364e6ca8d930a6d249e0c88926a607152498147d78fae06c219ed0310f6a0cf4438531586ca0f42772c0ab006a3b92989c57126230afc3db530f8a4a14b490ec72524394c360bf83c306a54c2e38f87aaa6130eac8f853078a8a06aa982c49f08d94c0e24f8582a60306ac97fc81f12461e7297ec4ab0b054bee03b90c6a5e74bcc24552f98d0a1eba3f7c7ef03654bde33e92f5894211b2979d0cb00f21212978c25f07920e0419782a8a4c701141299262a5df14dc22b848a88c7118c29b52ed806216d446e4129887a04a28bfc5af22fd4ba62fe8226a5cb45342b285c70a323b1e2a68ec6a5c7171c21b807f07fa2454968c54d234d468603885fd23414716470888d1add46de1f68452a15b0cd4108509780ea064a6e9ce3f0092374a6e5c03f1b9538867108e11083e38ba6efc5c11bbd3fee352848a9e23066428a4ddf807e377a734c03f238937b601f85c11e0d37a600e8ffa9bbf0f9c84b8f069baf1aec3524dcb911a47126b9c5c1236d35be2d983e68d7b194435e86a4887742b43ce429b893a121a0fdc04b0535048e71f8d6f024607ec21f8d6c83f7048c1159263009e35cc2e1829303f6498c6c6804b0da210ec2cc86870e3e3c8c24e86448877498c6c6804b0da24b4424e8f228247048c1158e430be6428415b801d00f63c4411141238a621a2411591170246372c21d848a9b9708ac09185310d1212326c6c05324c535ce21f822b07120e5c6b683250526)))) (q (q (ReplayFast.packedGroup 6 0xeec1d4947b28ee0c8419382e30e5648143a194331aa551de33d829128ed51ee6058743285b50b40d5547980c6040c16f80b90cf651cca3bc55120f21caca315469894e114aa27c5651235018e0319429289e018a853c725277903a68cd832680c7018c85380e928d2328aa3ac72502be0c9aa38d3231aa9519e3ef848f0062044a9f2c8152645460e060887d10fe21c440b885105c651449f2828081d3429c0318a8f1516040c1dc80e92306513e03183a9020634141e7887d2062479ca138d5ca3070ee48538063151e2a2c081918301d30bbc074518380c6328c1d4944f23062ee49df9418a89f0ea4a33518387520f3c0318d05289e328c85383a9151e2a2c43e887f2062205c8c18d63245e1a3c8f3851d0f6a35740d5873b030202e4a389283033a027404b93b50052402c05b5183875221fc40b8883108e3414a3a81ab0a863554392934f05a6460c6a18089181951d61699470a8e70ee49a38320a8e334146068365286a51c4a2e81051d0951c66828c0d286a0d94a32d37b1f2d513e0318ca3214e0ea43e583cf10fa21fc44190352062205c423941923ce51945dc8d5d27ae060433e819d0106460c392877d1aaa43bc28b85430a4e1464a27846ea3070c9c16981dd181a50d41b28240a14f018c1d481031aca429c63083cf10fa21fc8188817247a4a2c9918d5d0a3a35543db84c70e7643bc0e450a782061f240318d6525a60ea48538ca32306341417790611c160dc40e4943f1819460e1b38743079a21f4818923d26523574a128bb8a14f35941d483cf10fa21fc81a9031102e506491e8bb91aba159c0c090a70e761d0c8c18d04a14f09dc3db87b50a3a1a2434781ab1ac6429c05c84a10dbe121423582d322414d0606083a70776205c428855128a24d02a37c63508a151b69e181a8a8d71c7c83c41f38e4607cc193546998c2097c06083a9079e40a443f8543102e21446aa945105021c9485f5467a78651960a4815f0352150c6aa546388de4db48d1524b8d4600a407e924aa8c309cc3295289881612126b3d3251ace4a22a2fc40b0895517676b926f1f2d516e9e19322a8b31f341dd92f8a8af157481d5455809a034aa29c1f1064d51460a4815f035206942a180c1189d512e428881707763174a2580c10aa21cac0af9340a89f02e40d5544d98664c8c67c544b98ba4c8c6a8544598be4c8c12f94451aa551261dd8c1b01824c8c0d28c9302921cac9a0c7b1064e19549a05445a88a21c2a23c72b269d51161719330a8871f3497c54418e321ca4a1e543f842a4c329dbc103276d50f60e4819f02fe4c341e183a106ae17f41378de9044950ee0ad8320a8730eeca1bc6790f5d50d66068205194550ce2a181aaa8634c1c33e942f894223c2a16c51d0f6d50ae39d8786a853040c9e25427a84a0722a02c63b0f194fe69a68d008827102c24442a1830a104c28b406380c60a841d593f905de0f3c1e0887d10fe40d48188817278250142af9421a6523c840d8464d8ad21a7c32654078a4e11ba9fcc0630542040c0e483ab079e21fc40b887d206250048f39425280d4e6698681c8a17f0774193480181aa4a323edc87f079d193607f928c84d3076c9cd40e9a68650840e4406382060a849e282a1058a1e543ed87cb0542040c0e483ab079e21fc1dc92070756509c0d783cf10fe40f491d93e71106211c40b826b077209dc14f81db05e215149fc93070f3a193405c80bb0caa0a7413481dd100203a49cc80ff00c503a605c80f325b205f485f40639dae041407480630481509e1e283cf10fa40c45ef91e7180a03fc771542583024b623edc2a10d4e0a7c3ed54238a4a11b29dbd2d320c10a8615094110542040c1d583cf10fe416681e923b102e416482e5075a76a3b8a150c2a1276e41d2a01c20305524f3606a8ff6a0eb0eac1e7887f102e500c1d583cf10fa40d4a0c887f102e50141d583cf10fa40c417783c3261a05fc10181d706ae1cec2fe87b70f6a154c2ad8689037e035403b93cd044a315c3ae9074a76f4edc1505421833e0f0c0bf8357267e507e3c9826f07414d0e1dc81f70e460c8a150c2a107560f3c43f88172686500aa0ec56525194d0e15083ab079e21fc40b887d206a4d0ca0294198abe4e2219ec33d05554d0ea0c82a107560f3c43f881728024d0c1d583cf10fe40f491d887d2062479c40b832726aa315c0c0941b84a60672a0cc2a12317040c16c4f2d922e248c99088869cf70eac9df49b38c6a1e22150d0c1054226ca50cc17d231526ce35387db87561f6a150c05510fe205c1d5934300aa21fc81e8817136603541dc83ab05a648ec192838d0ad23fdc9fc9307251a12840cc82a1020e041490c8e7a93671a9c1d589b30fb70f3c2a283b904ee21fc9fc8817207a4c1c82a879d015a16dc3ed49b38756015443f8817268601544418847100e21fc81e887d20620ee408189b305a648ec9f38325064e076c1c682f103ba50647968cfd19e228645ef855b01121ee40888689091e50562b494149e5b479c60282051e5950667718181033a505e03680a69e5b34e46028365011209024d9c05510fe40f443e903107720b4c796863524761e349f383250f12076c178873b0f6a1edc34485530dba26cca0ad3b509153cb602a83ab0f2a1f249e38ed7036e49bc7968f97282a0a8c9fc541590fe40f443e90310f72) (ReplayFast.packedGroup 6 0x8a603d838f0096290451e838d2686526ca4480b9260e206c4039339091e129c1148112a96f4d0c1dc819b06420c940fa829105261c5439294b5947a2904a4d94af094e4ce4364866b296710342445339a6721e2aa57c3fd094211aaa4dc6c50c3a19aa9b2c77d06494c5e26687530e2a4e9a335c66b277505de29781be80f743040cf804b02ee0b145f69317056a0b2451e8a4107721f2c9b282ef043e4184a0f852f0f2206fc2d5819900f6526a9b2c2c5121a0ad415b8569091943ce2af90f324d14c5e86094af29664d940258ce5033e05dc1628bed0592040c98b8d2906d21d0c7058fd522f217d41798762a62f012c0bb8a3d1482067c96c86a10d4606549eb9316a96705dc13594b181fe0b0aa57c177295b0b243e554ab9a061d0467e54a985de0d4a980c3b70a8a4c023cfc9230f3d4d4648b903123cd01de03b82ef044a17f49a854a7a76a3fdaa52d1e71a3d528e292848c83ef1b5c360848880f70ee40fb407780ee01eaa50c72f06450a6e205829aa93f102ca4e4e979d2e39faa4ec565090907de0fb85c50645526e7058e55047e362aa4cc6890911525e1028f96a92b17bc3b1547f892a182435b540b89a614da9eac55d23ce05bc87952fb8b2618fa937d3b505e20e8291dc6f70f1108a60448d0c82ef4304114817705de05fc937930c82ef08a482c804b04522fb463f8ce502060b7ca058176a0eb05240ce417780965224102927d033e28f452083b920ea07d4145923b0dba1b24a0a82f102ae05dc97d523b9f2e39fc044823f1a1a18d47d55075a92215a451e8a41077241d41908157032a056ca3f5075947a29041dc839505e24f5405c9307102a207c818892323ce48ec68f93e720e952467cb8e7f04723d62a05c04b0452040c16f83b9292207d41458a3d1482502aa48c04b147a29041dc819b06420e5433e94730082502e0cf819903363fdc9da82f125f7051c29983a0a4fb34a43e483691f2d49be1ab85fd044a01dc7fb5059844249bc03dc07b1fed08a608181c920b2093c02582d31a4e31fc52081ef0772067c3e5868f04520bbc10c821b0642507c0ab86a51cb6502a114c04b0f9652240818ce5045249f43c58d28a4fb31fca478d26845308a497d8ff6a0b343049b2804b05a6349c63f81ef2912040ca488d290d1e4164041825b0c06420631d927ca0b30b4c3e5804b1a4e31fc34794911a5233940f794890206420412c878b20b21cec49487b4a103096c7428e7f0c0618ec19b8d0d0f6a125484054938c76096aa48c04b18fe33941698d272912040ca47d479125241661db9058a4fb34341db9059092a49f2a46c8070221522e06a91f8a913012c695540b87720e84a05815b2015521e0388f7ca90b01c41135465a8ca3a12a40c817034d51ee3479419206649a2a2cd41f0b564cfc10d8354a89b156c917544b8eb606441ab5427a432509a753c7490e9a1f4c753544984ce1a441555445a1be144aa1ad2752156088403d8516a84f42ac93784889d2f39d41188e96a76f0524a3d53418a9a4112998c87f00a9462ea1a8d04a3070eac3cd406390fa0f42025d3b70752018c02583cf10fe205c43e903123160eec3c7810328a24cc417783c1064a1c7c38c87290f9a1ebc969866d074209748c18c5f274648f410f8c57030e435a998d3b70752018c0258551079e21fc40b945110fa40c481a918b07761e3c998871f26821ec41928c330cfe19b41cb82f323ce4e8c62b91a70d461054a128565091a521c06a8da4a6634edc1d4804b00c60f3c43f881710fa40c48c587cd11725134a4091e70182509c62b518b8aa20ea41e7918b10fa21fc81a9031102e2144a2582ef26625124a0c868f290e1ed473cc17f078639e28c5c3a9079e21fca2583cf10fe214440b887d206240d4a24945128321a3c91787b50a3a156c39d90291866315c5ab87430302511438f83270f12095c0ce404b80c64edc025918aa84f040ca13404b87520eec2a894370cf21ec43de872b079e21f443f9031102e51641e082ef07760f3c43f881710fa40c433c85510f621cac025932f042a05fc1aa94870e764ca2025c3bb05de0f3c43f881728a20c8433c85510f621ca439581fd0096518aa2cd44d28b24a2c62f874326521934a43518ba76e0ea41e780630776154433c87b10e56462ca4282ef0aa221fc428881710fa40d41dd945128920c84a0c948702fe4c34124819ca90f2d5c9918ba4a90b0eec33c85510f621cac37b94370f7a0ea41e788810fce21fc428881710fa5134a24944506ce1d0c3bc518ba3164ede9db946b00c5520e33d87bd261520063448800a90306aca2cc5431aa614742a187b70e8633e241ec4a110794ede9db945900c551fe9da81bea8fb21fca20c817035150f60ca92d8a76f0b241698063276e50f417783bb0f1e040ca209078a8f702e40d2543d85a64f1c0af814907a221f443f9031102e0ea4a1e947b0e861edc28e81a8a8f750b467c543d9aa650b62a181a8a76f018c3c7942d276e018c1dd942d05de0c840f783250e521c643c781032879510e88e9418a85b50b403183bb0592510aa16c063285a0b4ca2c54798e864942a3bd3f50f6950b6a3c93c700c6040c1e8887f102e0b7ca1683a90356150c83c872b19f150b69e383d110fe205c43e903128ee32843a183a9285951de9e383d110fe205c43e88652062)) (q (ReplayFast.packedGroup 6 0x1c3c2c3870a80ef0e9c141404ba9ea0eec3c788e300ee040c0e4819f078a012c83d8c3f14820304a8c943f19ca05dc28193ad28a64ebc17880f31dc6347c3e68077009630fc1d980c129ea0eec8f38929102e2144a289323064e345c0ee87dd0caa0a129d6d4f50e3e1f32281c1030096238c0e49519287e01dc6728c3f018229041e294f507761e3c0cf907b1172345c991881b10a6140c3d694530f564ebc292865505e20a1407981dd275a06fa281c077009630fca7a88b91a2e4c8c40a88b311c61c7c69492d9284a05942818d1eaa3301dc08182e102ef040c0e494f50776238ca8c82ef02ed54660258077187e53d44718ce52a321b4ca878d172646205481891e7284a347aa8cd43929e9545e1dd8f930f6154560288320aa270c940278322a87715449b683fd212907c60f8943aaa23157c0d8550f87761cac2a787b0aa1b01048b1550b8a9a11baa84d031244505ce0b982c2aa0f35649a68c5685671a7c9464177833e0f040bf930d056a05dc159441188221142901c6f7240553d60258d2b00ee30fc47194f5218154162e485c5064d540e40a9354aa03466c23554458aca5112a7fc3ed215d53f646987b8a9f709c405b46b38fd21aca873d0e70f3147de934855f23ed53e619087d703f953de2e78686a9eb4d343268d26a9e71d3c3dd5059a0b21ee2a78c6a10d4616aaa77c4c70a9a0fb427754ed8b321a1aa75d321102953a60c681890051539e2f98788a87f0bbca1f433f8abe4ca419f81b0a7171e449c554e597863f5460654e38d124a32a70c741247a1314a6fc8b70a0153762678536a9b740aca67c3a7079d530e1018352a983127448d544b8786512aa10c92328421fb41e78ce4a96b40ac8f35421922e248c81887ed23ce0f3c68f53a58abe40d481894208faf0c842e983248a371cec28d41b983722442176c2ed0b191a5e250848b0d2e1f5a9b4c2ef26d13e4e19185cf2749238e47183bb296a530ca6083b30182097ca6793f71f2553662a886790f614ebe9d78f92a9af40c499454d58aa21ec2a69d3df050d0cf642a833ca8a7056ca2954d1832252a2471c04b11c519de32a820b89423b12104c20b041219daa67c3b3102a213c0d290bfa17e0a027c9c3b306460c940ee81491f2551de818886528ee21c2a66c25f0501532ea2692d118ad3e4e7c981a4a17f052485f54c988da531e23394c5809a4372471d4b500ee34ac63f8c3f076a4d54060825f102a206c429828103ba0c9c0ad815727ee0c8c1c18a3d1482040c47154bf8c6a1e32a5ad4b5297e530406083b30e561c7c1dd804b18fe345c991881b10a6493432a87cd0f5d530e0258c7ea97f52d43958077297e530406083b30e521c6439582fd0096290451e8d1726464bc406a80dd171e15a49f045038e8613142ad8502a98301dc0258c3ea97f31fc60d8c9328b70ea4a2d54bda196003486e52f184be205440d88170fd62154438880710a621fc15682a903a6043414382810d261a4402e822f0b7600c40f5882d209e455c17592f1147e1f4aa38d35528e152de82d9054a96b1bdc03b804b1a563f5461f5409a8121b7a824c68f209248baa4dc68f055951be2a68466a887182435c54338a3a1ee29fcc56925194f9e2b38191037d4f8699d928ca0bf17ec3b150598fd624ba7ead3e126a93e4e9ef82809f174fe4619479f903e1e7a78fd44326a93bce253946e9cfb172c2e286de9cef03046304e6d9cee39b411d8e7c8faf1284245869b0b5619a42e88466845314cc29484f080f715743eb407780f60ee497c822900ee0b4c3e648e3a97a072218ec3a9286505ce486848c810f23bc471407780f61e3c081804b296e021c17781c9033e4c3482f8076810f01ec02594b717da021c02582c900f6040c0e4907900f61e3c0cf905f05e6349c672871f1a520da43058d2919ca1f343a18fd5292a3f32043c04b00f652dc51e8a410772040c16f867b03924b4c0b993e70f561b24043949b05e250520b9c04b00f61cac68b87290e32040c16f9483296e0724969949b072a0c740d78ce517da34a41b48c7f040a28f4520874320b252d47ca8ef31f2619ac3b285fb0bde053434984f903023e2c7c88f1f0c1e05caa4dc04b00f628f4520878f2936056c0ab94bd832a529aa5bc10303920f0c1e2810305be19ec1dc81c9037606f4a5b87ab0d92021c24554b782060b7ca4187191a522fb4672836918fe081408182df039206ec0de8743251a52d690c90831f2952be2b4906aa47f060c91f549b87720e841458320a91f17e435254898be618fa87ac73b02ca43d297dc5ef25f61d8a114d46b00f701ec11483c521814fc6486819d25d3145c03892e8a5df1a24934422980f60e34a4483b9045207bc9f8422982060b7c114807b21820f0c0dd81bd24324a3293ec74123f142060a489b3876e4172114c04b18fe01eca44810304520b4c693947b171e0f0c67289b3291e34a24d9c22903de040c025948900f60ee41c6832105a631fc693819b04b6180c34790808453012c63f807b071e0e3408182df17da43041e181bb037a3394102927d296e19f403d838d26860e4c1c8838f00960ee411493e706460c94148815f295e52d4253863508a626cc2cd85a10dde1e3445d92ee845301ec1c69343071e012c38a949b045252ee36e94b98d92122aa4dc7250e2a0ee414e81f52969) (q (ReplayFast.packedGroup 6 0x541aa8dc17f29cb040c96c82dca3d31a3c2ad91e8a96f205440d887110a651c2a56c103247a333c25092f5298e249aa38c37f05fe0a02104c0bf02960822861c74f2186479aa32c14b029e1f82933c10303920a3c606854517864a2c40b887f1036214c40a80c100962f5c1d78bed27822f3412f83c924ce0a02a2ec5c903fd42e617b87132171508605c8ee0a7e340d46d253d986b213dc39d8d5d0ab61eea9d9c75b030e13dc6b48516a73b19542354ef98dee1e1a76bc1871d5f159488342978cfa082a147c04b1df20e141c183a307120e2c1478bd7181a2f7c5f683bf06be0a3414b83c910fe205c9ac8c011d5e0b2476b4eaf8a9a040c97a82de84131bec3818208851f3be41d1804b02063abc0e493ad051e341469583c910fa40c494ad1e7284a3572147cef900960efc9d68eaf07464a546568ce505920a3c1e8887f102e40f482e905506221f2c7b352959df23abc08181c900964eb41df82c9252a3b5e3e5804b077e0a3c08181c907463d9c76b905d06224154a1294209daf207c4918ed720a94a5602594e4868b01140ce434386860d140b2873b0e9e347c2b390ef220e1e1c3c586eb0b8a1cda8f9c4c70a9a417483290549d5f3be41c5838907460e0c1c2804b02064eb41df8eaf19ae34ac1e4887f102e0b7c146829726b2082c6aa518b8ad2441a757cef900960efc9d6810303920e8c75782df052e0a3c36c91f3231633941e4887f102e40f482e905506223d7a8c5c04b275a0b9497b87c923164a541e4887d10fe219481e92050e764eca8f9c04b23e632b28c5cc7f192652dc1e486f710fa21fc818881723ce417464d854d02924112757cef900960efc9d683a3051e462c7578ce5079221fc40b903d271f41747b3937986224152757cef907460e0c02583bf23160a3c1c58389070a0a349d68eaf1ece4e3c1029378a71f51740829464a6f331fca5b83c906224f6443f518b80964eb46568c6b040a4e7277cc04b1df22f5c6068bdf07620b942a28bed06be0f2497b887d10fe30044388817207a09749aa93070f3a2f0c05c918aa6b30ebc2a181530351462e32a94709df3040c0e4918b1df252b4a9152f78a8a054c84452838dfe3f528c5cef90096040c0e493ad033e4bdc66b8d05231634ac17283a9079a21f48188865068a1cec16f86d90d921f248f388711aba09742b4928d250650d40dd87890dda37841d052f780964eb408181c91df20b7c16c86d326b232b467283b1079a21f443f8817207a4174983923920aa0c2405c8cf910e2542c12e92f6a6b3040c16f86d90da60b6402593ad23e60ec41729379252a0f3443e887f10ca40f4902873b27661f2294ac205076215a4a8d82e50762205440f903110ca51dc49191e706861cec91c938ea3e7012c9d68cb718d60eac1e6820510fa21fc818881720ba05248f38ccf03024fc47c7506d8a8a47cc9114ef980964a545eb8c0d17be2fb41af8ef9121e4d645e14ef980964a545eb8bdf181a547c5f6835f20da3be2a8fd29500962f5c5ef82e5181a0ec4081951f17da0d7c1e4887d10fe21c440b825d20ba4c1c0a980b918020b7c33e9471aa164bde14e83f907ee07fa94ad06d0096040c97b81c9275a548469583a9079221fc4418817100e54946308e7728e206940a4934f1a864a5424a864d1ac5549602593ad19ae3b5c7e955218206072497b95212a471934170552180964eb408181c925ee41b477c8fd31dae32b277cc1030392012c7e994e51daf03fc96c8ed7033206547428ef9020a0c4475782911ecd539665b83ab079221f481894aba84a479c6675401809630949a68cd2a5ef41b402593ad25ee335c6518d051a560b941d483c910fa2194902873b0e861e1c6b252f780964eb408194ab195a33941d883c910fe205ca00905d260e054c05c8cf90a9a4bdc16f54ab82060b6402593ad02060b7c9bc820500964eb47cb93ad044608842f9858f001a07fc7b39465047a3f329cec04b196e0eac1e4887f28ba519440b8105260d4de60258c6b18fe0b941d883c910fa21fc438881704ba4174983867d02a602e414e8c932a16467e029919ea27b44f414052659032218c1895251a4a23402929c817207a41741879054a43705bc2ae8347243606c2836c6f726f253949bc86f7009641b46568c331a0a50041d881df0182206c40c885310c64eb4929506d80964de437b93ad24ca335c6308d2b05ca077c1d68315879241b418a526580964eb437b94ab07620b949328c3f273a4152a55c04b295549960ef926526a9547e0258bd717862f346068bdf2a3b0b9412f9497876a20749aa5265a4ca20629bcc6f70096040c0e49379292e2f5c5f68c0d17be53d61d8835f275d525e02593ad078a09ac0cf8e0b07421bb40a0c14125b14de637b804b02060b7ca4b8bd717da30345ef83b106be0f24172887d10fe21c440b886104ba4c1c18a867d26f1525e02594f50dee525aa8cc0b908d5525e02593ad2a32012c9d694ab0762525ca5b551ba60e417405c81530416345aa8cd18b1f2d525ea4b93af19c953d693a82230be6166c2c7878b0e6152de9d78c7ea95732dca28c3ab275f52dc1e453ada75a32b41b58ce4a75b0d841b28cb691c7424418b47218e4216aa3cfc0b90a8a0edc3cf93068e1f0f841ee84ee8e171c7c2a895168b0f52ac3a1874f1ab5140ea6b887c82ef) (ReplayFast.packedGroup 6 0x53246698ccf075240b4a2654c9874a0f3c43e887f2062205c9ac94c92997462483c54c99aa251346a5545987861e3c0cf83bd20f6012c65b8a41075e1a1483c87dd0dee1c4438d8d1728b24d640a982e3072a0bd440c886306320774a64829ca83703640f293d9877a4be2976c17f1fed43f61db90fc917b035445e4087810e198a87ec9291262221e92988869fa31d6c3c54fb7a4a621fa0f2c0d905a61f2c025817f03ca328c6358c7f075e0f3c43f8817207a494ca0d41e582fe036416983c30096079466b8cb719a60154347887d1fee40c442a80d5289a0abc667820309ed079606c82d30f963edc7e883c3075e079469593d923a50796347817f0786494c49487b50e763fdc1ac80fb03ca1e2a7e8cd631a4e3efe92993309f6f05fc06c82d30f960f0c196876d29961a3c7e88ff701f6120423d8fb71f7e125487e8f9703ca091c1268fcd1ece4bb474254cb9ac6349c1d7805510fe205c81e941ba0ba41540a4831128363d9a471c15311c542560cf878f0ad2154429b906b20f21a1426584e3299242528b2c67d094215348b254c981a2032ca7494a6a983163c35254b585ea0d5a184c917102a0ebc82e830920a94f6642a90311ac6222434793e7032203549ec88bd84060aba444cd63289a35721a3c74328ed03661a380d9117a222486054ad86da0f32444cc3f009630949e08c332a0e2222a55c6790f5122260258c25075e1e3c1e4887d10fe219440b9359189e067c96c92d102ca315c3a78888868f040c1a381c8a94b0d7c1b38cd4a79b0f5c8a4466186da340a1a3c34707664f341e7887d206203640258661295632b2330d3cd068e03641e2856925b203fca128165076603641e7887f102e4a2c28f94670cc10d1e9e6804b196e03641e2819f117a1e3c2a8856925b203fc0b28537284a130ca338346a7c340d48188da524d203549f0548b814a06724f3c27d10e127462a889e690cf52d41e74661876603641a3866104ba0b0c34483cf10fa21fc818881728664a2a1a3c0c107660a7c51d8a3f19ca347c172874f0ab6219c1a3834913a2097413082c30d121eec494892b102e42640d285050296053c8a449d181822742433c86710d2546c495825d27c21eeaa33c2b7091a530424554498e3a1e1aa00c1650e761a247b253cd82064f340e453e18d120b0a9e6d3c101b14ce63a0948aa5e309ec8624d5ba5a2356a374c6e90ec5036606c90c093cf19fc38d87a893a352dca8f484d8be216aa06cc8bd01b2279c61f804b184a0ebc1e7804b184a27344e8878f020621fc40b93590aa2313c33c884c9acf18e48db484d833e21324f3c0d9183630fc0cf88bd0f1e31740258c25075e0f3c43e887f2062205ca659359189d16ee1e7887d10fe40c440b82eba45e14740d542e98aa219e497a42ad8aa219e4a6440db891e1954a0440d9a82222f406c8bcd18fe012c635878f01b60db41af8ca118ea1ef431b82e919264c8c0bf83c3279a0ab2174c71d0f190ab6060881b100e043c247863713ce278c3de878d0f161c6c388875925424ce206dc04b18d603041d9932510fa21fc4418865102e546c4039323034a0dfc649814901b631d4156819d033e020c04b80a5021a044c06a848f0ad24b4424390ff25190ab60b28181068e1d3c64d40db8786500206cd411117a0ab40258cb7140627fc12f80c10766040c6b394a5195a0d9c66a87bd27c2205440d92f110aa21c4403885301b2036c19782eb05d20a0414382ab289216ec32a86890d26228ca339408a94b012c65b80c107660f0c0bf94a5279a4bc2a52c3b3009615449f08cd50cf20f3c81594aca7c31ef402593230aa2332433c91d58e3a1ea26b3c04b14022814060819f0f1e040c9928d6710fe195440b855126463324426c56909424bd4233853707f20fdc26490dd27c10ab6156825f0cc3546c1c0c87f299d0ab612f94110d4e067c45e879507020ab46724381aa3624a41d9878f05ca0e043f593231a2e4b44a5242ad84be546c42b880501820ecc19683c302fe3fdc06a82ad055204343498691040601748ab930d10760b8c476884d23aa214c14081e30cc15496020819caa370304a8d5521808201240ce551f81820ecc18081a4aa3b40c4917513d902a205c818887f079e349c347944d067a21c468f8ce505c6512a180c30b060244f2a5bc3ad296d546e1d9881710a2212c0d29295860a0a0245ec8bd2181499e81b9360a29301ac8a491d69cef1bdc82248bda4ce22f473b8c61252a34ac1d9804b19ae546c68282e506be4c9443e887104be0b34651551b9a560ecc1e783c3076621fc4418817100e06940a4940182fe067404193cd02194a5645e8c611ac634aca67887d10fe40c440b928b0a3a48bc65193c1252a341245ed267280222f2a4bc25f0552212c10182e32619500e2b38191220d50061db804b280232dc61293c326a95006a009403292e541e619835f187d525e1db9355102e21fc1e7864d19ca547463f5403a802541c43f83b707a2500ca4b864d18fd525e1db825f0792525c1728ce4a4a70edc9295401a802541e1db8545102e40f49aa930726b21e746278677817219daa72c2f5265d500643f82cd2801500e1e78c3ea8030edc1e78c3f18fe4d5440a885502fe0f0c12f949705c6500c9864f8b857a0b7245ed4012a36539445e8f8b02ca0604172835f2186))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c0fa926eaadf055c9da556d8ba21cbaab5c3b9009a01449c25569875206aaab3c15702b603f2ab2c2f102ae051aab1c3a70756275aab0c53d23054e6e83d939b0741557e2cd858f0e5d52860ea81db2941557603a806d0339556e37b939f87564e7c8c154a18b52165ca505559a6120eac838555780aa533c5ae555591a21fb41e855538366554681a8062a7931f5c9e4554f90f615d2aa6cc15076a3212390c019001a058a389c7130e41552e06784a31d8955262458537099253c2839d073299d234e469923caa3b169c2ca8734a49b547492651d58a9e4752920c55f206a40c442a81b10f760aac0b29240a8274d8466746b38d6624b29efd19b24ae43a6874846aa0bb504c9ef905caa3b54744275547894611a2932c15324ca4d62aa2c70111c5215e347855f05ca532412f89291046215aa96d07f0f39215e42b87bb2a5a0aaaaa1c2e529914eb60c1821d06b142362e1908c9993174c39841e59992079466b4cc98dfe332284bd541212d2f7e9d68bdf17ae0d7c5f643438686335aaa0c01f003204029bed06b26fa14daa9fc36b06de34a2902c6810e361eaa85ec74f041242f490251e1875e150c8f055358a9e13baa72c17929c952de46991e6a45348e42629228860305bc861428fa96e0c040d640d98206072406c93d92a69036606c828f2782040c06c82deaa7b1bdc471553b9812077c62e5539a4ae43a4870950a99931bf466455378e8248f449587e70eed54d606c810305c154ce17288e281b308ac06c553190fa533aa97c565266d54b61a081b0aa570e941d38c24aa530e549f0552783224b62a8fcc6b06be31d2a8dc3a5079d53ce3a994f2aa0f1d4c2668510a9e71d5c3344f3b8bf63ceaa64c25f075a212aa00c0d5280143d61e082150abe4cbc87a8354a98721444258307050553068468651298152967818736a8c70ef41d0545988f611b2a15d25310454de69bc905ca837174439a48e3875e238a884c5d12211238e4719358a7cf008400d8100a5f31d143bc50ef86fe0b8ca6182a8980b05fc1ac48bd917a0d620f2c7011aa9036687781e5180a2fb406c83bd00962f5c1d782c9079e21fc40b935925f241e48c48c00980b040c0e490ef181a07940258bd704ca30041d78bed21fa4f045ef835f23ce0f24602887f102e40f48f9538d8e86140a330c661196e52946564661a71a5294330538d9a520d8c67252b585ee0d52928c525091545961328d16a27b134437a50ef83ca0b1406c4d5b89a2051a681cebf0c25206631d91b686330e94a56431587520f3a104c55b29e5079686080d90096067c0f28bd7135e2f345f683a906320c5440c8208862b03641de83a9179a012c5eb8d0317be0d7c1e4887d10fe205c9ac92f90f7a0c52681c3a9135e012c5eb80d910330f0c1e7887f102e4d6484a8c0086332fb41d4804b17ae30342a290fd04ca0154600887f102e40f4983879d0a9a02e432a831925ea3014a268c0884130ef43c783a5041231d4650835f0e860f2443e887f2062205c3db93590aa64be483c8c9322ca1f32104c3a50f1e0f3c2a8887d10fe205c81883a526b208241b6923d068e206467c434785ca0d1a40cd1a719f908266818d5323ce356a0f2c1e5041220643e64e7788161142104c0d927b20822444c78f0a9e131c23f851284130794025820918d6328463f8ca310c70ea483b905b29590826104804b07520f3c43e887f2062205c81e886319ae335482a905d247a47bc37b8149199e4d04664486384120ea41e7887f102e40f406c935905a6218c6a990771aa9218e10483a9079e21fc444887d206240f40cf8e0b10c522261b692531ac9218e431907725a22222431cd61289a356a104c04b196e34a469583af20ee099448b89211a2e40c43f5923d20ba347c0a484c70a9a13cc27890d921dd079606c804b03ca08246358c7518fe0ea41af83cd10fa21fc8188817207a479c9ac8c9b1926153418c8ca30b771c7483c4319a0ba41540a48e768413079406c82090632218c3de94c90f7a0ef43c7819f00960ea41e7887d227a334c656868f0b764b443428551067a02e412e9463053944f61d483cf10fe205c43e9359062b0ea41de868520f21f7437b8cf91aa20c5417285bb03ba21c405c938c90c71f2c40cc2d301b10c6606c93d906310c56172835f06291d3640b9358863308240f280d905a60c621a1c35f1a090c6602583a9079e21f443f9031207a0c6466b8cd320aa1a3c37b942b0f690c661d483cf10fe40f443e903106320d7c7e443199a0a494482a873b1df108260f280d9009632dc672820906861ef4693868f077a0b941d78a3f147609dc34290790fba1bdc68b93590a86054c40a8819227a40c443188af04ce48bc3da83190a421d343a484e10b824ad46f6434385a61f2a132d359210a48e2104d3d905a6012c6728d270d1e08248f3922f0f6a347c2a9873b030243bc3c58787220e13343188736841334ac0258cb705ca0ebc51f8a3b125224ac40b903d1096494c434930720ba4154132826704120d0a99ed07326b107961e181e50f1e067c06c83bd20f6012c99e8c6b18fe0ea41e7887f102e4d6484a8c92a67b07941e180d90096506c3de94592992159c9f381910eb613dc06a91070406541c66983a90d1e0f3c99e82aeaa0f0e941e7887d10fe215440b82af0d1e4d646a854c98096) (ReplayFast.packedGroup 6 0xeaca07512da0422fbe40b933087cb156c93c8054871318c431485c90c5e1dfc3c0873b13a257c45f783270292579c1c48bfb1a1e0d94679875b2bea34ea1c4c7810b8e3f941f295e717de1e043bf862f0b9218a431885ef281a1d6c17783232be60c8c1c583892b2e3fcc896841f200e04c48bc540d9f0244b41168c07a90a3ea21f2cc0707ca579c3bf85c90f0218bc3148631281a3a5421195e517c257e67f99155121a3d2c19a8fa8abcb1db4196901d23b23e02a06c77f0b9250345f74c078f021dfc2e486290b8618c44e895f117de579caf283ab064e052439d9475180615141b28cfb0eb60bbc6a693430ab6314460390190f6e09fc494881703595796a3a8d1897df1e043bf86290b8e18c44e895f117de32e45ec95e52bce13d40a4873b06ca32bc3ad8cd12beb156c3db8929102e26caaf3c7811f915796314863117de2f643c0862f0b92170c2e395f51f92332c7f28f812bca13641168e951e1e3ea402195e722c557d63c0877f20392fbe3c0877f0b92171cafc8bef09ea066c8964bef97de1e04603830d1f91301e2e48f8097df18c43148bef0f022744af8873b2bea0d7c5f0875b180e156c8ef9054abf31e043bf86290c622744af895f92bf6300aafcc7810efe18a44e895f12bf23464afdc705203957e63c095f786d63f22afac7810efe3f4aa9dd53b19a557ce1c1838522aa246c1a955f18f0218a42e185c70c6234bc6078fc906d60d9466d8d0705de4d0caf182e0abdf155c2b955ed8ac24822af5c52d0b0557a60cd84f4a5b7005c96d5081a10213d2988c5572621528e2a684eea25b3f24af48f80844f17243c08fc91f0208e41168e951f5218c42f78071044e1d6c8a685c70b8618bc8968e9d227a528c23755e984723a52af3d13d026211aaaf2cf8104723f22af1c133025611aaaf0c73b2ad505ce1c383830c6218bc23a847102e60b0c3ad891aabbf151c8225385877207bc9c255dd87564c6cab588c711a240f43f691830ee20f32aedc2ef238148861d5865d2442533aaecc71f2b3d575e33c95d58f7a4752ae9c623089157461d2836d11a5573e33686528e4f19fc39387b0a18b097c862922eaaeb0ebc0d453bba7761222a23c15f288d54361d49574a40b0ef4902513d824e543207bc0f729f50be617c913ca8c31a84a3055cd80623dc2948c55f252124962ad8924887714f421d55bb875256ea1a5c557069615c2ae5d58d1eaa5726743842b1d19571e1918b15064157161da879aab870ecc0d542698d9209a289cc187227157061fe8466a90324a40a49480a14f057c85355bd87060d5a134c269023e09a436984af24a256f2abac3b32ae956fe0a481a6ab7b04ac97a55bba2ce06aaaa8d5511b4946ae0ab91aaab2b171caca53138ab24c4aadccc6f27aa31f2adbc91b091156d6297848aab67159428955b18a5a1232ad7c07d0835005e00b800d01a556b62ff85aa84d309a402b55ab985a4f5461e512783b6449a9ddd17d0835449e1ca82f3277509d613a86528cd7449c8bf426f8b5609bc33555a9ab1a563aad3c5572b31563e743958f1d1956962c7841a84d309a42b494baab470ecc0d455a18a7e476aacfc3bb0f614c469888572ab3b0ea489ac3cf226a21faacdc5570f6d56661d48ed0a5db0f0c9765597871a0e0c1915219a43208941e1818d1fed562e1d9957f8aae3b42aaad5550ae909a6364826900ad55d61db8c4484d355d4134557d885e3f629b4c19f26d1236e29f88daa2bb468c148846a84d315ac0e4915d0f7a562c1dc856b033e15a407f80fb094219f424292cd0a7e1b641698d692afe55f4009852904d2119a8aed58b077245742b587c90cf612842a894d9281611b43949595809a0ff2ac9c0b92ad15636ac68fdb08463faaac8d58d1d0e563e2108e88ab1b10a42178fd6ab171b6436e80570ad203fc96682d92af655fa8d5c4cf235556268d18326855b12841565587830e52a2ac2c5c50b920c8a9c9c5c707f945768ae8639094e4e4c22855838a7a14ec68e521f8e861d3c6914349a43e0d2281bc1b3206e533a9c9d15d059a18e49c955818aae3b3a9c9c3df0ad64e4c855825b03aa0724abfd56f2ae14e4e0e482ef2ae24c340eb956ea557426c3cd51db87523b3a8aec4a723b615ac8ae8484a4df0eec94f87b0a3b74e4c1648d6907724aac93787bd0a7e1b6403c83df094e15ac2298269839203d4ab8826902ae55bc76983231cda1bdc8ed52aba55649ba9c9c56b27260b62937c6d90da6103403c83df094e15ac937556b8aae4c4a937c1c90f921da40cf81bb01fe03d41dd907b05b255bc937956b273609a4137929f065155ae1dd907b08a60eec026956b053a09bc94f557d839206ecab8907b2add502e2a8846685e30bc4a0552ab8c6a4aaaa05c39905e6502aabdc1d503ae096aabcd361146d476e4dd939f1345033606680288b9f173c8ed51ab85e246aa007c00f001a0402abbc327064a0ee40fe538187724e02abac15f2ae155ce0a49020a04f409c1e753a980924ea27aacfe71ffe10a47454f4d80e6011405342898ab20a240d84e81808a505a739c5550ae1019e03390ac9cdb39cc7a68e81046208f47364f4d9ce608fc11a8e6c9d0339bc11b8f4c9ce739cc740822d047239b2740cf91045e3a02739cf611eaa08cc7395571836e0672ab7c15b2add49be0cf83b920f6)) (q (ReplayFast.packedGroup 6 0x2b4090c24f1f5102b63c080ad02421d4412c803682431e043bf901d024232fc01b4121abce1e0420e91551e960cd401b822b02521db418685bf02420ff426a837510da21ac482904f02e5048601591d8815b0f7409485ef0f02116c0568475027604841c9838b0f220e743c98dad08e616ac72d81d503ae116414e8ddd1bf60b0c72c827f054e26fa090c13b015a10748aa80370456579c3bf85ef0f021db40908e5f1b8e05dc9718df9041e09646c4420f866a00b48ec92dd1bb505de02880470339048620e80ad02ee4b8c0904177815a4b9420e9155222904ee22d80370f0204ec1278eaa8277116c3c095e7083a02b48aa8e9b1b3a1dfc75e8d9f006e08ac3b68203066a0484015805323b23aa2090c47122aa04a43bf85ef07fa116422b84eb208a368400d84731bbd02b601b82590f021dfcaf3803708b608ac80e88391d7600b40568ded107502b641c878108b63aec016876d0efe04a4af380370456093c80e8121015a0cb48ec8cbe824300b47d4805d203a10741fe91a31f02471c8ec8835066a1fd40458103020a048414f91d71fe504867a58eed036e003a056c8390f02116c75d876d0efe579c01b822b049e3ea422b901d0bde13540908149005a01740e7841d25ba3e0418685bf238e47644168833065e0cd4158890706f205dc38683ab0b161b941e7887d02761f4405688708243135401687810efe407401b822b2bce1db48228f0f061e04842c285890e1a24243f18d328243017411591b5041e0a7c016822b1e9638e4045810502423bb271cc02d04561fcc6f6d0c91a67471c65fc2551f0120e63c08e94824304840db9096844f20e488c40378f0200dc1138051008e17bc8e1841d258a1d4674a8ff3084e401a286d491046608b473a4227806e004c00a81290bde10743208781044e095c128914d0ea6143499d826f091616ac08d86d128c20b62128c2511fe5089e09485ef083a467201bc1290bde10743208781006e089c36d82579d2a3f942169006844f1db43c085ef0efe04a4af38037044e107432083fd0a9a3a5480e8e4f1fe64b8c8aa8fa91e9608cc19a86d104ae123c23689191f021b8601891d884af04a41fe854d0bde1904af3877f0f021db48e186d11fd238e4806846d22aa4b8c48c8f431f4657347b8823323b1089e20e86411d2a109c250900683cf3a542118fe4806f04a42f78781006e079c11382519fca107c80341e78f02079c7f98125232d079e3c08ff3232e04a401b81190bde107432084af229a143494686bb08d500de09485ef083a19043bf83fd0a9a1d440f3825104ae00dc8a6819b2089095e33e954a806f1e043bf8ffd025217bc320825107fa0f74af382571bda00dc1168f9d00e234ca01bc30d0b7e3ad401b84d50eda471c41989070e1a1b84a3a899f178219a413f8ff884a304a41fe85ef0c82579c3bf87810eda465c12891951f3a3ff475a806f1e7e0cd465f82571bda00dc11691d8997f15342f7867d238611b20f3c7510f02079c48c8dec83cf10743a88cbf08ca579c3bf87810eda3adc13b80cf232e09448ca8f9d1ffa3fe403785b7061a3cfc0f383351d813ade20e812525b539a64d089a306be267a65fd5e70f02049c65f4ded9bba376c9728f6e997f465c1288f9d045a24647b74751883a32fc094845b07fe1d440939417091132fe20e812907fa15342f78641044e32fa6efc54d22a64114296853309924df43298395071e0d4c3b54d33859e3df265fc6d108d9301e12a838892330a448cd4389852246a2113c44704b246720b9c70d0b1246d2094c173025a18c40b982270b8e170c31482df05c2465c094804108d5089e11387811fe5089e3c08fc90f021dfc0b9812d203a1e042e486290c62089c0b983890bde171c7f2841f123220b4827876d1f0200fc16f829f23b2475c1968c06923305cc11385c30b92246409881271ee240040f48eb692331e042e486290b8e18c41138fe505c209dc6f68f8082e7171c3c08fe50f023a543c0862f07123f2411386310b921dfc01984230eda3e0480e91d9065a57e2094c26b0c62170c2e4812908e605cc14e41ed807e07b2445c491200d0e2631787810712222c4e88d1291170e24318862f0f02222c4e88bfe91171e043bf862f0b92170c1c486312bee32fc9858fc917fe0d94445873b0eb6246265fc9d1198d246698583271a7a0524a3a855b075234dc3db8543288224a2445ccf7261632aa1c4c3890c62171c2e186290b9218bc2d6877f0bde1e0480c9081197e222c5ea891906ca32aa445ccbf0f0217bc3bf862f0b9218a42e185c70c620e2480c9081075616b439d8d3306d63ec47e98fcf1ece0f5437d8657039a48cc734887d111640c43e9868d0f6934ce5ee835f1f623f3c7b3865d1bbd32fe3ad83890f0217bc3bf862f0b9218a42e185c70c624064840873b1a660f9465f4d338c5e1d6c3c085ef0efe172431485c30b8e18c41c4901921021cec93c84f507ca34cc2a08705273d420639d8cb127524eac5c493291252205c81e9239210234229d5c17f25b2070416f53a997ce32c466f83611f9140662cb85950b265034a42832702924eac39d8545076e406432e8c3907720a7405c80cb019e06b49d482df102a40c43b5818526524b645c4548585de4d0c61c865d203124667d88fcf1ece197401f8918a81b0c9c93cc14922f3) (q (ReplayFast.packedGroup 6 0x1b1c215842f083a35f40008f4d026238c23fad4650b191b1e71e802f83aa172401746198d8e38b22c2c7930f220f7cad64001848e0002287c7910bfa1d8222bc79120bd0fa621083e8834f16bc2d88e5708b238da001c81f034d0006000800284231604718402f8f261e441ef884c800333cc017822b11ba000402f910b08521774108850f0c310846214805f1ed9000646e802f1c02000411581d508ae378c706805d0bbe0844049904f11be16142188e0f08e6386465f8e17011f1b5404745858bbe23fc287d10d0d4e023c70b42119c1a1e4470e82950a1e17ec8aa85ad0ed61074196821088af08ac46e842f0b6616143fa88e708ae37aa2c2c22b0b0a37aa46ec02f1c021e443c7876d0eea391c2e9872f19920c7c114458580ba161214ac793073e14bc2948e1d1c1a08061ef8f3a805f38041008cf3005e0a54461c7751c8d0a56700820119e600bc214822b1bd6239401688c30b5e16c472b8295256d230e01688dc805f00bc27688c291cb23942d785b11b32119472b48e5845608046798deb08523c5c22b402f805e37aa14ac7f5011e239c3538618805f10a402f822b052a00bc6d948c388520ffc37285d70baa180c129822b0f221e3c8d1872f0e6e1144259876d03de0c7c22d8459096a180446188f5053e0b72461cdf1107316bc46e4601805a00bc6c742018dca175c2ea83dd04a638041158793073e14bc1c98529073207541008d711aee073c79d85f706aa361c6c28773066e31c46c58601011e28746c185af0c9232fc47091230e8e105467f46018dca175c129822b05a61b4c8708d8305fa32fc8e888e4840308043008e27011e1b4c7164601840238042ea83dd0f260e7c297852903aa3cec7208293011e438436982fd107237ec4678e60840308ac70082011c461b9429785d503aa0f742948793073e3cec2d785d71c9637ac3b988e901250806353808f07c634cc3548e4080033804000800280571e3c467876d1caa1b743e3400384aa38f2000c003005637ac100808f0d121dcc2ed8cf30e7608ac02e80931082413c3fa88df197e233c17e80010b0a385a000c08f04aa08ac372860121c20a446cb802d0002022c21881051c6a184e23a8daa84031dcc2ed8cf304561a9c16982010c32184c218842f0b5e0dd44618e0f0dba387a461c8c321c10dd66f38de308b237c2100c77311be2394473904f05621fd40498db900b60ce41ba858505fa43846f1402b800633cc115802b040237cc3648dfa8403080402e88ff085e35aa461c2fd119d00ae100808f118616bc0158df091871dcc2ed861311be413c4618431012626fc6f948c39bd6017446c42018ee6176c353808f005637c46dc8df30b5e1abc02d89bf0c2e237c4738f270fea230c2c28200937f10bc21482018fc63792047c7930f1e26fa015c05d0122413c46f88410fea1dcc2ed88cf05fa35d446c808f000244342d6802b04020a4c1488d969aeb017404888410fea16146b5c4291a651f8e2fb86e50fc534ce7118e131c8a17dc3724cf384a635f2638c7930f1e1a9c3548d83137f0a4ca7b437788e63612001c25507320e4c1a982530456000c6be8deb06ee17ec7254585885e44121bbc05d07be1e4c3c881d50dca16ac2d685d306ee38f44df85850ed526fe6e28e5d0eea42b22c2c05d0f2214bc29985150ec61db48568dbe86ef38f42178e12800709541cc839306a6094c11583770dca21b47338791137e000c6c08d711b0e35d419a87630b661db41084003937e000c2c249bf8f2237046e28dbd1b76162c3b5876309f21db42038f3d08e1000e19a8003118242d471240038f2220fc420832b0fea000c04784f900661dac70e45858f2237bc6f28df71bc61d8c2d980330eda23721bbcdeb0bae094c733825504560ddc2fa8e531b0e37147158429216a210482787f511be0004047894d1b3600bc72e8291250e36da1bbc5d704a6399c12a839907260d4c115860106ee0cd46b58dc11b7a10a42c287651eda26fa2c2c52f0a66144a1bbc52f0a66144c11585d722ae413c46f883f0562163c12a82530f261e3c3b2876d1c460ddc14f82c5059a1a1c63885851b0236146c18cbf8b5e1aa43094c718bae094c1158c711b0244346c14c718b1e175c47a8c7106e90dde3b2876d0456175c8ab904f11be21043fa883f05620cac2c7825504a626fc1bb86a705a6242465f458584a608ac21483750b0a0bf48704cbf84a608ac30c8d8106ea023c638c2fd005608024dfcd6b1b8210a44a68dc90efa370a1bbc377083a3a821bbc7650eda1e3c4df8c711b0a3944214800306ee0f9467b4c718d1e242467949bf98e2242671e84291af924163a78e091bee0cd46e2486d9afa388c2118e1290d7384c2158e309073382c3b98e608fc711cc70747519c461084709470d8ee63802372c7930f2207541ee85d50b55162e2ee85df1bc9162672084591c6116167128e1508463602275ceb308423ac2124c071008a092405344718b66108487144578bbe185a1bcc53d2bb9095e29d931a841f1a3c1a641e78ab23b420b9c3b50cba10ea09dc3bb0a964922090c88510f6244a056c367079100de3c080ad024200da094c1e71fe502b63b687810efe579c01b80ad025208ac20e85ef1fca4074803825903ce3a547f9803322aa3d2c19a91d925ba3e02094c48f04b2095a056c0370f02) (ReplayFast.packedGroup 6 0xdde1bb857507120f744638817207a4c1c6bc80b90caa4dd2303c54d0e1d181640b89b302924e141dc920713520bbc5199315142118067098e1120d51756254840487d312c41f4437786ee0e222d9c0a50c7d0fa62a483e886ef123c1ee83df0b66112c05183e90a92174c132837714cd174e4b2804b140915ee2bd857f20d516ce24783dd0aae11c422088c688e315142b844058146112a1c4c3df07122964202848f08e224a41f491910d12155c3dc4405871229642ba88d10fda1012238c48f088f0f74220c817207a4c1c6bc80b9273910f68428d78886b205c81e89b309b241521c4c54907d216042a483e91c9a393c1c4440580aa28aa1f4c3dd254611a432a83e781724c021c4c57920d50dde1ee83e10a9a13bca3784690dee19543cf4351806e18f2045c1050115016e02d803125710ac639595da852b0ed432e853d0f3908ce3ba8bda84531dd48ec404f809e302c6b0860d1a81013e0278c090c122fe2027c60b0c1e34fa000c001009d089e0258aba80030004015c5811c9d000611380010056467c11487251c9e1e3c36e87c484530004015919f044e38048e7879107161e3c1cc91a32792110c220843508b611643b68d7d1c7a388c7208601047e20e2113c02b044e014c2ea8ede844f0004015919f07160e648e041fb8e1a392a0d3c3b7032f41c46bc408f8a261d92027c1a7005700ac24781fa805f0ad4ada402b809e07ec047802b005e38940cb8d80805f00042e4802f1aee111c1138131045238a2015c08f03f6013c14a8e25009e1274015800125ba37f41c983990bde17cc71582331bc90a56363808f809e0a540478e0d0fc63862047c29503f6023c158804f1c450ac60cb8376811f0a540fd804f056238a4047804f1c52020c301802b000237f411f844f0c322fea047c033011e16bc027802b0f261a9c1b98de50b1601746fe88d91c5617d48de86a485630a540fd84731c890a560fd83510562176404786a91afa0e2444683e7011e16bc027802b03aa380411f861511be413c1f48e1b0ba6161414a80931bc50fa601580331add0f9e0fd808f06a21aa42ec82b11afa0e2432480011c021bdc2d786030f1e08fc3ba83e7181e304436e878c87cf1bdc299852909de393c36e89b907cd0e262ec86a90c9216bc015800111c223cc30a8d91047e37848998d6886a30ac4047804f1c1a35dc01985d90d5200ac6fe823f238a4402158c04f032e388a114c0450d12000429794170919065e0008196811f023c7204197887a04bc7a6404f83f600ac000804f04520ac47098e011c961dd40cb823f046a35f46f585fd011e3a748c28e411c8a19ac6d441979c021dd472585dd129a238446f888d209e3c9c1f483891b6635f40cb8deb06a246cc6df43e7936a4d146014197a16a065a1b9c6cb06e50e262ee84048453013c7258e470ba608a43be8e4e809f013c36e8e4e809f384c158804f07123912119c35504663c221c4c5b300560004700870d07ce11c446f8f270c0a37ac8c783888c0b01ac46c43e7846a0dcc6f54197832e36fa1c4c02b21a201946d443738f260adca47404f811e0ac43868e130b66179c39d804f07ae00ac72086a90c9245fc46f83731c8e1e243718a910fa50dce01582b10e1a39048bf88e1111a384c2d98001239e36cc01e83e68563013c71e40938466024a114c0010f221e3c8e782290e5d089e2f686c2809f07ec0008529011e0e24237402b844e00ac20e804f234621b20fdc0010a5211a40fd8466809f0dcc1588001009e057ca2e45898c0a388a1b9c2b1083a00042c4864507120dca302cd7d084e38c21b9c0010a520dcc8cd84690d9e11ba2c4c227005600042c4919f10d91626294853326310dce294867d0db611b2158c2b1044e00ac4848e248563089c0158d7d0852388a113c02b00020114113945d233e0ac43a88e24856300ac0008227233e0114a2e82b1084238f2158c7511c29089e2c4806d0a5e007401587930f22075411382b11c4a172430285aa85631624037802b1b7a01c46f2806d1b46025417e80010a5e0e4c1cc858b1c0206fc11a833506a62ad459e80dd1df62f1c24686090d3e2f82113c58905fa0e4c036852f00de06fc03880010f1e0e643038e0106a637ac6df8335046a42d41138be5167a20fc3b982b126520dcc99989308c0f38f42c4806d0056107429785c925d518162f6848c8b130004022841d014e04bc2c445ad839e4f322c4c41d00020114053802b0a5214cc043919b233e468c06782d5243a11b4322865506eb388c71e84250b11021e7098e23083e38c2015c41d000214a40158d7d1e9a498c098812708d900ae426802f010e385401581a7800214a46c6891908d900ae043802f109a385429783df03aa14a43c9839f0baa3cec72985851bde00048cf82fd00563812043c84d0862069c1ba8087047e08dc70981d50baa16146f043759c261c3429783df03aa14a43c9839f0baa3cec725408780020754709919b0baa1b9413b85850bae17dc0438e450dca175c0008375197e363472043758002466c13b88e111be23b4827919306ea1924354866286eb00041ba8d8d1c690dd622c8612810f0dd46f986490d52021c65f41a7909a0f7c20e8793073e14bc29481d50b5a181c2d786050b0a3cec1ba8e1300020e4c1cc919f2346069c39283551c02392c19b8be2909b)))) (q (q (ReplayFast.packedGroup 6 0x747ed8039201e16e4002811d06a20f7c967824b025208ac20e859d07a600542d385e30c92405c12991631f823ddc7d281cd007e01ac23c906b08be3ae413f81e9105a20c441a904f1e4e1f4c477888f22320244204866507d60cb480a84f90df21d9c3be9012803b128400e8005023a0d441ee83df259e00e412581290456008c2ee84211fba04c4080847908f641ac7ef86a9049a094c7d78f6905ba292413b8251143e4c341c2839508be0a72128c5af06ce0d7c9bf8cbe8263092c21083dd026211ec7ef4131853e00e41ee824b08423f742ee8005025208ac3548649049a3e64035914480731184098845d0252094400283e109ae14dc01c847704b24042097c12f000900e6002812f08ba0f840948251000a04c426b8537088211e427d8eb91dce00e405585791e8a066c7858135049604a41158005083a0f4c00a825322c63ddc7d281cd054e45222bcc199000913ee00282590251135e12c8e3c888304a400283dd088104c622e8129049608ac002841d002a0f7430184210c0204c412991631f5e3da47cc84771fbe11e476d82a723ae20ec8648f01088f066c77e435187be0f743a88e3c84a300141ef83dd04b24b3a125c00502520f7c125824d1f35092e1ef81ff1ed604a40028fb304b23fac0cc819b1e6a3bfc85a90511e0107fe0948253000904c609880328253005400e841d22960012019c0331fb210847ff4033884a107c7ed4005883a16742ca83df07ba0944002958d006604a4320403384a20f741ef80052b1a04a401941f7aa9e2482019c3dd07be0014ac6859d083a111c8e4860707ba0f7c002958d0b2a167420e863d088e1e048e481ff03ee1db411585790f961e54019824b08463fc47f786e309ae09547b5424b87ba0f7c002958d25820944247886d003a00547eb8fe31fc21b8c26b8f6904960d447cc830f066e17a4508855509f614ec41b916909b9135e01891c70b7e0c3441989070e1100ce1ee83df000a56342ca859d083a18f42238781239207fc3b6822b258221b419680331fc2135c3708f6889af0f747f085950b3a18f43b6801d002a092c1ac8351061e065477e4033865a0f741ef80052b1a16542ce841d0c7a111c3c091c903fe1db411592c110da007400a803308463fc47f791d91ed6092c1ac8f9b119a065477f43519fc6233c7cc41f783ee07fe00283df07ba3ecc2118fae83ef08ac1ee83df000a56341288579083a16740fb842306a23f8c12792dd1f323da40498031107643248e38fe1239207fc2bd4351800a16542ce83dd07be563420e835083ff04cc12841f78b2a0f741ef80052b1a167420e863d006e0f741ef80052b1a167420e81f70c0a3fba0fbc3df1fe200141ee8fd700661674ac6841d0456094412792dd1f363dac0ff809282531b5c094400584a2001422386d703ed111e1ee83df025107de1ef83dd2b1d001620e859d07be0f7400295910c0a3a32002c5950b3a10741ee83df2b223a3431e80370b2a167420e83dd07be5644746863d0f0e3a240028e931d221b8c26b876d088e16f4200825103ee15e44368607126e29a43e583d307c21e542a887070a6e240c23b87d30d163a3a26bc3dd07be04a4748844709b2399420e85950b3a0f741ef95911d1a18f4002878107be3a2474984ff032a39aa002ce910c0e1864530844709ae15e4539853b14ea24e42ca859d083a0f741ef95911d1a18f42de8251091e3a241e98557006e20dc74988c51196179c371889d0fd20014327864b0d61001689188a31126217400284088c330f741ef95911d1a16542ce841d0c7a0f7c1f08565006e1442302d1c9025115f61ef83e1233115ee06c89648af30f741ef886d03ee09441f0857884a30f7c1ee82511d0e3a2420f8e8a84a30f7c1ee860507be0f747ec84231fcd07de1ef83dd258235ea043c563259900ae1c481f707be0f7401582510d863882015c3df07ba00ac043425187be0f741f0857b04a215e62be85790a6d18061ee860083ff41448e341f78c320e240ff842b083e10b40fb83df1d1209647f541ff8c3207dc0ff838907be3f9c21184211d1609647ff461987ba07fc7ec83df07ba3f5c0fb8389084a109c1ee8e87088309647ed41f783fe0e2420e859d0b2a0f7c00e801507ba1104053811904a218647ec8fd7084a07dc7ed4619883a16742ca83df0c32107c21581f71fd5186620e859d0b2a0f7c7f384211ffe07de0fb8640888307fc1c484411d160f7c223841f1d11111e1ee8e86888307fc1c483df07ba110422388c70aea181621684271fad11060ff83b707ba29041e7844110fd10f621e89b287d30bbc1dc923083ff0fa40ff861914cd07fe1f4848f07ba128c36588c711a2205c81e87ed13664c1c82a8d79029202e437b86552a1625649aa89c703fe26a49c289fb061e0f4451941ff891e0fa436588c7102e4c1c05c903d1af219541ee950b0946256446887ed071208ac0448015003a0e2420e80a7102e25649aa89c7207a35e432a90550dee4c1c05c89b30b2a18144fd81ff062239c2365c5452bdd10d60e881d310950fa625083e90f2a0f743e58fe487d309942478435118e15d425185d287130e241bb861907d2299c13286c78baa174a1f4c3e907111b0e2c08e4c84230844727466b87ba153425a84688c330f741f090af27da181a309c6f727d517561ef83dd0ba9) (q (ReplayFast.packedGroup 6 0x14cc39887330ba213c2108c77d0e664364278403f8b461e3c7008deb1b7e42d441d888d21923c046d98b151c2600fc78286ce80cf00046ea81990126093c2d88e4f04220cdc7008deb1b7e230c03343378f1e1b1c039839307320d4c12787930a5e14cc6f585df066e17dc35290ff053e145422b876d0b12380477d8dbe8b170b1416380a6866f21ac301804700e614bc294878f0a6604b43e387cb014e1e240cd81c306b613cc8be85191d4a4bcc058915e84230e4c1cc83530126093c2d886031c9e1e4429785290f1e14cc28987c70f961db43c4876b0b1e17d410883370ea108462c5861711be413c6f585e900d6084478e8e448bd337f485a8dbc849f08ec1188de08127393c71e86d9012609643228783049e066c18745899c020c347234337808e453c1fe424f9c7a393c36c809304b219143c08783049e0e64000838b0646168c11cc39907260d547008deb0472392a127c2590a5217cc89e91170c82171c2374093812635f211cc22d2565024e0008dd51c7a393c11c824f045600c42c485e90dae1b2c04983371c12186c6fb433780621b5c365809307320e4c1aa800107160c8c7008deb061a0cdc65540939c0e37d472e92b71f6a024a365c393073245541a986ca8daf00c47008e471c4637ac8d291c68c37471c41792b68bd338f472786d90f1e1e0c3e345899c9e1e3c36d8e3d1c9e1b643c787c70db217c48e48239049e1e4c3c887810c6237a448a84f91c02391c72585e91bd508e636c86450f061b5c24785a30472162421691251c2508e6000839907160c8c7008e470472186a36dc6c70b111b5e3c786cf8d8e38c2187c0010d9e37446ec830f1b5d1b3e6da830d062236c2365c7810c3100be1268e9d005d1b1e36e85810f951b0e29785290a66364a358cf37079516c600085b50b623762335cd7d086238c2017c02f1ad119962a295ba8c9f17442c2461b861a2f5230cc7912929181e5e88bd306ce2f6a302c3a90a7e409a300c4971da1179e1ca83870641178e0ef8284819b001406480cc80471194a0d87b080130dc41e84005800a008c00485d58aae5682094c3a5246500ce3f68314800b00cc2ea8004806700cc3c780230392067c09494ae8ba7125caaa45bf8aae13ae29e84ea83d712440f5922e8b7b125c29f820e8b73155c91745b3892e083a11ece97045e08f47d545a78aae4a5a2d1c0011ba916763f2879c8237046c30d4595aa5a49a22bec689069515ee06790b68af30eec92344fb88d211ac2a8868689d70eac76744d786be0e949ff44bd8a7e0ea40f3447b8a7a11e61d5873888ef1bdc013445f9d860f321eec36707a100160028a2a86ef1a94244408787864d4a013c3bd0cf61eaa00ac3bd23f9002600a8a89010e174c52083a90012009c1bb83dd253602e40d2881710fe52b2043c027000a021c52c43e1a6b200ae90984de804f2a0c1bb85a30b3a16542d383dd14820ea40158a8f002a2a2401385d312ca0db41e8887f102e06a40d285390172030423786852745009e52083a9079e29041d4837707ba21fc44188170fd206a40d285390a8602e4533846f08d219ac32a848f2886296200ac01514820ea41bb946d07ba0f842a190af14cd0056520802b151e0ea41bb801502be299c2a1946c802b009c00a83dd07c2058c38e953488bb0bbc223c71f08830eec19243d38f9a03621c4c2e506c61d1490d4377800a0ddc1c48a8e86ef05241bb8a6702a60f4a202c3ab244d0fae1d8907124710f7e27f8f4887a700143638a5886ef0f741f083518a9e13c2160c1ef064d0afe463903d247109461b283c8849705942bb41ff8e4a4d6a0f5c2bf0ad906d6494812fa07a35e2094c023148200141bb855114ad021e1ef83dd097e1012011c1c7010e04bc25e801507ba008c2a4846725be11a2043c129094a158c0da85830a960f7c24380d5010e168c2ce86a501fe00ac4cc8a570abe0ea481d41b5825212941ef83dd089607ac2ce8595036a1efc2d941b582521294043856307be121c2ce85a30d4a0b0407f868901aa0f7422581eb0b2a16cc3c081990afa0d64015899914f606d4512412983d600142ce85950c7a4c0c3df812883d70f7c1ee812f02631294224412f800a28ac24f83df0ac6121c06a80050752070c4c0855f207504a60158a5e823b41fc98440918e6e1e32032c2e525ed00e62b08512806700ac52b400980562a3a002c00507ba04a4125800904b200ca00ec54b0ac2160a004c129000a09641258129000a0f7404884210012094c7b44009801200e41ee824b012210847ee801d1db604bc1a883df259e04a41158005083a00541f0827f09d6458c7cc845f0a6e11dc7ef86a90c920a9c89488f723ad002612583dd003a02442108edb00ca17740028129045607fc7b48131001220b4793840904960f742108129000a13e408e8fe309fe0664798413187ba00ec223411d84560f7408e824d1f310476416904f0b3a169c85d9118812304bc00e835107ba0f7c9678039049604a41158005083a00547ed8ee7201e16e412991631f823ddc7d2803f0bd60244783882d209e46d4080c1991e8902462f583dd1fb600fc0e685b900ca0f4c1f0827f1d72117c29b84772022192415391d71076210444690c92246225c1f581eb238e102426a82fd20261d1ca8e90170efa405200ec01d012211ec808409187ba) (ReplayFast.packedGroup 6 0x25362b1894c940b0d7c1e849a9935223d45028a53038626541d28a25879e287e386887c943b070c49e4a059332281250cc87f1423205c81e8706937f40f440b83b1137d28160e1897b13f71c3438449c78762015443f8817207a26fe929938e93731f0c99349b58f864c0a4d4c8f5141227d44ccc3a9130315144b2d3c3260e02e49828655108125662b192fc929b1f0c97e49398a8e160a49bc01300424f64069490b81123a5a484c54b096e19e42364907814a524a482c36106d62832481d579141923fe9ac8a2e89ef061c27b48f78e3a411247ac7bf260523ce4ca83c513dd23b63e690a291d31e0431f48e587820b0a470c35f2a65237e39591ac91bb154413987b10b8607a2437c21510dd2366598874315f9233e0258b168537159414d48cda77e4e22139c2732b9d230e251846c914b1e3c9684893892615d2447d4450912059434490f28b8b1714854418b899e062c28a488da09a48f2436c53f263521ae2ac9388909b0304a69929890830eac9d0483f8aa21c9c3c7819f0ad242cc264848b090e20fc3b484e30f6120fe24584870ed251ba2b7c40b2b65137e262856f22d2137a41cc3a928fa0f4241bd0350aed20d62a58833894a44fa418c817207a26cc832879a805700ac0d443e18a86054c1f0482f81b22582409d2d523011f8e04f809900511f1686f90f08933109424c88a521a10016058804900091e7e39590448b9f466c2e7846a8f2f0c9c8cd950a8eeb4e4494547738bda444a3b4c6510bee07a2045cf03010a1cda02cc059005a022a3b3c10d204606aa3a8c46b21c23dc2389c53b0ae11c3e4d98ee5260d1c362af86e48e13205448b8707a60e35e437cc0b90caa4c12372d035206236943dc86e181aa1b6e344931e87170e643c7838b00020c8439b413d82f2060c0664005800a04f236bc005270109be002826e8d9f001493746cb800a449a363c0052add1b0e00295668d5300149cd4699800a552234bc0050e251a5600294e88cd7001450c4669800a53ca327c00529e1186e00286968c2f0014a0a45e9800a4cea2efc005294d03f600280fc8bb700149da45d7800a492a079c00501e516d600293968b6300147a9439b800a0e6a2d5c0052655168e00292bc8b3b00149a54589800a1a62217c005267d063e002818e86eb00148584373800a4a82187c0050cd108e6002929e8423001480541fb800a3b620f4c0050b5500a6002802881271b448b0408f80e610e420d92d10a31016e29e85570b3900fe02491ca80633df41ab8220805f00bc047803f012600041c583991baa38042da823b00b6388c11c90e311c243247808db3162a0c8c7238589238e2f54018824d1af9016e04980011baa380411d802f011e00fc0eb860307161e3c1cc8585123617342e88e4106460844723858917aa331c66287970f121d6c39d9155215632ac6df92d9058a0cc45ba8c2125e24ca2017c08f007e024c72780011baa380470981e9061e1fcc47081fb22aa36fc02d802e83f700046ea8e01047616d40fd8e4b0bb6185a187c0011b9637520f4c0011baa380411d85b51c4607a411cc7910a5e14cc3b6890b03f507a68718dcb11c1023e01f80931c9e023c3a88e13085e00be0178d7c811f393c049803f1c02023c37b82110002075c6ea823b03d216142e68e41005e00046ea823b0cd635f423980311c8a471c2ec8ebf197d07a63018e230bba10941ba8e3103d243244708cbf06e639120f4ce230c06242400081e91ba9023e0478e00805f1e3c363802e811f023c6be81d700023754723823b047221ac3a885ff0b0a11cc2e58e451c8217643548649061e23cc86481e983d244f4361430f80e21a5414f824d044908e600280011baa08ec2da81d70c061e4c3c885d1162a16147dd85ab1b660dd472285d70bfa3c0435481fb1a05023e0eb8429085e391c711864f1c2500fe04986030002093c01f825b011e19ac6f58e01047235f4000839d071614bc29483990a6610bc6ea8e471c262c5422c845b064236cc720829d1b260c2c13f8bc084730004301825b1afa00041cc838b0dee0c8c12784291baa388c0188589238e08e44169155209e42d46df421191863802047c0930c06000401f825b049e393c04782110da61b741878bfd1c0214a44618b1508cd0c3e108808f0292024c3018001007e096c127878f17fe393c3e18bf9225a2f9a108c0930c06000401f825b049e1e3c5ff8e4f07160e643e38be704222f5419187250dee2fd42a0939e8423024c3018001007e096c127821117ba0d7c70042118126180c000803f04b6093c3c78bff07260e641aa875b0e760f945fb408f8126180c000803f04b6093c3c78bff1c9e0e2c1c98529073214cc1908bd5061e1bdc108835517ba53d45f3406786be101201fce4f0a5200fc36986dd00ce0b4c16b808f08da0cde02090dc811f393c01f852f2975019e01f8e4f0dba024c1278001071614bc1c9839900ce21ac0968047282e06640cd8353037e0c8470081c90f860cdc187860680cf393c049803f049e0e4c1cc80670f862ff40cc81fb06a6023a033c24f00020e2c1cc819903361da403383210efa0c3c5ea424f8002168c1278dd08b47000411d82351b99115e2ef8812811f14bc2998457011d019e1c9839906a62f7429785330a2a24145fb403f8126393c0338199007d0cde3c885290f1e))) (q (ReplayFast.packedGroup 6 0xf0c84a4bdd875e4de22fcc5f9243109be2f4826e85e30e5c1784bdb852645722ebc2b528cd0dee1bd9470873b167c2eb439b873a0e6a5eac4a325a246040d181a1082e033401483f91e452f46251917c8deb0bdc37a4b3d898e15ba22fc45f0ae12ad617a817921ad2a5e3c79462950b076c0ea925a86030b941804a7fa1fe121a53bd04d24d528060ec81d5167912f61d48559097a0f3c083903893e314fcad349e387521e9e0a991348eeb004c01091428b4f07640ea83bd0cf60a720dec77502061e3c2d383bd037a4b4c83d41bd8b4e0ef40ec81d5167a27c40dd83c50b4a167c1e181bd14021a944f18a970b4e0ef43ba81030172154434287a705be55ec0418113100e232c2ba4a018b4e0ef408181d903aa19ec14e94bb126d278e3ba8a3d009628041d289e3142a0d7c1e4887d05ca169c1de810303b20754a3b8743150a29dc33d87bd126e0a7253bc775142a012c50082e5147a0e944f1835f079221f4a3b8743150a29fc06c49d3874a18022d3c1030026008406985a6938309a402547a78f5e1ec43c187cc8b4f1dd4081878f0aa24b4c4f8856905d214dc2d3940713821e9c16e80250b524b64a12819509ea134a4e0c10303b2076c1d083c505b9169e2a889f10ad2040c3ba92d30f1e14dc2d385970026270422c8edf09c61ea24e0c55102061dd496989f105d215a43c785370b3e006c01285a91382134c770841b090e3e2c8b649c18b4a167c2cb801325a250941fe86a5293d169e3ba82e9138228f44e28a45092e169a4e0c77505d21e3c08192d314ee41ec1d189c113e20f3c43f8817156a0b844e98bd103324b625e8c497079e220c3f481d703b2075412d86030d6e1a24a5849d3a532274a55ac10305d20b7253bc2e913e20f14a0849c185d227c43ba89c1078a0f0c3e68a7f13c527063ba804b1382040c4f892d30f1e165c009907b0f4650ec9688a6f14ee219c50a4a298a86054c1b6883893e31dd48604905920a27d41b289f09323076c0ea913a8f8b102c3e249038a9625623bad303038616043e08b750206167c2d48775148a29344bd8ab517a24ca48fc892f01aa20a4a88816513221d8c481888f081628a424a900497a3075c0ed873b0e861d045068bd1146d1dd60e187c1020616942cf8775178f1a949f3931e9323075c0ed90d68eeb070c5ba83a9079e21f443f9031102e2f1c39d87750e1a26423bad031247a1dd438681d703b626144bc8bd1830e0f041ae4bc7a6521edc28e81ab25162f1a3bac3670e864ca43db851d2b761dd45e3c0b912e62f06342930496eb04ec4d448e583ae07644724a7f8b4a167c14f86a50b2e16a43df8a3d14fe2854025868f14020d7c7e14b3d8d0a0a7255ac9dd129e2914a3d897a952f123c2454a91a24a11a2547c16d0f951ace359926894db05b45454a6393fa27d2519c55509d5163638186fb0b1928260ed81d507720c824fec9f902da280450483a9079e21fc4428817207a21ec8f98d9513f9281e1d4873893f305b453189f9140228241bc8a0693f3298c012801302c627e42cb85a90e6e28cc547836d07524ebc5364a8f82a63c32531c3a903ae298c2df8a6d14124d6440b887f118e365453c83cd06be13dc5114a7b87521564090c121079d29de0eb81db2619298e0b68a8b140209945314a7587865342535c0b9216d295e37b8a749493150c41c4a33952e281c1328a6a82db28cc524816d0ac20ea452b8a9714120db41e4887d10fe205c9ac8a6d098e070c99b899494af15142cb85a90e620ea41e7939f10fe27e440b8a7a949328cc0b683a903ae295c1c19587038625dc4ca8a9714460d9c1e4887d206229049944a338386075c0b689a909ee0754a3a81c714660ee44bb8a6d13ae516c4b74a338752076c0ea8321146605244ca8a6d1446150c41c94eb035128861d493be94270ee4519488d83b607548a0416d82da22344d4897783aa24ee49d86f7281924ee2a2939e911b07544d494750752075c0ed8a7914da156c2a181c3132a223449d897707060ee41a989d702ca06c441188172516071c4b7497793520ea40ed81d5064205240d494d7102924ee53c93d5144522362ad81d703b6075439d874f14460d641aa8165070606c41908823029251023fac87d10fe21c440b82792b8505b62cf85a90ec2284c4468a770ab625dc2ad8a970a8a24ec1d481cb038626441e693fd034e4ebc41c95bb10fa05940b685b7206a40c452481b3265249a450380ab0e961d1c32487f492ef2a5c0eb81db06b20d540b283830786295c4c88a07285606c2446c5a90b3e1d840eb81db111a0db41ac835502ca0e0c1e18a5712ee27f491e90332a212236510888d14f128861d481d50a8a22349d788390dee1bfc0a4832713f9284e50983d110fa21fc8188817151e48f453c81a70df24c1a509ca13152e29dc510874f07c9284e1b38a2314261d041f24a8f94ee479c5104a4194822a5a544c40b005d29260eb81db03aa52a41c18a489507426c7394a7b936629d60a495de93830e941d389c094e7097c347833c86233bbc7a483111e3129a606081a494cf0a6c2694a6190fe205c94c4a5f8a060f4252cc3b50cba124421d4a5783b60754524c32102be5282520c743144528ce0ed81d527de0c8a515c7b90d5615ca4fcc9f9152e28243808a6c93f328ac4fc86fd140d28ae37f870514d5) (q (ReplayFast.packedGroup 6 0x288c28d8a5d0b161904485490583ae241247fc56b25a6294c83d83a311fe0722417c82f14a523fe0eb81d90aae0f3c43e80ff20624914161482f93ae125ca67954f11090d761ae8057011d0d761ae894f148a023c1ae8497105e00841e2819f037a023c1ae853d0ad6075c3e589a30aae15cc46388ff20f624165fa89331bf523fe17081bd011e15ac3e581d5077226fc531482f80420b144e287318aae24da2dac65d20810d76047856b037a1f2c0ea835d127627f21aec1d5138d023e0de835d0f960d740de808f14da294a047c1bd011e06f43e38a1313510d760de882f00420d74162894111fe24144a181d51bb616942cf85970b5216d40b689a90e62298c5298a4d0dfe3e224a1c0210b4a167c7fa82b9263d23fe01082c5037a23fa482c82f00420d7416281d703b607544a18f970a1a06640cd90d7141224124a1c02106ba0b14116822f0462167c2cb8fcd1d0a18fc0cd8a09135125060de81d717ea37ec47f8933845a382a47fc16d13450d760de808f82da2714522894f269a294a010c35d004206f40478a0d1446276450d805502da21f450a843fa06216e2047c1bd0042023c3e5882f087e23fc4b789ef0b7a2a5247fc53d07560a8c9cf83cf0dee21f481885572b36493cabf87b90e761aac3c38a92887f00844a18a45129e277429e85b286bb023c0eb81db2731023e0e185a50b3e2f1c010c021011e27740de8a53129e0d744bd81c9283240d4384435d837a294c33e835d1252205c81e93071366415405c81490dee22344fa820b11fd0d761ae81c314790d7625085690b2e075c00981db0aae1ee43db86890e764a348b681bb036e0d7450691e7146e462c28a840b0a4e5702047c1bd004210fc499816d25a62a2c2ab81c9075214fc1e78ed110fa21fc24784930cfa40c440b8a5d0f7255a42b486890172121484f808f086e1b7a499c05510fe40f440b81bd00424c1c4d990551af202e40a486f70caa223410589f8887f00843538277037a072c4b78933128a015443e887f206240f40b689610aae14f4acd95610f7221042f085b70dc61a448174021804206f40e4816d12f6253c52989c51e3e2772010c013004225044a1843f05ba253c4e28a3d01a6152425b92ff0caa11b221fc941087e250e0de8a52887f15ac009802101a610fc4a0894f00260084069859705b20b744e28fd525fe1bdc32a84a1041611ac1fe8a2f280a1bf45264941837a558c16c82dd128625041e7887d2062075c0ed89692b3606ec0db873b06ba16fc9428a4092d30f3c43e903112ab155c3dc89478d124fe24a1c1bd02da29b44b093cb139925062b580130042034c21fc1c905ba1b7436986c925a606f44a0843f011e25ba21fc1bd05ba1b2436986dd1282250c21f820b12a9250e0de82dd0d921b4c36e894125a6023e2cf859708da11ac105916d0a52023c4e089f8928315a4969859f0b2e253c946846d08d645b40dd8529011e41ec4e083be926f125c0b945a7a3da48f228dc55f03ae07641b2931527aa554c43e8a7901aa40d481893e10aca102ca8887b7057656c40b2851a887f0eac1e7887f207a48e44bb8946854714f442041bd837a10fc4a782a312d6169c1e181c312962584484d24f20560f722d3c1bd129e075c49e83a90b4e252c1e7887d0eeb40d48189511244a4ca22d3c1bd129e0a8c1d4893d12d60d9c9c683c8854710fc0de8b7512c2253c0eb81c907520f141e181bb128a252c5428557128e169c1e882e529fa21f443882a505463b3221fc775037a10fc0eb81d912120ef44a782dd07a221f4442887b126e4f8450e493792c2072429f8e73284a2572484c7750f1e37fc83d4775837a253c0de81d703b6169c4c88a85032a25ac1a98367129510fe21f877505d1169e4a781d703b6251c1af836d129625ac9868d02887f06f43c7859f0b2e075c0ea89411212253c2d38b750a9625ac1b8893720f635b4973843f1c06446c85149379212169c49b87c1286d24de0de8941129e169c5ba896b06e2167c2cb81d70b5225a416f8d6b0c7e182c1e081991f223cac4a5876306823f2a2d3c9090f1e169c96981c905be0f1483d45a7921206f44a0878f129e4b4c83d85a7039124260de894103ae004c0ed81d500420e8c1de83bb129e0b844a180d3128e0dac0ef8e9f0cf23d8c13e890903924c344a583d105ca3cda2d3c3c507860b644a2894b0b4e08146b787bd126d35be4a5859f03ae16a44b583710ec61d0c7ca4d6b837a25ac4a789410f1e167c2cb81d703aa0b8416f863f077a35fc83d83d1078a0f0443e893d2a12252a69fc3c5152d34ce2a3894c9a0726a40e444338f7e45c2044c60d011210ca67fc13500c21f423ecc06101561f62679c5f125a256ba664c75505ee0d5a663c52d1dc24edca7f4cc5899242ca65fc787006e1e3219cc135067205d22e4c5ed0b9209548a84cab8d2a4b62638c36d08bd30860a9883898231d6c76b4c038d122f425ffc54d26c50e2e3c8838a8f3f153c3cf4bfd8aae483a482c9051cd117e68c785f897f300048d04a8587762a12500c3bd140123de2a388328d771aec84647278a9e23da0c5c56703150ac61dd82b08b83154439341ed8b8207b21cdc38f073516160eb858497ef19c49b34bf5800237725f3c3ad29850a3e1d9828e97cb1d0c7534be3876e41722cec3c10b3922262b2888897c3) (ReplayFast.packedGroup 6 0x4c2243ac0d510db102c447483f943e0152417c7e314a901ee3a2816f00f51b1e36388b724791fee2b392088fef0bbc3eb81db237d06fe07981be8ef71bdc3bd47f380962cca358c25f074e1ac2220c2ef08811fc61ec83db10e91f8e2af86ce8f4b1b9443e4769893e3dd2367c3a90dca474a363c51f0a3a1d0428046c3876e10ea34cc54d0e3a13bca3784c90d2f19b404646958c6a51a2335c6b711fa49a2334c0791229193eacb94a883cb079466a8d530e0a359230dc27d204d185e24f84868bd3233c66045e585ca42222efc88510f621f481885570a7a28ac15145db8a7e0eacabf45b18ac6127c24245ab892e4a5a2d4c52708d9004e0098caa8b4b004c5ea4005802600122cfc013107d167600988dc8b2f004c3f1413d802604f22c5c0130ed1033600980cc84df004c137458980261b3a298c01326f9146e00986c68a1b004c36144fb80261a62241c0130d2d0806009820088fb004c34a442f802619aa1c8c0130cd10dde0098be086eb004c32743738026186a1aec0130c2d0d0600985e8861f004c2ef40fd802603f211cc0130bb503ce00980f2846f004c2d541fb802616720f4c0130b11076e009842e83af004c964418f8026063a0eac01306e9072e0098372837b004c187416d802608e2062c01303f5023600981e88053004c014405d802619442fa848326f900b62a894aa804b0e94abf4021823e0b0a00dc25f2935004e01085a50b2e05b4099812b00260b4427d8021002605b4099811f059604b400d851b0b4a167c1bb401b8042004c2d2816d0596047c099859f00361a949dd4013837a05b44db8021023e04ac099812d0026167c2cb81d703aa076c7b88f591cea3b2c754805d004a26ec016841d086219047c1402d815600b449a80210206072c4d2808d1dc21fcc3f889a70ff613a48a380c5029a2f8c071402583aa040c0eb8f591ee23b2c75480ab0bca3e1c02e802d17ea376c4db80250b5215444618469038e26bc24889a5011a0a6c77087f109a63c54231847d1edd076e0de81db002605b411b8341137601544d1434183b605b40098340846f26dc43f823713760d069ec82da846f40f440b906313662f7482a899b0292267c37b888c83b706f401082c71336268c1d383cf10fa08dc0ed89ae846f0714386897083b706f401089a3058e266c0ecc3a7079e221443d886c8027008409580130aa2008425181bd02da230c0ec89a30596076c0ec8021037a268c00985511186128c234835d02da047c2cf85a511760e4401084a3003614320ecc0210946004c2a8846911860d740b685a50b3e006c0ec8341072222ec11b850d8a1a4eec28dc4372af50d0601081d90596004c2a888c3094605b40edc11f0f1e1e8c83d85310b4a167c7fd41d9802600842a888c30f46146c3c781bd02da167c2cb81d703b216a40ed82db13360e9c1e7887d068216c49f0819f12e10d060de802101e2004c28d899b074e0f3c43e9031094616942cf88bb078a0f041a08bd113424f544d5451b819e2802009c1bd0042004c16889a30a3619544dd89a30a5f1514420451b819e07640ea954b053a0ee44fc4013837a05b4010801305962a3c4d1401382da0b6c01085970b4a05b434384a306ba04ac2cb8013260a11b423587cf0a9a0ff431d957a8a1b16942cf8489090e22ec29785631ee641ea0dec021025a06f2117c135006a1f620dec0210266008408f816d045e06f411585a50b3e075c0ea850d117649442448469224a39b2286c16d045e00840de850d038e1f2c3c7907b0f4a1e8c461450d83ae07546b6422f83aa075c1ae850d1f2e3d9c1178e84895f49442bc435d825a0082153c22d1f5508c67e68f9704623d9a0b6c16d037b04ac010416d854e05b411b8021095e075c0ea812d037a023c46186c524a10a9e01084af046e0a9a0b6c02105aa0b5c4cd89a3074e474c0b68021047b04ac174416d847a008416b89a3046e26ec1ae89a1124e05b44d58a33135d0d7601082d7047a15a4167899d05aa266c12f89a3074e08dca71833c847b00842578237047a0a9e36492510da609ee09588c2847b008416b897113460b3c4ce82d5133612bc0eb81d5025a04aca67887d206a40c49348da501c20a9c73f8f591f463aac13f87f71f5a1b447d54237823e00820dec1d703aa1b4c368808f847a3a5c7ac82371f0500860eb81d90042023c16481bd0d3e0d7413d897b129e2714250851b05724f84a81451b86ba25ec472917d141a4f5451b435d83ae07641e294b084f706f402a887f102e0d7404780210592193413d935512e50d0698f88e522fa26244bc89850e9e566a13dc08f094206f402a887d06ba008434f82c9059a075c0ec93e10e1a0f0415c917d06824f5413d89c8868316fc50a427b80aa21f481893290abe40d40d88da5110a21ec441884707564c849ea833f068229bc4d588710a7a15cc151827b021209021aec08f00421a7c0de81d703b2015443e864d094224f49f083c10572252c8be93d512b906f60de8a5314da008404781bd14a60b244eb94cf10fa40c40eb81d90aae1ee4344835d27c20b0c07f899486bb008404781bd14a60b244eb94cf10fa40c42ab87b90d120a7c1e082b911e6288c9ea941d14f1023e010829f037a167c2cb81d70026006c0ea808f0ad60d744b78a9514a620bc16289bb0f96241447f83c111e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21f443f9035206254446d287b70f7203842f082a50d22264c42581390dce018c82a8d790b1a16dc1764811845e2b742af8acd04be2c241d394cf10fa40d48188871132654446d287b90272035407080df0d12018ca67887f102e0e9c4ad931f1652567429f912f0356204406184e8836b19740da926a932740d4818833f10e12646462870912262ca24c6c2ef21e91e961d591e5205602b2117c7a515de0ebc1178b29144a2c222c6c063075e0f3c43f88170a8a4e7c42093071366192405594650b1908be3d28aef075e0a7c4ad853f16120f3c43e887f206a205ca888da5045e55a24c5c32903ba01da2efc5df00a91e962af898b159a26345948b090f4a533a4c6c98b159a0ecc29f855f1d9e2c224c5c29f12b62c241d483cf10fa21fc81a88172a2236944c5822f0e1a2ca2117c063045e40824c5d3072ad22cb42a18941163d26261c793a4930f0e0c9d2498580c61bfc030907727d6248409a814f0fd605d49838f571021260e83e912e92ff153406683f908d125f624e945e87b71bdc8a943d9893a0f9a031c0630a7e0f6c1ec85571d4523fe30e81ca91fb03548be482f85ee4b1a3fdd31726161c7c0e587570f0d1c9e3ab87530119167605c83d78caa230a1eac1490e4d018e1ea8a3f0752018c54387fb105e150c2a28a65151a1c7447f89e5079e21f481a90310f6e1ee439d868911fa262ca888da502ca03544b18a7123ce285c1e08f6519921e241eb821f070a16724b1c4c72a5d23f61ea8a3f07520f3c43e903111fe2794a1293c111fa29c247fc3d500c62a1c417854314ca151454695d7150228fc38e9079139e1feca6d922e905f0f5451f882f0ff70f542af855b131629c40e081810ff6258a1aec78f033e274425082e90aa219e429b8467099a133c026834106b91fee1ea8a3f0096280c0cf83a9079e21fc40b935914ca1fec54492d080c70f5451f876d00c614742af898b0382258c1e9804b14060db443195bb151a02e4174406387aa28fc4be89b106e223fc03183d513160f6c1ec9031113a1edc91e85430e761d0c5388a652806285a47fc3d5147e25f44d8837107524ff41e8816510fa40c447f87b7247a150c39d8a711d5e29924bec3d5147e25f450b897f13ca260c4b189850a8615145328a8d05621e3c501893f2ba229c24c2c3d5147e20be1d4882e93070f5451f83a907b60f6402588cd079e280c4c5887d2ba205fc818889d14e21edc2a185670e76441c532497f87aa1db41658963059a0f4a4bec3d5147e0d9c3a1904d0f6d25ee37b922c87af15741ed83d7206a22cc0d88f210a0125e626693a692ef0b941b1954492eb1a043d84973818a53ba4a1c54d128525c6205849d293923fe1ed83d911fd25be04e94e5012e00a24b6c4b51dc125ae24e92a692d31c949ae4005898e0a6ca7f80051dc11a561f686949177533c45d887c92c31ee4344949e92bf105cad9495d87da170424e8699081a574a4abc40d03790a8e32a82a292a3541c22483ef0681253e12f904a92974b442508791005e2ffc0de83ed2525169607885a492931a240788bd091fb479c50b48f3918e11c245dc775042a0b8245ac3a71d9d223e29e8a83211d20ae85984cb04711b3e3e580d88d8f11147f5452380e6569428c43d58d8e0f5452783d50a4623d452a45238a460f5451c855b111d1b1e41586cf07ae1b1a43bc6090eed20ae29183d514711b3e29183d514720f6c1eb83d90ab61d0445a452387aa1b3c2a4856107b60f6401789431462070c2a1897d0abe21dc291892f1056223693486e11b490f5636783d503861f8c4bf4707a07a205c4d98a5720a90f5698187e311e616043f188fd03861c1c3b686cf07aa0f5c4c1888d132e24f44c68609092a22ea47ec5630afe1b3c01789430fc61c1c0e188fd130d25162b091069287469c26381a30342250c0c284172411250e0ea92bb005125063959078927f047c2d241e98e2207a249ec4b70a9219e43e082e928161ea449dc04d20a524d62a5894c92671f0499346178a92067c2b192d901fe4c7c30b86a32b5e1424485c02f0a6d24163df93d88e0f070c38387e313251c1e18a887f207a205c43e93030f7e1c1c386899691ff157c44e48f38386071c49f48bb9ffe3f9c88f8fd8905f0f6c1ec88ba8d9f071c25288f30d9e070c49f89970a9620cc417854b07521b3c3df8993079e21f443f9031102e48f44c388ff1306150c99181ab12ea02e4342846c91ff0fb495294ef02921e84a8c81a487c31c041f048fd87b60f5c2ad874129be48f2479c82f0a8a152402a884110fe19549ca936c87eb0bbca2543e7a54e19541f38ee081f3102cad9949d288a133426786c101f20d041fa8238916f22dc3ce482f8d9e070c4be47f187da4a9c062867f26ee162a367c7f10d9e071c4a847f18d9e129441788f30f7e157c0e3896d11ca257cae8923d129224a4a2387f10a86255a367c82f11e61f042af88fd0d9e291a47ec8f30e1a205425288e5105e158c3df855f28f61f8c51c89df149e4f543a0923d141e47e449480d50fe2150c243931f1462103435082b11dc203144fb80b9269e0ebc99648f3906a20ba472c55f10da03540d98829125e4bbc252949e916f1954953482f916e20ba46ec6fd273d233e051819c91774dac29148b78abe223e1ed83d90a8a2274384488d87aa0f6c37e85411eba) (ReplayFast.packedGroup 6 0x128497a856908ce013486e928d0d1243324d3c38d2a51181619f8809134e19e42a892f5017218124d3c33f101204842ab89a7213a30f24d3c53f132e2e3441080dd059231f219fc121067e356468f88090f1e012c66783a5134e315c06083d320520f3c29c851d0a8621f443f899f1a9640c440b8c9b0e3a1edc3dc81a50e761a240a4827313de13cc27a8bad0a5a132c26483f707f24a4404689b10832116c07b802893eb21441d2825f252a53224d3cd1f0096333c1d283bd07a60f3c43f88170d0a4d643ee8d4a867f2024090833f1a42269c4f8848f092634ec2a893d90d0a4a9c3e695d91a9a278c668433f8242125c4f8833e93df067c07f856925b250f43c4848d269e33ca3a4c49713e10cfe40481210aae14fc94b8573187a231c1de881727b21a1483c87cd0fba1c7c68a93591969078e1d6903124d2178481a874926420cfc0b3831303c2078c11f49e58bae0b0a4efc0d525d927060ba89b78656002a4d3c8ef18b1268e377814309a51a06340866f011926662ab899e92f703444ca45038a060f72489d21f19c5228e2db868c901307dc69281f71012316c48988a3299d244e0fb8d5d1012316c0908d2511df2984a67486b8abe21aa404c1f71a4a20241d483cf114721f40e1870d176521761d781aa9013202416481f71aba04846928c9d10ba2ecc2ac886b8752233242ec1f71aba0484404867d0a7e0ea42ab957f2b3a0f3c2478493029221f443f8d3d0ad240c440b87b903561a2405c848b22da11ac21c9570901307dc6ae81211abe125c4f88d248fbf164c8c647318a6e1bcc26941f783ee26640e189fb171916362f0858c83ef1cc4090804b199e07dc2a287df00aa0994420887f1a96195443547df8e621b3c09047318b7e07da346c8ef2261195e42e88a2847f1f7c45141f7847e195c32d8d1f024234840fb8731187907de68f81211a42125c691853d03ee32d483b892110f657ba0fbcd2303ee14f41dc815f0aae15cc46288c7206240f48f2905512f6338a32bc23f0cae196e32681c88caf08fc69081210cae4d3461e46579a3e048469084970a7a1f2c2ab8573118e205c81e93071366415405d81490dee195c65a92391a2a4d3c65f8d0a8caf14f42b988c7207a415446290310d86195c32d88d1076e09dc51a829f0772481c1a682e30f6e21e434686e3101121ae40b883d89424dcc762423f824231f468f823f171a1b2e4359035118a1564489423f934e048411f86cb187a347c69184a11faa4bfc37e86551a2a4a9c2ab8d0b09264a5a365c3b71a3e348c2b485570f4e1b2c68a423f9a3e155c11f8c3d25324a5c7ea881509261bdc8188d0b0f6e18d49ab423f9a3e155c2b486cb1a2a099465a823f0fef0ee40cf82ef02fe0f0c976941f0a361fda11fcd1f0ad2155c63e86cb1a2a099465a84a119c60b4c11f8beb284e08147d184931a1618d4a5f89b727b91b2e1db867d0a9a2ffc4d1883c847f338c2508c7d05a62faca1382050cfa347c2ab84a10ad214f436c86c9251a45b406a81b701ea08fc2498d0b07ce103468a8265196a270428d93d70d96165c6ad826e847f15cc7d08f8d119608fca4648099012227a4eed389223a4a624d3c1211a3e14f44d341f79a4607dc68a49d98c6e1e124ebc70d1745273e4e2887c939b0fbc2334237846e1e2a4e4c51d133d23be477889e9317262c1fe406380c633fa3ecc0630fb11c3e031870e938f018c5f2400b80c6002a3f0c0630fc11f4603187d0913f018c44f48a380c6228a450c06311411f4e03187d28fbf018c3ef44e980c613a24e2c70d16a926fe5b48bb1175e2e64347947e93774c1491590b6801f4c1400790b6936f1c543918340904f209c6d2400f801e48aa4d8c0e7099603f24d7c5811fc926ae1f184da935340f45f38f2e907b14f42b9834d118e232c344903d100e4a343ce80d50caa20f408749a798fa16cc69041f783ee47ba4d2c48f07cd235603183b50a7a15cc1a688c5118e40c481e93292b8a1e7437185e10b6e196446a49a38926342a25ec4bd0c092686831905b264926562a890790d0a14dc375940708da02142e88edf13170044269422f877619543d0898a824304841178aa90aae26524cfd02d245d26560e18b2882430484594822f03862aa24c8d4cb27b11e9e8f8909b0e2504864ca8991024215ac2a8899f159a1a1483c8b090f9a46241d495d9163e1e9c577499f845e2aa42b48995165614fc1d98b09299e55fc43e848f206248bc3dc8add0d1203fc245499593222c2429f822f1552265456689978cf615a43c7819f20f2154417484a128163c0c2e8808501a20d0413783fd081a45b24cac2e9017241ccae14991824215ac3e58b2d024214fc2b5822f155215a44c884a120621ee43db86890e76122c8b680fb16121f244ca923b273d0486090899727b22cb24cec5b9133740c44ad412196122b341d98120932f16fc58449958c6a24524c1c06101be1b9e40b86e692b7231448942ed918a11c2117c22f15ba0bb4595926b12621fb418a8b0890231a3c879926b1252205c49788291b4a038406f86e780c60edc2a289b3035604d401a91b885db018c584881105da2cb49088b29045e2b742af895b0a7e0ea4ace83cf10fa21fc81a9031102e54446d287b9035604d407080df054a00d44c9898285db08bc56e855f12b62c2402a93350756)) (q (ReplayFast.packedGroup 6 0x2a3625480a308162a326c5c4e9257d36260ab815b0051361e096819c9b0b15149104d8384da490a6c0c4a90146517a6bfd267299d35f626283e0901b0dc45eb41d3901a05520e8c1d103a621c26bbcd4b26b2333a6baccb704ba0eec5f24d718aba40da2d3c6ff0762169a0fac1f50051002e424800a823b047491e4d6f86e2234a6b6c371079521de91e874112561f9c43b4d6b8cd2122a681cd0326c120c61db88309a7b48f469e4d5f86e255626add35906d6459a152d551054a264a6a6cd691a7f0354a4c46b186be0b9435848bda71a0c620c8c927032222f269ed5111b4a4ca409a80e10e862702546ca8d293d140e3a185029a77157c4cf49bf84d60f044df4b29932621f2387c1350e1d27662528960916354445948da490f305944a24673aad621e43a3874b19c5199e1dd871f26160bbc33986671f26076c4ec4003800622c2681c829125e082267fd4cf18b533ce1388be499570bbc1e1819f152e09b41dc941f195533a61ca83870649338e42488a0845f097c117437b86f65322662c71f1f2532ae38f93432a26076c23e91be98b3487c3a08ce8970b479c91e8b8497d719cc33381da86af1e2c1ab83550c6e18749e74b2d8e8255aa30dd53107563cb44c9861b1af115d62488574815b2cb40564985a0ee245c81a9511130a36925f2c3c11fd9207640e928a831f102c0c74089892a022226fc55509bd2c7e8878b1e867f0f0419f4be3877248da363c4390d8d1fee3de87fa97c31f0ca5f4bdd8f2233120fbc79503ed2f561fd831c8a4710e4291482f8eaa20ba2e2c77f0b8921be1e0886e978f0e9ca4b47f587661fd2045c5d10115137e29d84de909b0ecc4264229847608a25ccc3a9133d2dd606a80e7266d1a961de867b0f61104e20986a50bea1f12596d02b249d117e29f83a908bd2cae1dd816d0f592ca609a87d8901b20340054329865219549a34221844239b2592c565114a47d258fd0d30b152c261d790ec95df54340d5418f8c6a063c7794add8be21442566cfc720252aa678582351de92a0e347834a841f124410746a588164604205856508262a0c86f86a488af08d422b4a95830a257a278c4f10a2d2a4e0bd856e951f18b404646518ca217b46eb4a578aca295a545c21f15150d462638350951b114422585c71e71285636085651429191e2c9864695171d7c1ac4a89894e39da278c4cd0ec5010e023804309e12a1e03780732411250e2b28942950b06744af81d48deb133437a4a8388163ef237ac75d0de92a0620a85ed29390a9e24e8671254d08c611882a7046a08ec7ac42a7854e3e0a4add03512b529e685590c70a2d024687d80908d4b4ab43524a71a19601d420b851694df527c0174a6d961e2bdc583897715d129962ab87a694c7155c4ce48df8a9e237a530c449008e114215dc2bb271529761dc906694af287407e4a558a4e119a529c56504de0d0420a8a30831f129c8bd818e8bf717ec2f78450949f1b3430e8a0c8a4314843894a4d8aa21622523c68920b1291626392ae93fb2e2c9ac8b728eaf462c3ab89fc94830fe4068846a947f1ef49ec4a3da76618dc7e84a399a124d646584a3784d634fa518c4a1090928be9ac8b24945719ecaea495189421594205863512a225c2511d02d0f6d063e253840b0aca03e40c780f5090d286e81a9031100336944009268942f1594017894287f7285c1fd8a1b0a2d0fee2b581c9082e0fec2398a1b03150fee20a8a1707f6286e39d85158a7e55aa239c23904210fee0688565141e145450d84cd07f619c4046846d08e62fda50ec1a129b9286e507851508de13343384a178ad64ee24bac3bd0e3625d2032c35f00c9084610880cb00511fbe2ac87ee942b129c94448f791ee2ea2382ca15197634c43828d1a942b439465e86fd1965284e91c8a9e90eb21d48fc4a0f8a4e46ba506c65301191a0e5538aa3155e4c2455846718d0619c40464211842200a2504c239099e11fcad94a038c4618bc0464a01882a1d5c28b41bf878a06fa4fec4c709061c9c1fb94a28423084405b49f985ea0d4a4ebd5b12b65273e0c391b082f706140bd49c5881644e24dfc2f5152d203e40791009207131c2a6921c91ef1c1437e8b7a82f705ec01440f9894e03e23f1d3a511890cfe10a92b4863b202419f831d0f82240a370d1d52892181633681da863b1b8418e8605175e1f8c19f439d86da459c991431d8dc2048419f8809093e181447a839d137e0c741d483cf10fa21fc4419031138a1c3440b88072052069428e81490f721a2498f80d5021e12545cc92a707da23dc3d084f4937f0ea406089cf079d0e7624f85630a961e3c83c8685260a119c05c80d10196174418e8717010a4a9c0d083a9079e21f444187e9137e51841ce808c937f1c344df431d87520f3c43e887f13ae205c18e46e58752150c81346e1867e34844fc8d2303860484404833f171a51ec63e855f0dca20544fe8c3d01820ecc0d281492646345424f93030dc2342c9a787a1254d1b8624a8609104e1b8433549fd893e158c2a5878f20f21a14982846728c2034406589fd010a03140d0839c93fb1a1498280d128c2152c24f846720f234548299359196a162420686a30b6127e640488f5067d27be00c841a8c0b070c19fc1c9067e202430281211a3e265c62b90290a3a27ba4fbcf0306e527be40486790aa2) (q (ReplayFast.packedGroup 6 0x2e412e878912da445c3b9802083c70f042af93a505ee08720c6c0f7002632dc63f83ad04be128c2af88570d1e3394920881526b2345c93590c521e624b4171816510b20aac101835306b20e0c3ac86050fba1704232869881ef004c5c780f7002634a465b82cb17da077c0c68d1700261f346948bed0c1604ac0c48f8326de19120f0c4b5254d0636380815326b2424418d4189a1c2495caf140f780261e3c65b8d2918fe15441d6825f094603dc67287cd0036157c347926b20964314879892d01aa0b8c0b288590556080c1a983590706235c3d69177091103de4bb83891a2e250c68f40ef8d1e097c2af947921e64314496833b23f5006e3c78c7f0aca154450e89c101aa369442d801a802703dc0c680f7002634042a88c5d0312334c14093d50cda19fc6ac80ef06ce0d946b08c090e3e1c9c98b87890c4a0232077c0f718ba15440098d010312334c9ea8d5905020eec2af80ef074e0f249fe887d02ca40c4994873b0e86358438f8517059624343454189917a35841af83011ab2157c1d38a7d07924ff443e887f02d640c44c9881710c24ca4131826126b2078c1ea8d50802703bc2a8801301de0f0407b8c5d074e15445da818905de363c9d2898d1ac221f46b68c08831303dc5da80ef18ba334c0c4836b059630220c4c3a7031235842af83c1121e53f49fe887d10fe1a240b293a50eea205c1398cc9070a087c9ac808d0b8235420c4c55f2ba20c64a7e93fd1ab221f443f868902ca40d481888171b4a4ca49ac80d50e76354488384d70a2d03be07b8551031207845da80ef15190bfe8fd892c83c303dc0c48d0118ba327c12f83a71652533a0c4c0f7031206360e08bb4831303dc62e8c9f299e03dc62e825f074e154443e887f206a21c440b88511b4a544409c807701be03840ee818907760ac47bf8c9b1aa1062662e83a704be214403b8817094629f40818cd32a7627d4183830503be078417f9359014202e46c58d5108d2364c2768e8281ef070418b8189186603dc2a883a916ae157c9ea8c57129253f41af836706ca309462f8bc305021c7c98b866d0cfe023439386250f11062607b8551002603dc18b855107521e3c5ab8189184a0eec140898d0caa2f0c09183cf17ca1d1443e41898abe0f3c43e887f206a40c440b80f1094606c499487b926b2059439d8689198e313a07bc317183607041d48d3b16ad03be14080ef0ad2128c076c48b163e121a009c0ed124e15a496c84a3091606340c48487019a43fc07b846907e2004a117c2e3045d0a061dd95d911d901de03b859d05010c5e18b8c0b038215443c784a301e2533c43e887f2062205c6628b8323ce2eb42d28565143a45f45d284870d121a843519359082e1ed45bb80cd0e7605b42c48ea512f2162a662c0f1094615443c78cc5175a16948be8ba50d124d643da8b770e76273a662c0f1247a156c5db87b905961edc344873b01ce4eb467e83bb05de3314aec4cfd96ee04ac9ac80f7174a07549584c0b862e15441d4878f0382302a64dc1492859302e5b5899f299e154c2ad887d175a215450e801b01aa27024b9c13502a21f6218bc55f062e533c43e9035206206cc3dc858781aa300a26bc2731eca087c4b9944e862f0c5c2a8855f09ae0eeca67887d206a40c40d981b101aa05943dc87b70d121cec13991b10b0e576438f867f0d16269e25180e709124e9c2ff808c8d170b2c4d38f9289af40dc06a8317053e15441d481030946326c2c394cf10fa21fc81a9031102e218421a81b118161ee43db80610d121a2c07384d70e3a13cc0a481a5017a030c0f187d902d233f226bd3591aee135c67c4587a99e21f481885870f6d326e1d48d710782533c43e903503620594664821da0620f0425185510f724e943ba868905ea087410f8273193535c6a67887d10fe40d48188817036235c4667923d19a935c60b284a326b235c43dc87b70d121cec663c48b09123d94663944e9ae335dc91e8d5299370334752808c97cf28744e04317862e15443c78565143a270406a94cf27e221f24e0c56509462f442438b1f082e364218bc3a9193615746bf89c1062e35c24e0c99f18e90c5e1d48c9b0aa20c5c1dd82b105de270438f845d2bb20c8c0a4865503ba533c43f881710a206a403b854304be324a4e0d4cf10fa40c44e0923d19410c5e06a83a9193615746c08317299e21f443f9031102e128c3ba87b90d12122c2448cc712351b864e886e093eb205c4fa81a48c0b15442368ea50c090c5e4e08317192527062ae899e862f41cc9ac43138e3225e213fc14d138109e64308817034a0c4c18b827f04f22f9a6c9c12d1cc5302ea098cac901b302c4068cd49b2303342364a4d8cfe29326c7c2ef0e3e2634a8b4d7594ee324a64dcd75193536066358c25074e34ea6bacd3b1ab1356e138842e8ccf1ef43334beb83822dda5f1c7bd2baa2faca2441299946303466b926b205604a22f1c15717c50a1e091878f0bc635d41434a8d993e317466986b11a0102d605a959693130ea46ad4745872a2622111cd2919ca2fb41b48d270c1631fc10287450b1e088c5468f91270e19142e38d808e8b34a46728bed06d2349c3058c7f040a363c54694352912347c3a28fca951b34a45f683691a4e182c7ca8f910e8a2a343224d8fa4ea44dc7c84a8d951a347a6c6c0950051302ea9f836d1815) (ReplayFast.packedGroup 6 0xa02136c26d016d0dfe6ca88c520622ff219ec78f12f50cee4778c5086431cac45c94d90f990c6e4638d94862f40f445b43018602533a183c74f2ad50c1629f83a90c010c0e1d48998860310fc43e42f79336479a173c75521710ade8f38afa850f0ea41e78283910a21ec6ca4279a62e06040cf8a0127f206f428d8a092a4a4bd2121c1ef07720c8490581490dee137a11bc0d527f1082e3de82078aa215e20cbc6490d19062625f8452827b1514a9881a713ce56ea099c13d0236033203bc4bb27bd017e0e0807702660b445f682c718fe033c5c78cb7002634ac1d8805f1a4e062432a868f0b2a1acc2a0860d1a2e4dbc6864189826601dc65b80131a56552c8b24133823e017c00987cb00ee32dc61f819705962fb40ef8d271a5619740958133025a06247b882070d121ab4244925115223e0a103cf871f0a0adc35d808e832f017c03b8cb7187e31fc69380131a560ec40958133023e065c245917d0aa6347ca2690c520620c220cbc0131a564594094c54d1d8a433c23440f782f252d203bc1c100ee27fc0098cd702062ddc07b812904ee0b1c1688c6b17be20349d98ccf0aba056602a887d10fe40d40d98983036104a603b801319ae017c6698d85184903de03b8b7700be334c0098cd707560f2c43e903101ee3094163926b18d503de03b801319ae0eac02f8cd30cba065a03bc05f02b201dc0e0801306d630341658ca31ac60e9469d8bb880ef0704009805f02b2358c5dc8077058e0b4409440778026056463083a517720f2c43f8851102e21f481a805f26b235542a6820719460b2c60681df0f962fd4a8881650946169403b80f706fe41d413c4207802629dc6b14159838208dc7df83a5058e0f3443f83eb00be40f4067820b040e40f40ac8d74846f3efc11b424187824e9211bc05f074a0f3c43e9031206a21fc21a8237176a5544a88932924d201842c64237874a0f3c43f903d2472205c25189a11af24c1c627865511e1082e6a8920d2a95081e5d281598a9a0f5c6bc405f80be05640d78bea82b30b5c02f8cb700260b5461290ed16ee081c32a86d30da205640cb82371019065e009819719ad081e0098cd709764f0ca989307206a40c405c94231001056616a805f184a0b3c635825f002643b465b82d717be32b417b83cd296e035443e8ccf18060cf2097c0d521dd017e0e082cf09760b5c16a86a70026040c0978c3f147631fc6958bed171e077c1d6825f0abe081c0ac8f710936229c2a2824300be2f7c143828f2766196405c80bd1a3e082c43992291a2d017e009812f171e0b5c5f682d5187e077c25d810314760b3c63f8d2b040e05642a282431ee21a9c7b1805f0cb2197c1208ce4848734ac3e48d2917ea1bfc2d38f891a3e250c399424183be0814aa18929108a4ca412182410862271a103c25f075a1a9c32a86bf0da6495c1418f8710a61a44349891f040d04be16782d705aa004c875812f178630341738fb7079d0a1e92f8303050d0b9e5e6825f002630341f583cd180221f443f854d10e2214481e8077060e4152097c01305aa43ac167836b079a21f443f9035206221440978c6119462ee40ef825f00ee1494400412f86d6004c16a90eb079a21fc81e881707d604bc62782aba41a20f2103c65524ae1e647b886fb0e060aaa097c36b00260b5487583cd1106211c43f885110fa215425d86a70206077c097825f299a26a405c86550cb2197c3a88207086a532417382ab893622a444f4207840e0aac2ec824280bf0b3c16b82d52766017a097c36b07d60b3c00982d521d60f3443f887d09760b5c5b58c93025e19540ac81df12c60dac25d82d705aa017e07b8f670db2017a17bc25f196e2f5c5ef8cad264a081493b4287a1ce0a0a02fc2d7059e39b46b486a71ec239bc7b88f5b00be126213dc3bf0741091eae48e8a847b07947e9403180620d4a009c21d0025088e03187f8843b033c3428551118507f681a87450eea369410c80d5019a07ee05b802883f3150c1d9887d10fe40d440b8da52a2255a40d48061018602f413f41e38a86131491e8929115a26aca05418d898a14020acd0e121d1004e11e801282370bd40ac921481ef07e408d40ef84be21c200dc5431841004e009801b1a4d00ae2a884a308cd0086aa18928803707040098c3f0036004c5c7401b81ee004c00d8551059600ac38f95d92a2e19b433f838d072a0bbc1798ce5011a4f5468f87270f1217cc2f680208057004c1658bed1a52182c694855107761f3414087ad0caa19b437b86b316561a2407884a322fa52cc68f88771a19006e07b801300561c7c1dd8c7f29aa0ecc32a801b0946157c3478d1f249a1acc9ea80b90c0633943028788805703dc00980ef0446004c25183b30aa20eec15882ef0036345ca8b8d1f0e52131401581fd2336373a077c01318fe0ecc694818d01de33920c6c01307660eec1588d170036347c262802b03ba004c63f825f0aa2091c14087750caa4972015c54305de3dfc19181490dee00aa07bc013171e03dc0c680130f1e32dc1d682cb17da077c0f18ce517be0b941808d1f24ca250c68b41e3802632dc16581e3070a08741e0855f0dc2274468b9359102a40d40d881651992435c0fd8263856e09ca10ec5510f4609ea0f1ccb703c60f045f681df075a205442793591a2e1c743ee85c10caa19b4143828303b6)))) (q (q (ReplayFast.packedGroup 6 0x2084751865f0cb21d1c3a580d70cad076601b8b6303b22d220f8c5552139036e0e584d701b651ac642853f006e2dc44f683b90206072c0fc94750e4a576c0f78c77179e0d941e881f110f907e664c853f0ab227b4081857103c314fc2ac88c503f2231a06dc4d7039600dc06d947503fe466c050867502ca07845b88577206a23144818d95193907860ff94752336028433a816511be0ac40f0845f2b7107865b181e11691036e01b81cb0486135c06d8c990a7e040c19c447985ae4eca19ccc8513da1564276887d10fe07e681a88172b3a15dc0d989732ad1036e081833901b607e438f83bb29aa19fc336847881b714fc6ca80db118e117440b957283f314fc6488c1913c2533c43e81f103f111e698b87270f1202342f8851702ca117e510857681b7365414488d102de036a19cc71f077614fca6a867f0cda167463e8d9527aa2084ab5834b118a31bc06a873b0d12269c3ba42438baa2d8a0f0cb6916c2536c8f341cb839600dc12181e1190611ec0e541e183960de401b81cb03c2090c2ac853d0ae2231c40b903d076e06ac8f78c7b0cee35e20f0c1cb006e090c2ac81e109d6320a0f0c0370396090c2ac853d03c227a464083ab05da1e9c81a8577036609fe12b881711e5095e030870f0351078601b81cb00ae090c08185590a7a15c4463903d04ae11e43ca856b0f9e47bc6bc8c7b0caa0b440f08bc90c8a182c80b42578ab214f42b888c7207a0a5440b87950a2a26f41d58821051206ac03080ab0dcd090e5b7837916c507c62ac9035264215dc0d995bb1072059c2bc41cb806e072c2d281f083a700d40e941f196de2dc45b48b2d0ad614ec1908b668397090c01b81cb0ab2174c2ac84f911be07c44f58c83192e14ecab5857110420a244638061102e117c8109569026a0ce40a880ab136d07c653d88df0ab213e44ed8c7b0a761c4c94e88210512231c030881703e2086416a8c1484330eccae180bd035200d413f41f187f6163456b41cba3562d8c5b78b710776237c5b3853b0aae4a7412b956b06962d84463873b0d120bbc0c3881706b2117c810837102922cec91687d703e2086410d87190052072c13a808c848700dc2c485a50485174ead08c848b4b29ec641837f18f9135e01b805681b71fb406d424396c62dbc5b88b690486365446887ed00122cec16894cf1691090e2aa8b6d153a135c2e9836706e22d8459d82ef05622d9c121909d1691162601b85a50b1116f60c3875f06b217fc28b45a58ad600dc0e4859d8a7e0aa22c6d09d182916265b888df16ce14ec5b1856b0502155c45a8b488b0f520c3334579806a1f6228acc85055f14f43f282ae89db3214a678c1c89af2a7424b8b6c855f320414a8c1481b7036c63742a98696161c410416189222d9206dd4cf182500de0e080370baa31a456b80db0aae427460a87f717aa0bdc63740db95ae14fc64180db190a0edc2ab87a718f6058460a8b2d17a905860cf934d1faa4a5c64086f7091e15a40b040db99062b5c29f819f0f1e155c84e929d182a31bc83c83c305de021c98687290e3217f436b4037838200dc2ea80db15d1083610682ae81b700dc2ea80db0b7a32e206dc4d707f600dc2ea8cb50552036c51f8cbc89af00dc2ea84d715d1137e2aa909d184d0bee37982fa89af00dc2ea855707af427460f42a986fe32ea153c5691ad217e45184279892e236a0c7cbdd054d00de0e0803681f3316448940ed8b72479c67340378baa00dc076853f161e55ac94e873b010e2bda076c0ed07f603e45ea40ed81da0c7407cc5150e76021c62c40eda356060416c80ed07864bb4187851b013a55c2076c55701da155c29f909d253a310a076d09d185900de2ea803701da0fec18e87f70aae03e44ce8b0c81f314fc2d9830719cd03b60c78ac7161a16e449480ed207a418c07c418f8aae14fc2d98c4104be4a6494b82a9102a123c2498ce72062343c8f38961063903e658883bb0e3e535201bc5d50a7e00dc1fd87f7063a03e41838af681f3520c3fb853f01b60c1c67540db8d4e14fcab5834b0e8e1d2c34883d6806f175406d8ac7006e1ef458880f90a7e06040c7802f2ad613b41a54037a8722b1c588803701f304dc18e403783024c5c50093db011a0d043c9827912e212840de8a0f160a00dc36f40db81f20c7406d87bd04d2543426f84d682c30e240b0848a89bf020c26f40db81f20c7406d84d78aae14fc4cd956b23ce1cec0438c2c81b7155c94c8a4701b503e629f81810ff6543426b80f904d200bc04184df1872124c988834d09db1cec3448a0f04f1137e29f9299018220543b3903101aa255226bc18114024c5c8d593db0682023425f93f9037a194c0ad9571008a179a06dc25f252e036c42642a985de4bb4043930d01aa1cec10187b7208e0aa2076c6550aae2c34563868f04be4804825848f01aa15a407644bf84724fe211bc689046d126e2508389146112663a0874f160110fe81e8817076e4c1c4d9879d0172052432a879687af155c84e83d58aae14fc2b888c7207a0d2c1db805b0f3610d44514005a5a200bc24e8005167904de12f83b30a7e36541a5956b00b6231446388d10d221d3c32f8871102e10d43398137035105862b4819f07ce0584017882a87431284968838914dd0c861dd832087131a6c5ee8341037a0fdca37422f90a208ba140c5510d0a) (q (ReplayFast.packedGroup 6 0x316c4368c4c848713f41d9824300b20a542df85c99722197402d4295848601642ea8b94848713f4121400b8ab215c446388c50512208421a887100c2002a121c2430a7e13c42ac857111a21fb414a94cf1a390a562ac8571118e205cad1814d2b86030c1d988c5206a0a7c39c8a5108f5090e29f85590ae2231c81e83b5052a1ce468c83b50ab215c44638817207a1e74ad195c304fa231417e814d2ad60d2c12185fe8a7736240ce44fd859e0392120c2ef048113c608180e4895f1d6c4e74215842a561a06dc5590ae2231c1db87a7086a036a24ec14d08f754443ec8da4888f14fc94e443fa07a415437b843e868b427462242c38dee4ef207ccce10a7603e4989407b82de01ec28f8288842f1bdc95541f385de48fc0ad8d8883735614321415b834633ca072c56b039201660e093c102b615ac02c92d9287a19340cc87cb2a4607cc07283750e2a43ec19394050b91041610b825a80b3548c11592d90332509407f815b035e0a7c02c40e5a5b205f4a12856901fe0f14245848d093a246c48a90431ab60b0a02cc31d0aaa15ac3e481b91dda3a5408280e500b106e629f8571118e205c278847a82b706e438f815b078a0d14a2980ff25b215a4a1e842f088e07cc13882f306ea27921a2c1b90e3e0eec07f82e109fa1ef434f84ae82b7159c0c091ab037e056c1a28326837319340dc46018a763654262916a89fb1b7436a87aa837315ac3e6942511720eec3c781b888bf2c0c22f9297186d11561a5956b1042500414440af8ae2231481a88c7069655ac6d29511086a19242f0874709fa227c75180af08a917fe2f0903d20aa1b8c81e83b71af2415421a88710b6e192467145fd8afa30b22fcc90d25d116462c785911499176652b829a8ba7127422845a585360af44b8459da9f600a22c6c4271fd5162609385ce81cb1ff407244ff9e8213fc7f341b98aa21eb40dc92d88afb0ecc29f81a88a2b189c319808c8373067c0dc44f1918e205c46290310a7e4a2c98391e7186d13b60b6832488f74c1cae18ad488f313c4289445f9a0e125c58143d5965a2efa1d0cb8b172614ec59642ab9a261244697427fa89a34620fcc63908a1079e30e86c50da228320ecc09b1b1904e65de820f1741036e1db827e805707640b581e703f200ac06d847b041604e429f83a9261e4f0c50d81ab10fa02e414b8cfe8273082c09c8a0681b7082c69280db04d224a4411930f100109a640b903d0555036e1058d25146a0c742ac8d1512b606cc0d880e105aa30f42ac83b70a7a15c412180db118d00ae0f38a7b005504e629e853b1a9d00ae0fc81e703b205ac51a8d230d4e14fc0158d25076e55ac1a581390e7e1cf434883d48273097c2ac857105124a74ab5834b00b6231439f873d0d22197c43888a102722122015c53f063a12ec2b594390cf20c84410834b01aa1a24134802b0a4612221b9c25f24a907e60f38a7b03ce07642b281f906e615942ac95830ae2286c4624373894215943c783bb287219e42a882e9281653641348a1d009a1c641b9806d060302c401441e783b200dc0f38301171a082c2df8bb2860300dc0ec81e71206076401b81e707420c04105955708f2221443d931a8743082c23c9317172a159425089510aae15c41a588c70d12205c81e8a31082a06f41db81ab1366415405c81490dee562423541e783ce17545c643398aca07e60fc83a086030b545ea41e78baa079c5ca830107b2285a180c3b7172629945c541e78baa079a125c4a108cd079e33c950f171614ec1a594390d12159417484a1283a09a408a92f283b300dc0f381d91a4229ec5d741d983ce07640b58037049615644ce424b971a092c2ef8bb284972e34a35830116a908be81a824b0339079e01b816b03b2117c19c822f0a7e0ea42ac831503ce21f42479035206206cc275c0d509534bbc8be422f867208bc2df8bbc845f0ea41dd871f0aa251aca6a87ad16b2533cace825f10fe0524117884a86732e442ac853f0672256c0d980d50afa2f4219cc3fb0672310223cc53d0a762eaa22fca6302d50ce62ac89dd16190866347894e83b305ac0ec821914f60ce2157c53f0ab20a24410857100c2037c463903d055d0ce65318d208433076426b821914f60ce21f9cd8502b10ce62ac83391a5e34b41db87a7076e14f4521827f8ab20a2413f882081d7131c2b2840b0952028c22583f3152603ac243439f800a0e7c49f43398ad61f3c0b585590a7e0a24410857100c2035406f88c70206128c14d888b207a344c51382afa0c61b9a10cc1d909ae14fc2a8878f104203542b28be683ff00140fcc39f128507662ea803702d6298c5c8416b814205ac63441cb902e0c6a0b5c0a1006e29ec5af40db902e0862050c03701b602842df8b630aae0ee429e816b18de4ec4799416b82d6040c13b89db01ad05ae1dc8bd507f63654adc93b1118d035e2ac853d0ae20a2441088c702d6205c37380ab260d02860e580db03b211ec29e8795182a553406b81f918f651d40ff919b014219d40b2828883f31e54aa68c1513b6156429e81f9055e31f46ca84c500b655ac41088c5113a197c32c87470e9602bc32b42af81ae11e463782438ab214f402d8571118a231c4c9881704fa4c1a0fcc559055d035e4ed855915ae24dc64088d5092631e44a8831d01ae25a463d40d78a7a1564262805b2ad6) (ReplayFast.packedGroup 6 0x30c005c28902d2208406f800b2ad5039617e80590056028405e80d70aaa0a242b8816f11a21fb4a67813719d5035e06b80bd05fa016401585550ae2476c46388c505de3114071c9872761035e17e8059005613e450395aa817b14fc03d820b05fa016401580a100f602f42aa8571118a231c4689031102e1fb4a6795a30292117407640bd80f6090c17e8059005615542b888c501420a240b780bd00f61c7c1dd80d705de1174a89870b02ae07f206bca83186902f617e805909ad01ee05e807b05fa01640158555006e14fc06b80e3177e0ed47678b9281c70bf402c853f165a00aa05ec53f017a0bf4158807b00b200ac2aa80370ae223148188b8480f714fc17e8059005615542b888d10fda231c40b80a1051205a4462882101c2037c03d80bd09aa038ca67950d04ae568cae18a5103a5038e17e950d04ae06a40d589d503a501ee29f82fd017a0ac402c80a109aa00ac2aa84f9104215c414480df118a231c468816f206a205c3f6807b299e17f4ae180c302a901ee05e82b100f502f617e8059005600dc05e8d9511a21fb407194cf0741038e17e80590056155401b95a1169d02f606b82fd00b2028405e802b1b2a23443f694cf118a40c491e81371a6102f606b82fd00b214fc0158d95118e205cae180b905d202f2005c747001502f617e80e301ae14fc02c802b1b2a231c40b95a30292110437b80bd0142570c05c88d10fda533c462903104fe03941f1860081f32a0c91e8d2c81cb1544aa340e381ae0bf402c853f005613e46ca828911a205bc3f694cf01f1035e17e8059005613e42aa853f2b42090203dc2fd00b200ac2aa84f92b4201ea05ec53f05fa01640158555006e02f45968b5b213a2aba05ec53f05fa016401580a10d9629ec056cb2d161d01660f0805909fa429a02cc1e101ca02f402c853f01c602b416580d702322efc5d8843f063504660f080e5015a035c16580e30a7e046405e805906f22ecc1618b46815b038c08c80bd00b202b40b382871761059e48481fa815b059c071853f023202f40f08059015a2efc9108339177502b60718119075202f402c80ad03f70de45c3416781c6046405e805916ba0de45ad4119817a078402c8b4f076614fc08c8b9502ce2e3473985c904d2231a0b3c54d172a14fc263855710623cca08cc56b09e2127205ec1e101ca02f416590a681c707842b5832081af085408c40bd81ca0b3c0f082fd09fa035c05e8167056207ec26a829f01c50b0e0048ec31ce507ee29f83a90ab20bf40af84d503f64ef437b82ed0f360b0c21a891685db39cc62d41fb8a7e0ea446288c711a240d440b87ed0aee0bb44878c6706e22f120b3c0bd05fa078426a829f01c602f417e81e101ca07ec1d484fd0206135414f853f02ce0f742bb82c305db156412b82ec83f707842b5849c817b156429f8571017a0bbc1e087e2817b14fc0f080d700f615642b888c7102e231481a855909aa0bf41d981ab0352030c05e8155836606c4030813502aa202c3e88a0b02de28d206bc4fd05fa07840728103053e237c08c80d7073607ea21ac257106d0b0e0af881f12460b0cab0439b89aa038a0fdc3a90a7e0f742bb81670ab2135402a887d10fe205c12b41678ab20f740d985770a7e30dc4ea8bc506ca059cadd85792b3904668d5815f05de48fc0c389cf15164ef40ce875d0e5a049404d8119073607ea06bc1e101ca237c29f84c709fa040c2ac815f09aa035c22383b5086a245c49087eb05fa14fc2ac90350362095e81a81b303a2095a223c53f098e34c46978ceb088e2fcc305857306d223248a987e70ef5035e6168c451386035a27ec2cb01c912f6692816f19d501ee6218c2d00f630f224ec7cd11710f7681a887d1cf6319c1ee8c36888f03ac155443587b65712154c2ef265d090eaf0843483c3090c0f080590baa2d3a120cc43165a30f20f0c5590a7e15c446887ed062a0784120849d0ab214fc2b888c504860aa4616903526c230f2154c53f00b215ac15481c88483156429f91db0486156429f8571118a090462184471859090e25e8059048614fc27883b32b0113c62ab909d059e2a8a25ec5d5097a090c29f81e1093a01645bf805909e2155c2b888c52062479c5c644f180b24c5c38f83bb0b2253542ab866d213a0234393834b15461e2434485f101e24a3a25ec5d500b2090c29f81e1097a155c2b888c511662e2c02c8b930aae0f0417783bb0ad61f343d785510cda2cac10f83532b0e05948348b8c897b090c02c853f17264a745bf443587761ef438f87ad0a4e1eac3c293a711fd090e121829f05fa038c14f8434893b0eec3c781f308b910d625e853f074e1564a67959d10fa21fc0a8814d206a205c2bb81b32b8610d43ec40e3897a14fc2ac94cf2b3a21f443f9035102e15dc0d995c300c204d406180bd02aa038c8a3880a8487090c29f8559053e42742b888c5118e40d440b95c32b46030c51688b084870ecc29f8559213a15c446388172b86568c061814d0ab215c44629035118e0a7c21a847a842b0f0410a41e180b213c412181e115360b3c02c8b4f16ba177c5ac41e194f6078214ac1510939078627882430a7e07841db8559053e15c446288c7206a205c0d481ab006a270c24e8c3a83c3090c278853f15aa315462281e1059e31920f0c9d515aa156414f81e101e215cc6ca8575091e))) (q (ReplayFast.packedGroup 6 0xba4692923d1a6104f6010800b0192175407c85572bae04f419c853f097607841348f3283c314fc6928d9501ae0d2c462868914361dd4a27848881f314fc07c8b93165a0ce45c640f9abae2e5419c826906362e32064c00b0a9a078406485590baa040c29f8571118e205c81e82150afa570c0fe8149017225b401789430946230c69086551af234bc2ac8571118a320481881bf03f603e210ac5590a7e15c4463881700b2270c60f8c1510ba55d401a88210512037c11141fd82060324061c5590a7e15c454180c2837f039c58f90de8187231481a9511118e205c29f83b30afa570c06181be83c31754064853f0ab215c44638817118a0a7c081805903fa078460f41fd918e205c46290350a7e0a7c08183b30afa570c01a9511037f04d40df41fb8e3a454a0f0c3af10ba55d40a7814b037f40d40e8847a819300842ea853f1722002c06480cd95062d8a064c021169e01645b98b910a9a14fc2ab8571118e205cae180b909464dbc2348b8921c212447b881df05962cfa03bc0a307da12d4225936f081e032406684cb29fe103c0ea400b8baa06fc08c85590a7e01642b888c7102e40f40058cb318760ebc42e80b909760b5c5f4807703be3e040f08655284652e20f0c79d1ef219e468e400b8baa04642ac853f0ae2231c40b93590baa04642ac853f0ae2231c40b88c50042002a08cc02100b204620dfc1bf0baa008429f80590232078468c8a8318f507862ac8571118e205c02c935919722a0c0b541bf853e175429f81030042016408c85590ae223144639035102e06fc6598a2d18762174aba80c3029611ea0dfc5d50a7e016401081190ab215c44638817118a40d414f810326b2307c4f9857d052a570a08ccb8b13fa205c2ab811881db0ea417280ec82d356740a98ba706062d9a005d031206a14fc081805916e632cc60f89f324d23694a88857d2b860ecc344813502a21f645e8825f196a264c005416782c606848ad40f7a75a0f0407b802882bb501c85740818a9a13cc27a84cb07f206fa010c081038200840cf8005063902b62a6819f0ace06042638513220e1d5c3c9912a8103020401080ad02ce0784247849302d20ebc0fd815d2bae19e45ff8c392ba2312a0fdc3e7187207c613487da82bb067c0ae8c4c83c314fc2aa80ad0ae6231c40b88c52062059c040805903c207c41d7885d017207ecae882e9111e0d120fdd57f188507c65fe8c2883c314fc2aa80ad0ae6231c81e8817118a059c010854d01021a9c02c95d716122bbc05d81e11af21e6c41885b709862274325866310be23aa0f0c0591856009462241d38a7a155465f82170ad9059e0f880ac82bb15a45ee8389090a255c5ff40ad810214fc05681d3091e070402c8ac3010200840b3817f0786046c0ae41d383820084563805915860ebc2aa95d10ae62b4c46388d12bae1fb456a9253079902b604081c1004202b40b48167004205fc08d83c3091e0576187815d07f254944a9416783a6059c58095d115ed074eaeb817304d20c6a0b9cb1101422c0a0b4c64d006d02b60e0853f010215540108573118e562c05695d704d22c42040c55500b2059c040817302d2137c0e9909d188105a60b493c103f505ce29f81c1015a05cc5968b3482e714fc2aa83a9133e2cb457193c1160102060b3855509f20084040817303c207ec61a88ef19cd07ee2d58749185907860e081e082e7016458481670aaa07040b98aff03c34f0416e4173838200840f08ac7162219740b98a592602123ca108b0483c3267c2ef81c108be4f0457241d391de574463141698a7e16ac2d987491829059e29f83068103067c2b48bdd0f1e1c748598155105605a47fb8383071e17043ee859f02ce19b423084f5011a02dc0cd81d5083256c42d1808082d31e3c2b4819f0e3a0554415817d032a10bc9a784f502ce0e1c05b845b14fe122a0b3c7dd08b2167a0aac15d07f213d209ec0a30d2904de1b090bc81db0d7c09e40bda6b2205c463852107c1008605e802101da00dc1d781370aae055461d9299252e205424784932062258468441558aae14fc477830506760f3c250887d2b3240c42498961188d04de05e81c10baa2c1a076d425004302f4010813701da00dc1d7853f18f630ec2ab825f2532207440a82e305ca40c46708e790f6d04de01080bd01da30ec2ab85ab0c9a3462076c021017a070458340218a7e02f40e083a9063a15540768037004223bc0508c31079e05fc1e1887d2b3a56647fb90310292124c07a959b033a311c39d80f70b2d00860768037075202f40e08adb1596533c12f802110fa21c40bf83c325da215409740ed817a016407688ef184602849e08c3081db02f40e0805915da02849e08afa817b070405e855701da4d6440b8119918e1c4a076c55700b20f5c57440bd817a278c01b40bd83820a1c05e40e58f7a0d7205ed425063902868f3902b1409008657d8021056d01ee1da85b480b314fc07280bd05fa01640158037014201ec2aa82fd0ae223443f694cf026e2e5203dc2fd01ca02f403d80590056155401b80a10ae223443f694cf1506082c5c840e5817a0bf402c802b006e03945a78d9511a21fb4aab40e585fa016405080bd00f600ac2aa8037169e0ea44cf824316b1035e9ea8cea817b14fc06b80bd05fa0164050802b01ca0cb42aa8571118e205c12f950d15de) (q (ReplayFast.packedGroup 6 0x9402b80370432325205dc025017600ac5708ad70bbe2b9205dc0bf0176072c00540bf805606ca05dc02500ae00dc015821915b5009e233896b07f207aa012c0250206002c5ea8287004a009c00580570ad200dc0cf80bb03f614f42d9810300162f541768557148607d44498573134a343a05dc025004e14f42d98057006e040c0058bd501f20ec43ca82ed0aae046451681f50ae6083c494892d2062205c81e885906124c1c4d9879b0f3a212c05f80bb020e052c37d870304ce198c47587d30fa21a4c106420f8ad21ee43db91e70d121cec6708a31180a0b4c6b441f5876223144639031207a1ee43db879b0f3a1a4c34887470e061a32013c10300162f5402b8037004e0a0ca8d40278206002c5ea80570ad200dc0cf80270942265c33e821903ea3472013c10300162f5401381cb0a7e16cc69741cb8ad62642013c53f0b66086468c402580ae00dc01281cb004d07ee250867d03eb0d2c4b58a4127f207ae0178242839700ac0058bd500ae00dc075c0eb1b29009e3ca802b0a7e002c5ea81eb15062c3413488c703f50096015800b17aa14fc59680570ad2155c01b819f004e0e944cf81cb0942265c012867d148205cc1a5811b097d072e5ea8b37166a08642dd8b22804f00ac0058b11161e16ec0fa4025805614fc0058bd5039607d40128219164d00963de867b240a009c388834104de187436f848f004907d6015800b17aa086458341f38472011c27a40578056015a0adc3b902b607cc1778f7f247e07d20fec0f304da10ba05bc387016d07ae58880f9160d072e0e58a2e82bb31e429f957510ba0fb40a480b902b9078605c824083a30fec00541b397aa002a0b5c341281105862f983588273076c9a4412f825e4bb2070c5510ad2037e15689f681b7076c3c540cd84be2072064c3852b7900ae00582c700160b5410e802b019a03242ac853f01b615c41db88c5118e40d481881d1102e40f46d29511265249a409e89b3260e41546bc80df01c204d437185e10d2200d42db823e81b732145418d2e8057002c06780cd019200ac2dd896d005e250c25182d52a9619542ac853f01b605842b840db8ab214fc09c80db122e35e41554169a06a40c43ba8da51a9a49a20b0c8c5118e40d481881b3036249a406a84bd0d1249440738830827340d48188775036649a448d8d3e81b715642b987ef069a231406a86892b6e1dd2066ca7b0193070400582d501922e441638a6316c503261d481c100160b1c16a83cf110a21ec06481690199032600582d5058e070406489f10a7e0ea41e7887f102e55a405c896d01b604e4151954a819b03346ca82c281b705845b640cd83c205aa015c00b058e00aa05eccb90a0632ba015c3890056033405e810301b6292c69680c9055e34c206dc0db019900ae01580bd001605ac067821d26de329c1328c96819b02f40e08b93019a0a1c16140cd817a00ac0e08b93075214fc06683cf2b3a21fc0a98817175255a405c896c81d70ebc463888711a1036e01580a307520f3cace887d029208ba05ec3890a7e036c05e816b06fe0b0c53d8a83197102f61c480db06fe07ac05e802b0016083c075926b125240f4067936f043a41dc0fe40eb9a3203ac690420f98fa43dc63d41eb875e156401580a306da4ff40b290752b3907860e08b7906062dca06dc0c90a7e07840e080db03d60b0c51983d483d70de45be41e1819200ac17e80bd038207ac0758bab06f207820f5c53f03d62cb45c641eb875e14fc43182151765036e5b98b2d058503360e08b7a81930874005402b80160b1c01583890aae03246468d1117323512064c02b071215ac3e6853f0016032459682c3019a4f6406d8a271962088c68940db8aae0ea41bc899f191d033629f8b2d14b6330c11193d91a8d03261c4856b0f9a00ac00581c127b20e3a015c00b058e03341c4853f005607040648c83041e34b2064c5570a7e0ea439c80c88057155c29f81eb038205ac0158a8301b6568469741eb8a7e155c2b888d10fda231c81e831920ee34bc0f58c84819b0e242b587cd27b2002a064cbbb1726267c5b7402b8aae15c446887ed118a40c4066831917fa00ac06440cd819a2e421c7cb8906f22e821c4c2d500150d762678a92826f0b9409b41e78c52079a1a5c4a107110d161d79264867715042f2427f8c5209fa008c00d0021090e2b48242854f193415343218ab641a218dc1a1137d0c160cf8a3685f705ac63542ed84ee002a161c2fd00550afe0a282fa84db032c13640c7818e360a15bc0470872414c271807303ae42ca158c5510fe10a560cf8a0885130ea41ce427f8d82293a13cc54111b90046008897e81cb15940724243833e20aa120c78f1329088e8368984843336543a688c6842f3ebc7e284d91ded062605186350311046608c8d18842b155463841fb8aaa11c458841199a5e03e615f8d9481870e244d892f28017002c06180d503f5030e06185d5004203e408c41fd9a3a02f469841fb8a7e20820f0cb73171609945ca40c38a7e17540058021018607ec5c840c38a7e17540058021018607ec5a740c38016035413c85d50042155c06181e083f7035441041e181aa2a8c078821916c504f60b5935918f5046e0bc811a81932de42dc816a801700842b581c90baa155c064800b0a7e04f419c82410a7e15c446288c72062205c13495c30172) (ReplayFast.packedGroup 6 0x76616382d5163d056616382d505a2033c2518013020609dc2438fbd0912154ca118ea50f96443c32882930b46023e047834706960de41a1815906c50256051809503b246ac87f4445869a0dc41bd43d78b5a1412123c445008e0ff205ec0bd048e2de205ec0bd26060f5a000c0011019004e00080128b6b000436741e5800207922d9c0010bd1089e00082268b57000446c43d380020f4a027c001009d036600080d88b3f00045ef4591800219822bec0012a3d15e600093c68aef00044e5457580022bf22b9c00115bd15c60008c1a8adb00045b5456b8002328a2acc001165d155e0008d628aab00046b2453f80022c2a29ec0011a9514b60008c748a4b00046564521800233c2289c00119c9143e0008d0489fb000469a44f380022c82278c0011749138e0008cf889bf000468b44dd8002324a26bc0011aa512f60008d54896b000462b449d800234e224bc0011a3d124e0008d58892300046ae447180022e6a230c00116ed117e0008b8e88bb00045db445980022ed222ac0011555111e0008a3a887f0004695443b8002343221ac0011a4d10be0008d288833000461243fb80022bc21f0c001199d0f760008cb687af000466943d5800233521e2c00119ad0f060008ace87430004619439d800231821cdc00116ad0e3e0008c3e8713000462e437f8002313a1bdc00118bd0de600089ac86df00045eb436380022f321a6c00117850d2e0008b42868f00045f643438002303219dc00118010c260008aba860f0004598430380022cca17bc00118fd0bb60008ca0858700046a842af80023402155c00117710a9e0008d42854700046a0428780022c5a141c001198109b60008c8884d300046244267876629a20d8c55f0e0e24a4411932903621cec43c40bd8002334c05e8cd90f7e336c00089fb19a5091e00081c319a502f605e8001038e334a05eccb915e6157c05e824706e22f641d488cd18da0b1445d8c26848f00043b6855f1972334c1e8887d206a40c40d887b7247a059439d8cd1128a00046658cd3038e000465c855f19b2334c57983a90a8623348148c6d184e0b145ec8241943e002211ec7890f8d08be000849f1a5506b685f81ac80a301444dd421d8002071c695421989ba480c26d42158a961efc2c1420f8f221e4c046420dabce3be48c141fd80022c2c57e835f15e107ee0ed8c0483eb00041328d3483d70eac0f841d3838e017e000805e83a300040e3801283970fb495387a109dd06ce8ff802882e700046128c612472313a0aecacd0dee22fc7e3901482b7000465b8d171a560cec672413d8002309463083eb189d046612381191ffe10b47ed4119886255f2083c0011a5232dc3808d1681f30004399823c81e70004a9540bf800220346948cb706de2fb205dc00115e22c2c1b68b30815f00041a1408991ee2efa00ac001002902062b18536802b005406c4059a6a21e6a02bc0010fe5012e000804a80570d8c1a3402190a20dea005c00101b22c2a000c0210016016416480bf005628cc000402b800202fc1d48867000202243a4800b00b20084135802b07f6015c1e280810ad60a04683408980020ea405f886700160164010826b00560fec02b83c5010215ac1408b02800302fc044853d060e02240058059004202bc29e826b00560fec02b83c5010202fc2aa83b90002339a057c00b00b20084135802b07f6015c1e28081017e155417b8af68113002c02c802104d600ac1fd8057078a020405f853f015e022469780bb19d502be0058059005615ac1408b108003125c36185730caa231c52e8817260e02e414e800127e603cc136842f25b1022600580590ad60a02040c3b90fee4da40bf80870a1e52a202dc78f0636056a005c02b00b60084164800a80b702bc040805b0b7e32e202dc0af01f20edc05f8555001614f402d80810042125c3a4843b0ae6195446388cb102e40f444d89b3260e41540a480b90dee4d3ca858cb107c602241628bd281f302bc02d808115d22bcc2ed848f09220f9c57540af810203e4057800b0396016a07cc00b00b602040e58af4815f336c3a48cbc80b7041c29e85570ae2231c40b83b700b640f482a80810b6e23148188021017e479c05780f92782020408c4107810214fc2ab8571118a40c405f91e701f2002c1fd88c7102e00849e0810702332a7c5bc874913f9041e010853f0aae15c44629031010249a491e84550d12087c2eb8bf72b4214b42928cbd197620bc4ba808c81f332a45738749195d02ee3a784972621020601580f9020e02ec05f8d950a7e231c40b9575029240f400580210ad6020405f8d95118a40c48f3800b004205cc67587490592341a040d0550dee454c0aa852d099607240fe8080820f03e400580210592072a07cc0bb017e155cad082191b2a231481891e719c102ee010856b278900969ea8af68043009401080570ad2067c0fd800a806f15341a580270915009605f800b0aaa008402b8025006e02ec10c8c7b1932028487e8c730f6e03ae0bf873b06b20b4c15340bb8042265c02b4021817603e402b80250042072c08181d1063a00dc083874901d63292083c56b01f2015c012802103961f2c01b83af0aae321429f8c81111e125c64185730d86231c32a881703a6057207cc103020e03e40d94107804a14fc2ab8057006e125c2b988c7102e04f42ab89d281f3))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c0b640f98f9203e2072c18102ee08e426795b3082a062c045819b0ffe45cc3b140e1932e0382045c1c1284a022c07282de81df19fc34b40e5833e06040c881c3011616d4452878f038250942b380e50aa2224450e80ef02b602740ce8049280e05ce34282dc82b706040c881c3011616d40cf88a5284a0704025878f0ace154450e8167033a025c23982dc81df05dc1ca8383061d039620580a50c76174a048c81726b213f2045c1c30322012c0c0942501160f0c493875b147a4ecc6089139138a03d407d84750f7a18dc1a5808f02ee027408c408b815a070c0c8804b0302254404887bd011e022c25081bd01ca056c08c808301dd056e3c086cd141e092a077c4a100961e24160873b072202bc2358055017221f44419031100e1ed411b810c81cb070c0c8804b01221ef40de84a1011650944a8802f038206042b3819f234605dc1fe86290f1203940cd816b05a62c24364916d097e44ac939853905c6056c1e7857d10fa21fc81e80ef02e506f61ee84df04ca10fa0adc04b037a0f7426f815302b506f60259029027905ae053941724e103960ce872114f2096c736859f0691022e4a88091005e1ef40e18191009606042b3819f0efa283c04594a50b96092a048c95103860644025818114020704a1280e5094205ac37b826f21f602440de85d108ce14e4194836f05ee0f7428984df05ca0d842cf82d3071d0dbe9cf80ae86530b0421d820d054d0b067d78fb908563f02137c567033e18a42e28a0f294905ae25087870f1a1d4c1c8862904de05aa0c8c1c3038250940c8832912a20b02194d4250382070c0c88a3d18220fd43de84f307f6099418142c1838607041438575058202b427942c1a84a07040e181910ae614fc16087fb0f7a0fec35888e108ee0f02160c1c30382150ca1281910a7e0ea4181826507f6556c65f82c102922fbc0d442c1a62e46ac0c0819d064e33a413f8045061e0e341c1936484ff1e2413f8786832314fc1d485730302159c030868f133e14741e7887d10fe40c442a88170f6a06ac0d4873b017205248838191033a13cc2ba815314e60fec1e082df04a60b04194871f06050d861d7825f018221c440a91e086930d1c1b7801b067509861fd898909e505b60cf8551225645b20a7c0a5068d052e0a582f704be070429f804b07ba0eb435383d3029e0b8c172851307864bb496580d502da0c720a7c25f218a147440e414b838214fc060804b07ba0eb414f9425063a4b649e081650a260b942ad90c323ce1d3c1b0892912560d2440b884b21324a2c0d282610a3e053c0a583d68a53158c10a432987724e7c42086f7065114062128e8c896310c42c64489a34654541ca43e9838e014a1cad22b20a653521b3c37124f508362a283d128a221fc37b903d041a1e32190c5c726ad05c691e892b21320c842ad84c50e82140403487e7125222b449291eb09b61ddc1b3837102e21774210880e847f004c2ab406180c22ab40e1855880c308fc2ac8b0d074a157c0308b3506da57449fe8a5f003604840b2873b128a2c8a030c55900c22cdc3df8394868b0d7c17283450a861fd45024395a606156211fcb0d0abe08fc59a80bd0ab2259c28183a915fe0e5455e8371121e297c9fe887d0e761d040b29035206204846d289451646150cadd8839139e00d40558d3d15c10e561ca8ad1017a08fc59a850315fe0bbc0308b370752482c1f4872b02924f0ca168b22872b0de42ac423f817a156409d8b3700c32c342a283b712ce0f3c9cf884110fa21fc2db90352062205c98389b3006a157c3db92692a2236942f086e30c92018409a80ab047d0de6386953086c710d469687bf1a5d0d2e23e94b500510b56258821485a30e7400983c081c70bbc43e80e310fd0b1e15f8536853b129447242978f8220d2149c1870d390a3e81f8d78851725ac5334283893e158c3b48b1f091507d624f8549298e4c120f7c01721fe1da20bcc58f29d905b62ad904881e72f8c21f811b0a7e03cc0b683c302fe4bb407a830f01f607540ce8041052d05b622f8da51046205ca1840f381aa4bb422f80dd05920bda05fc3270172540205dc817075203049aa89f507890086941838e800300042c8802100960c1a010c0bf000216441b3804b0ae9000605f816d01760f4c00082cd01e6008405d83d3017e0b4c00040f385da0db417d4021817e05b405d81c901e60f3c43e887f10aa05e41b6837b018200820bcc179083105b602580bf060e0dc418482ef25a607241e1930d287e086c2b981d907820ee40f7920b283e3dfc37b816d02924fac18141d9a99e21f443f885502f3277c5e340bf8a7e05e402580be82f314fc0bc804b0b2105e629f83d3059a14fc02583dd07a605e416983d282f30bdc29f838f0182097c010828f1046151421f82ad25da506422f4159898e2a12067c51306d210ba063c5450b4d025631f8f392965023e15381f50505014e0e08053023e04b40ac4053819e128c029808f0526230c08f9250811f014c16382d505a2033c0e082771ad2128c0098103023e04b424592510aa6551c3e59125011d014e16382d11ad2017c16a80cf0946031c009809503b211ac892805307720a741ca94731cda0c8c0a486130685014e0e082c7018e017c25180cf03b2230c29585290a4e11acaa583b917b6014c145840f0d5200a4ab28179078d) (ReplayFast.packedGroup 6 0x15d407081c9011614fc1d481d9061205b4162857283b314fc1b294b702b505b629f801b043e2e62045c0e101da14fc2ba808b06ca0b4c184408b839203b42ba853f07520f3443e9031011503b629f81c9075203b40e481d901c232ac51582d302d9076629f83a901c20724181854502fe1fdc1fd81d905a60c241b583eb080a4bb407a80fb09e61bdc0ea811b03e606720ecc53f01db087c00d899f278215ca070c0e101da15ca070c1c9043e038400d83c10766267c29f40eda78a15d41e081c90a7e533c43e802b2062479c09040e18392038429f80ed059a0c240ec812103be021c2c3873b07ca0c0a0efc3c106120fec1b5898903be13cca9c8f5e83b30fd4522826081db038429f857501da0d94166830881db14fc35381fd0aea0f041d981d90cca54c40d380ed04fa4fda076c3b301da0f249e883fa83b3072429f86a703fa1e542ba821f07820ecc1c383bf24f6514439d874f0dee0c7498b827e81c30f041d981c90ae60f0412f821f0a7e07642ba808b125224ac4968931109621a442c87ed07960ccc198832f01c208dc9f4408ba3ce022c18e40e185fe1eea00ec7c1003902260708705011208249ac408983ca02240f289fb1aad082640b887f2a3502260e1808881c3337466685410e0a0eac4b281e4815f0eac1da838e815b0ebc1d483dc80af015c0fe801b015a067c08189970ad20384156928d0d9200b2056d0c103f9015e0fe8103003602b402b83c4815b02b421f85550a1e25dc25e80af0556067cae8894b0921081e25980a51acd02be0568555117a143a056d0c1040e0f14287843f015e0e94105856b140a21f443f903110ca205c9ac84bd015a12448f1874f27ea0822105c207087e143c86083c505920e741a284bd015a028424842078206015a0fec1fd0606006c16b81fd00360c0c21f850f06860d94167856b0a1e10fc1d481c107960aac43e855f054a53f20fec01b03fa004c29f83a9060e00042ba8503047e11520fec0130aea1ef4105820703f9082e009820b07f60b943de80132bae00b4a9e84f2847f14fc2d58239a4f6087e2ad802b0241006e10f82af0036124c11c806123ce24c43f6821f055e10d40258a050179006e00d8239847e10d40e08459043e0abc2a2861b07d20e2200dc02b08b2018410f82af04720df421a83cf009621f405e89632642006c161423980c210d410f82af009602f417283a51e6e281210fc2390392087c0e94141874a050211cc21f017a0ebc0e0806101b210d42da83cf0f1e21fc40b935905864bb48c481550485087e0258061086a08fc177821f08b2091411c95112652059439d91bf0706481c998421f8096087a11cc04b00c208fc4949031047109160258061047e208c81a8239a40e54c41dc8388844f11f44fc8028843f07040304141818227d2005c141086a052c1c78227060a0704005853f07a60a0483c86ed0efa41e4388855112ea301410f82630119050621a814b071e089c0a08304844f07042da853e840b00ac0e441bd809606f20ddcf550962140474441918a96004a040c5490101062e18e873b2315056e015831c827b188454741078b02527207cc2fb26b21372072c53f09e608140a983fa8057070c01580f90336022c0e081070a7e0f4c0c583dd0056000407281810ace04f426f81531ded041e0c8802b82b64bb40c5808b038200040729425075200ac17d83fb07aa14941e98743044e041c93d80b90a3a56ea015c15b25da022c0e09425044e00ac176852d12ee1372015c3a900020f34015887f0e9a138a015c3a9079a21f443f802b102e06ea113c15b25da022c0e0800101ca06042b384c7220e482420a86e909ea13bc0a485391071056e771839325da022c0c58567033e3b1c0ad40f9830203e40ce419181f2062c072808b038250940c08567032215cc17d82ed07a60c6409e887f0e9a13720ddd35909ad06461d4818b0116070400080e50302159c0cf83cd10fe205c81e81bb060e0fec83b9359032106ee1d483cd10fe205c1e9813d0942041c05c95bb260e14e42a184670cf212f2083c3a9079a21fc08382e9017504f6883920906a213d486d847509021f2473e410785d21284235867d027903e60dd80fb01ea0704045818b0002075407c8107044e056a083c08b0316070400080f501f6075406a9425030208e417b83dd020e137c4719359102a215487742398116062c0e0800101ea03ec0ea80f9044f022c0e0814901ea03ec0ea820507a6000407281810f1e052441c8539052a012494d420580022924279418b83820814025853f0316249c28d92c28317081404581c1030215d42d5818b0a3606720c5c1c101160c1ca1285730002062a102c08b0382000410292ed1dc6066c1c6838300960c9429f83070b561bdc1e888810fce1de2102c0832356022c0e0942501ea08e42cb809d05fa000402585b3044e14fc2b983070012183c4418847048a080c1028a750ae90646181888909e5062e1d483c910fa40c4a3c87b5128e01820b6c53f09e60c244c483fa82b70f7428984df12ee10ba0acc51d20510396045818102ee0394205856f0a2e149c29984cd052a4bb484189d681cb022c0e081c3000206040bb80e51dc60e341c183931286414c8d18395064603e2072c08b0382070c000818102ee159c07a82392356133c0c587d52b661204072815901f2)) (q (ReplayFast.packedGroup 6 0x37c564800500ca28441c040058012019c58e80df189a41bc1e7887d206200140ac87b6800b00240028d4703de323c34f80650956019c0e981e501be41bc1e7887d206248f418e90350e8605b4a938ba111fa36920f7c06703a607940048b1d01be41bc1e7887d206248f418e9035283200ac5d041d380ca158c00480051a8e26e403240df801200140f78d4701be07f45d0855f0752074a0fec19f001207bc0028d47005e01942a4867d07520f3c43e887f2062205c97a808101720344ab4851d0a861ee469b8689099612fa0f7c3ab079e21fc508806483a723341648c8e81bf037c0338009163a0014030806504ca218c5898d3303c9037e033806501be070c55240df81be05b4032806700122c7400280610a0607943e1820d05a60d9455c40df80ce2bac1dc8009163a0eac17793d280130ea4047806500ce074c0f28009005b484425b867923761f04016854b0ac6037a004c00500ce019458c8b9d0abe140c466816d19161c3443e800906322fec4c680bc83a723d403241a5a0c205b2062c49f03ea11b40f7931e81231e3c83c8685077a0244236400580ce019435380c50456001430b82de8123119c068808507290016062806700ca001455280911592069458e8905048207920d2c067000a2a9441f8064800b01941d483cf10fa1c340d283a9079e21fc40b887d206201940e99569286603141d483cf10fe205c03281a503a655a42a18b97093e158c441880710fa40c403386890916035408786ab0246001418e8215247a07920e9c0b901824c143428b50834b0ea41e7887f00ca03dc5088ba0821b48f40ad40c5818a019407b8b410c2e019c35382de818b019c03283a901ee0c5443e887f110640c440b8851100e074c0fe8563093e08245528b5126464a2c0608b970a3a06944cf87b902922d94344848b0b6209cc06a81f5021a1954041828503ba031448d866904b50316aef841501890826032849f0ac6019c30b815b00ce0194a26923d15b2305c0f293230f7e24e464341fd902e0ea4033806514222c745d08c4d0c2e4a2c4e48c8e83a70c5443f887d206203dc033806503a628445d08617191e51340ad41d3862a21f4818806700ca241434281e5247a0c740e980d12609074e03293d90b021a141de81558a92119c0ff839481ef0ea4512806481230de4032408f83860192033c1c700cb01940e9828700ce4f2c153406783a60a1c03280c10b660e94017806707a60f3c814887d10fe14742a19031102e05043db87b909fa0694136873b0d121c744a1814902aa0c7427a91530142132c4d8816d01fa116ca7d80f680cf074c14380650b66036c0f295d10512127419c84fc80cb074c2d9826900ca0a9c1de806701b60794ae88319093a21fc40b94d926b213f42e0871714a5019e0e985b3074a0a1c1e983cf10fe16ec048406583a616cc43181e50f2a0a1c025806502da019c24e875b1dae023a033c1d303fa15143ca82870096156c047955b03a616cc87e87b90d121edc39d886303ca09a400d806502da1e1c7bd87890d9a18743149367011901960e98065063a074c05085b280cb074c2d9806509fa0d7c2a284c71072019c0a483da83fb074c3ca82870d4e16d20e9c1d303fa05b40e0847100260a9c02980e3299e09a20fec1c108e2004c15385450c360fa413441f38abe40d481895110f6e48f40b2873b128a0c720f2c1f303ca2c6a0f9cd1105460ea40f98d45079e21f443f870d102e28445cf8d490c2e32344cf851d251655a462580b9178107ce15181f3173e07f4625921113f635220fecd1106f20a8a0f9c1c3054507960e382a283bf121c03980c520f2005c752810b09f507661d583cd10fa157c9fe887f102e55642a2886304ad04e629395ea81b71e5435380db126a015a06dc67903b21ef40f28139240a077c9b3808d0c3a036a0f2c1d90f7a0b3c0098191098210cc85181e50dbd04e63de81df03b22744a1b838507060e1c329808d03b604e41aa821b05b107a61c18385049a06641a941df8e2220bc29387a883b3077c3ca86a7126a015c3de802d286e07640f2c77f070a0e0c1ab41df8f7a1e3487d871b0681076638d81e883170afc13d4181a346571a0b6c18119be05b40c58cf682db14840b688f519e905b63b6816d185e07640ef83d110fa40c491e8cef0a420ef42a585810d0a41e4386930508ce2e0406885d1162a067c1ca879f1649077e290816d185e1db493f8941075233b41e7854310fe1a1440b9593260907660b693d9185d05b63b68af9299e21f443f9031102e48f4677816d24fe237c9918cec82db533c43e9031247a33bc0ec8b8102da13acaa841d9a99e21f4818923d005633ba0c5c315143214820c0c1c70a4105b624f852081db004c2b583e905ae0bdc2b88d850035039617e81d30391038607e8210818f012c0434059810e016402585250eda0f4c28986a710c6015a02cc1c90eda021c02583d30d4e015c02c86ff07ba1e942ad802b07c101663b6808707a61a9c02b87950f92012c056800103920384063831d0a8a0162063c5670302031a070c795037a1e9428e8404818f441c32390db1fa5021e04381c88117031c1114087810e0384072408781ca14fc1d4808b0002021c39d823881cb14fc1d4808b000208fa070c17f043e0fec29f83a90116000418380e52ba2062c93d408b81da) (q (ReplayFast.packedGroup 6 0x27645d4923d1745026e1d484f100ee0ef41e78685120a21f443f849f260a502c5d49031102e02e40688395247a55a45d1851d13b101de5d583ab130213c2033c1c709e1017e0fe875d01dd004e2fb95ae8023004c02f81c105560fa4009805f073a00442a1821d299e21fc40b83b30352052443e903500ce12449af81651b0d019e02f8013043a0fa41ce84a3299e21f4818811f0951017e1f48077003602bc25d82cf05ae004402f809b05ee15c42a0917910820f3c0a4887f102e019c13e9568813701dc00d84bb07d2026c0a481c10146117c21e89b30256195440a94231435028e057940e8137017c1f48077003612ec16782d70022150405b809b0146070405f80cf08be09e422e40cf84be02bc2a08067085e47c40b48916817f017c1f480110a8201dc00d82d7059e02dc04d80a3038212ec9d980bf08be125c2628169102a22ac48b9307136635e482a80b909b21954235919b043102fe1f4805f0022150403b801b05ae12ec05780b704be019a051c25f015e12ec0338512813702dc1f48077003602bc25d82d70022017c19680bf068e026c21780cf0dfa47c448b891d10aa1f9c936837325f21a2406a917d092d026e03b801b05ae0d1c19683e90976026c8cd80a30b120462051c6d1180e11aa04dc3e905ae0b3c02f80a30976004426a85e7064e1c540f3809b20a6038c6b4937b0275038e25d82d71cda08c436980e88137003404d82208147028c0c488cf0c6a466c92c8e6c817f12ec2a0825f015e019e42083cf273e195443f86f7017e019a05bc05f07d201dc00d80af05ae00442a0838f069a357c1bd80b707420d9420283cb0dee06ec43f40b7871e02bc0e0839b01c60f3a03bc3e9016e01dc32e838e81d3004426a805f07d2049c2e780a3013611ac829832680ef01dc0088541076e1e7448b9031016e0704935845e816f01dc0e080110a820fa408192210aee20441cd4077802215041f4807703820e6c32e884108bd01de1f483b70022150402f8077079e2104910939f10fe19542b886f7102e0b2c8bc9569029202e425180e908d501de00883e9071e418c48b90350cba10f4980814d02a2111c081847a8023004c1f4801105ae006c164801105ae006c0e082cb002603b403b821d05560ea469d407780220b2c07683e905ae006c03b81c1016e06d422f40b780220b5c00d82cb07d203b46c280778382040c2bb838f05a20e6c1f9855d073e12d2027c24b0d71004600881c1067608dc26b84df06e2137c278801303b212f2008c12d046e004400987c8802308dc02784bb00be0fa40af8fc9019e0bbc08d819d002204ac08f818329f202dc014404f87d2017c10b80770026006c12887cf020619140278fcd019e0bbc91f82db04860e3c32e828f203e123c0bc813301e204a49dd42db86e211146c2855484a30d341a18d85068d033e2bc80cf068d08de128805f07d2004c0e990a7038212f426f837f09c608dc27842c985b6137a128c05f04a2004c1f482c90036429c16dc4bd1b0a0dfa128c05f00260fa412881c105920ea485383cf097a038c278425187d2017c0e082510593429c26f42518d4e015c05790a709e2138c19d853d0aba05bc9fd8250819f15e406742c384963ffa160c563010d0afe1ef901a8563068c0d08596855f48d458342ad87ba234c1ea42a7883a1842152c41d0c290a8e20e8406800b18340024295892a0012144c42d00090a1e2158004850310a4002427f884e001213dc425000909be211800484db10840024269883e0012131c40300090986200800484b710c400242578c1e0012125c6090009009e2a68026844f0f0c113424787761222122c01f06b907be2a781ee822b045419b4243843a2c42120c50b134508fe2e3824683230644acf42398bee0ac211bc5450c35088e1078530843f02649c140e581ca0bea10bc2db07d20b7a106c0d9010d082e2f788e8841313441ba41fd862603ba0f7c71726ed046608c8453000907960028645023106fe0df837501cd077e00980c6832306442a580c683a712bc9d941bb902e26cc0a490a7064e0dfc8cd8216835b014c04341a5893204820b6c451037600120aac41906f657441c7413b889a572c00240f7ab520012047c053018d019e4288817035901962a283b70dfa47c4262891d124222bc3f584db03560f8c5354005811e0014033806501ee344c09d8b8903ca1e3c21d8547160a05543e085811a1e51ec63c856303fe342c3a091f901aa121c98f86a30d42077c87f4155800a4c0c21d413b800a23d421d40f7800a10ec04789fb1711019e002843b00ce070c5c4408f800a070c21d4067800a34240328b050876157c0338d0b0ac2023c0f280f71a261bf401791ef04ca3f5448b8cb1187240d481893372832479429a81a518f103de00280671a1601945828d090a8610ec06f8d0f28f631e424f870d102a4a2c51c8c39077609ac3428a5d02a9037e2b08932811f001421d808f11ea344a047c00513f610ea033c0050876019c49488231119019e0028d0900ce05b40328b050a86205c9458a391872023c0f28741246a47e468980dd00b631e2047c005102e28e41dc82ef087604ec9038d1280cf13142af800508761d3c9b0816f1a06209434490990a0a0ffc2d84065800a071c21d40098a1a0c9a002c0f701be001400485452052023c5a8400980ce) (ReplayFast.packedGroup 6 0x434994405b89be48440e88b071a3251ec63d87bf1a3654446d280d5023e016c670816f1a2a0a7414a824b0f7e158c2a5931f093e023c7198090823f137c2b183bd0a961da424f90790d0a3c4c982804d28360e5408dcf03081e4352086d23d0e86345467089d900a103e606480f9160d041e2af931f0e1a1a24401908b0df2044a07cc06709be4d3468e80f911ea346a07cc0c1052a209c06a84df04961b6c33540c98386137a01cc4cf007102d650a8050814718ac36686c104ea088a028c111093e010e0c380432a4204440c3804302ee42da021c111030e046c09c804323fe105c3ad949d288a023c08f40438222046c09c8043030e0554177805101f213dc3ad92cb0192028c0c0819b03061e0c05a40f9822204e40c3810d0f8e041c1dd819b014501460aa80510222046c267802902721334293894d01f2041c0cd81e90145041e17781110272010c0c3816d0306141c064818080a304440aa85bd05de046c26780290272010c0978565030e029c0e9819d02b6014408c808f0372041c28380c880a3014458a91a30162193c98f82b320ad056e3e3824703c90556021811b0a4e14cc2b28167099e00a4088812f030e26ec05887690a0e06748b18358827b30a48f08c528237061c4af813d0236052e0d18141834200a209ed3030221046e088857f005e2242021ced7030e0444263895f0a8e57b408d802f2256068c01481d500860672097c1c702230044102410d8c8a02bc07a81610c7903e604786cd04ea04f207ac645015e421a079c1891af503360238394817703bc0c840a38ac24b0c7bf81c70b020114129816a80bf2b4c0668121158e017c1d480a31596021c05d8a9b0abe140c5148ac5158603cc560899f00c21f0456a933523e103ce05d8a9b0abe26344e78ab30e760d9a051cad3019a048456380870146237c561831910fa07cc0158a9a8147033409080f3010d017e04380cd0242028c565805f01e72b540e181b11535028e5698ac700be09e456a405f819a048456980a315962b1c04381c3153628a42818ac3158a42942de805e81472b1c04388b91586070c54d80a3063103365638ad30e82031e1d481508177070c04340538ada009c296403786ea527a018c19f0ad2128401b4027817607040438053085e0f4c01880c707ba0ebc013843f0a8a41dc01089210cfa1faca1781aa804f014c0e0808707a600c433c92ed0942009a05dc0bb0382021c029800107a221fc06380ad00560c7446982ad019a05540a093c105d903361bb803081770704029808707a6000401883d110fa40c405d81a70cee199205dc1c100a604342aa4053817600c40e080f501b6014c07940bba78200c40e080c7015a021c07a80bb019a03040f5838e81774f040e08087018e03d406d839d087e15ac05d8380819b05fc1e18545260e205440b885510fe015417b838f025e033207ad3c100620b9c0e080870b6a08348c4854f05ba25d41de87b10cde1a040fd81db29cd034e0a5838e806306f40ad83c301a6006c0e0808702fe031c1e993c125da03d407d80d5041a00ac18e80f9022215a43e5878f19920674018810f017203bc104846e806305fc0ce8569091e0a540189093041305dc0b3403181f603d49e0802b078605fc664819f0062089417a8c05044e134c3c0847f14c104460418111052a02942cb82f5006103e640188052062205ca2680f8837b034c0e091590419056e06981c12782021c97683d30b1e16640fd821b000d05462ad8a2281a7054408180a18d4e034c02b80c7039202841ee852500aa21f4818802b23ce0c72050c08701a61a9c02b8795037a1a9c06980570392099427180a102b5034e06380ad0392082410e821901a6056a10cc1c9018e021c05693c50412087400083c910fe205c07c9359028208644cb837e843b0004156815a8413031c04380db0432150c10483dd2052014c20c4219897a137c2a2902900a60dfa104c0c7015a4d6440b887f079e021c06d81bc811f023c0578e9883fb139c8e641e7874a0ec421f41bb8a9211b2057c1e70c5a06ec24f80ae83cf09642e381bb0c6603aa0ecceeb0ee23ba20ddc1bb0b02170c2e38f13037718b431887cc836b3f64745826f1fcd06b624f8f12831338bc12d8e3a8307160408c4011838e00420b4cb63129e2d3a075cfe5200e0a2474a408f8d821912029c053011e0704063408f8752023c1e281c1010e4bb42da84a10cfa009c1e7933d0979023e01581c1010e0c742da80eb07c9014e0d6808f00a60ea4072c3cf10fa50a481a941901c9014e1d482ab08c209940298067010e07c42da415f90c60dea076c11501d9002e17b800b039105460e08086829b05b42c08e951fe60a0480b413b852a092c35b4133893e527c34e86bd260504b6042956c8257158481a8b751b4904a627f9004824f027c1228596823f01b40b640f181fa020410485b081db1194366811881d33b6c76e826d1dcd038e75c8eb104da3aca069c42f1afa137a067c27104d6034a05fc6f10ec10086010842e815f036405740b7827200e2057c4a3010d028e0f9887c813753042364077857e3fba007d4bd001d013e14a804e80cf019c03b8b8a80cf026c033802d09e1026e5c584f10136071c553409b974e026c5a994cf1106201c43e903109e2158c03b9029018214743dc8689263e0354087829505aa)))) (q (q (ReplayFast.packedGroup 6 0x2d342ec9479169101663e38132800b0714088812f0312076c0958005172a2ef41d483cf10fe07fc40b806726b2150c5be81e100b1001609581db025e06240e286550366079440a887d11f20c54697947b052a321435c800503fe2fcc68e9323058a3112095c1df0caa0edc2a28d790b2a04ac48b41e5a06249a4095c6890255078698b8671140210540cc81690bda05b20efc1c50222004402586550a5d012e0258b9083b704bc0c48111002219540e98d7912461fb402a81d583022a8a0e9cab1048607461d481c9879e071e0a7887c838b04bc36981368387004417040fb81f63f647eb827b1fb503ee07d8fe704da3ffa07dc269050e3faa000c0fb0001041e0838000807300e400041bb837600020e0d5ed000102de05b8000825704ac000400f801e0002078c0f1000106f614b800080cb019400040c5818a000206fc0df000104e609c8000803b007400041b99eea0002040c081000106de0fa800083670a7400041b1920a00020d6c57b0001069e141800083130854000418392b200020c0c9fb000105fe4d7800082fb2f840004173937600020b7c93d000105ae30b800082d316c400041618ed200020afc9b90001056e4a6800082ab1c24000414f8e1a00020a6cf13000104ee98f8000826f4c9c0004133a6060002098d305000104be2b08000824f158c00041258a8e000208fc7c3000104460e18000821b12b400041038956000207fc49f000103de3df800081cb160c00040db8b02000206cc57f0001034e2a58000815f152400040ad8002158c2a483f709f5026e3a08150810f000425c8125023101ee000849f0a9219fc4e6405b8002127c2b18487057a16c2016c001005a0a7c0b9800100f60c740168b910d1e0a7c24f85630a924c1423392f3009a434c02d851d010e46ec45283fd21ba0a6a043c001093e0134016856325e6434c05c85490f1e287429480cb005207fc8ff83fd0e76444409387b529024b0a02dc001093e15242339305009a01ec18e802d053e158c97990d301721e3c50e8529172248bc4948817010e032c01481ff23fe016c1fe91110a86049cadf92c2810f0004016829f0ac6127c98292f321a61524233804d00f60c745c8868f02d246ec06a88a505360ff203dc001005a2e44347829f093e158c27c855b00f64c14979808705ba00043b48549093e119c3c7856327b2241483c8b9325ae1bdc15b81e300ce25ac0798084810f0004016829f17221a3c18e855b00f64c1424f80d50902432c0b4806d27b2241483c8b930dee078c033896b011e05b203dc0010d0a0a0c06a81688097012c045807a809700042b185490f2a1a9c043840b12e220cc35087c72a0e0dd450183ef0095021e00086a70f2a127c2b18549154600bc50e934d169e1514043870903fe40c498180670f8e09945b983b9262e06041cb808101361a241ba87b50e460c8204dc001093e158c242931f0a1205dc07e408b9422000203dc0010a921e545b1868f15461a9c49488fb289a48bc3da81f70aa6147439d849f011601ec209840b12e21a74538950728b2026c338865101430664208407b800215245518295005e01ec35a8a1d169e195498280d1019606ca045c0010d4e2e4c3e388330275021e000854908d23c4c05c865526022e541d4902680b3543402c8b95269a2d3a02cc001079e40a443e887f0e1a28445ae40578d0e014e2e185cb0f11012e000840b026100c62528000804f09b47f94021889e03da00dd0b7000100560a6800080171914057863c8003000400880868003012c08181c900020f7400d800b0d4e009c02b801505a60082000c0150206006c000800b0d4e4304013805707a221fc40b82d30159005600a90c100161a9c013805300ad00560188347002a006c217810300b100561ee801b085e111c00581030142009c22f808b087e19ec2a780150d4a1bdc069811104ae54dc24b40d38a9e129c1f68a55039502b69aa815f083100c6081800b0cb60b6200dc01b0096002c06d86a7015a079c0188057065a009c072810c8063002c06d80ad03ce00c400d40ad8036012c00580db078a014e1d5800b0063040c0f880a08037430400580db004e144c21f800b02060284015880923ce24a481e8d790caa00c2005c0530206002c08181c9023e006c02980ad0d1e16d406c87cd07260e0c013851301a6067c07f82fd02060a5401585690aa241e44ae833d063a24440b38137029e0672056c053004e144c00d80d3033e03fc17e80ad020616d43c7802b0ad20c748f4825d0aa20b1c54b411f8036014c06985b5077a03643e680270a26067c07f8103005615a418e91e70ab624a490088170caa1f7426f81e123c103fe029804b07b9014e06c87cb01b2040c860802b063a077c05685690056009c1e7887f102e21f481887cd035e006c8f3855b02a25134292811f00a61ee439d935902fa50f407f868909c604bc2469189122a1e22097d189269d043608682aa823f06bc00d944d25b2014a086c0270a1d03ee0e2840b053603ec07f81b7026600e40d6930503ea013423940c989be12ac4a68d1b021a032463d869f0e12137c818812b247a3452086c1c709bd032626f8b07283220a4064892f1a3212ac0868d1b0abe48f49118d1519c22584028410d936a137a064c829125e49aa02dc0c900ce4f642af84df0f7e346c02d8829125e) (q (ReplayFast.packedGroup 6 0x32c07ad393143a005420b802881d7040c02780af25e903960668103015e013c97a812f026e040c00894c52971037e01a8118819b00d408180b701d603640818183006a1b6408c40b7825e02dc50a8136816f00d454440b5a3be1a0a059c0b5015e056c05940b580e600d448a81d70a460d6c3c48127005e0212059c011016600d4088831d016e049c0b0816903120354344855b23ee02d45de40b78222004414a812702c205a40c480d50d12156c8fb8ab1016b485c0aa40b3833200d4008831d025202cc2fa81688167004418e8129015e0044023812702c205a40c4806d25aa505c01781110a6e1bbc3b580b30ce2433a059c06d015e11b406280cb12de432a054c1271ad605a2035c0a1003606b408b806a814f4e4c0268130814724ec09840a1815e03fc23340718262020402683fd0b26163c4f784d280d71aec09d40698bda002a02ec12701c900de01b8fb280b300bc01c811100870104057816108ce01b486585c325aa03c201cc1b500723a1c1348e88807717b40b44039836a09fc1448fd6806f3f041368fae806b00440cd8199008600dc04e81c10a2e56cc01c85330a6a133401a805900ba02842218597009e01a47b58f9b0d8e3bfc2fc9487069e00ec196913904e208a48848fee80d3466c06581ba80bb00dc0088043013a011c03584f90336066401b8011008602740e0823f006a01640388ef50886013c7d38f251f4a3e7c2d780690bba1abc02e82a3112e239c1538369054901c602c81990022010c01b809d2b66133429a85330a2e070411f8039008e066c27c8bf900e217e4a43834f014e00a4196913904e202a4884832701463d147858f7700d204d405940a381463bc4786823b061a08ca051c5dd00ba3c647a4803b04510176034805c80b300d401b81990022010c04e81c1047e066c27c80a31f1e3bdc7948fb31f8217e409a80690bba0cb402c40b3a25e073401d89b6814700d40cc804300a217e47c740a1806e0044021809d008e01aea0b8160806b00440218037013a06640cd803500d63eca04ec04700e610e4053406b808e04bc27c806b014e2a1c039823f20a63cd477f8feb21f23fba035c4390d8e3cd422b8efe806b00dc02380430332066c27c83ff00d617ac0e0823f006a3ca47a28235013a110c151804f1e82225c7a388e70b5e1abc152409d9e8a3ca41ff81c100a2468c829827b06220c9c7a0860701b61e3201ac03703320ffc0e0823f0bd601ac0cd84f9006a102419a8203112a2264195884302ea455c09a8aa8806b00dc0cc83ff038200e42f5806b039e010c0cd84f91dee04d404e82a30b2e226405487e1006a00ec75689191ebd027611f8fc104f63ee406d8fc8812f13a441d821280bb04d402cd1030545010e021803781fe00da021c0ff012e02740cc804f008656cc01c85a9005202c40b04043814a02bc09780e5005e025c0eb92e5009e010c028809d03360444008808303fe007409882b72346133c28380b9064e00a43c4815d0162032c3e380cd074604bc245868900b229b45c98d2d052a041a02cc3cf10fa21fc8188817027a07943dc8159155d010e0528051012e02740cd8111025e037c0af810303fe013c017803707fa468c0eb90530c8e0c9c78884cf0b5200a405980cb03160b341e34037809e053200ec12f034605044484003808654140218003235607fc027812f003a00dc2f786190dd203d497d84790322016201bc01d02220044027812f0a2213340ee87c5006e29c40984037806e077202cc0a5030a0164225401d803a010c00181ff00ba02842f785c50c86095419340a1825e144409c86c12939017600e91ab009e04bc30f8479041e06640c2844b00b2144429a8139099a04b4360808d19d2194a02cc12f0a16171419381a31da5010e001812f032a145c2f78478800707fc02781110086061cad980b70a2e130c29385350e7601640cd844b07c611b405a87c703221bdc05c814910ea019c2a1800309c101662de8187235604bca8292c32916165c051863e809f04bc0e28005009e003c26394ef29464d04017812b08c6066c079400f83be19fc342878f015e0714088801100b214d426680ef037e10540b4805d06ea194428b80a1001d077e09780af01ca00140e287c683b3076476a41a3815e068c29b41dd9502002a0edcdd31e4504ae097800b01ea2b7202cc0af000a0714008812f152a01640178537143a068c4098029082a002c07981d70082006a02cca95015e0014008812f081625c4878856f22ea204c2fa81870c8e088a027c5cb000a071409780af02661e840ff955f21521cbc2668f0321e23c4400580f2801300140e2811100221954097804f15462e4c02c80d301ca1e840ff86850cfe00b45c58b4f16c6150c060928b0256205440d8b7f2062214c3a189770f6a0a145b9868903ba002409d412b8086527c37a8374809f00140e28655025e013c3ca87c701ca14e4420404f800a0444008812f009e2ac41d480d301ca1e843d181ff0d0a19b4553805f0a86533c43f881726b2570c0d48a9f0172052400d8325064e466c17991a3014a02ec28a8410809f00140e28059038a044402781ff0d0a019ca2d8b58809f04bc06980e50f421e3c00281110caa0ea41e7887d10fe220c81888170fd207fc34280670a864c8c9ac956903522d6c5a580b90292013c220801b07e2) (ReplayFast.packedGroup 6 0x443c8fb90f30e6a03540b28487081e146429d400182220044000812100562c3c551923d24fa24ac06a90990076049c0088025006200ac09987c70002048458787410ab6122c24383ff031a2c1c4b5866d010d009609380110076009401581330f8e00040908b0f0e8202bc030824b01b6023c551927d2a6e035437b80070916121c83c8ab700d217dc00980c5202a02fc99781a6811f049c01d80110266036c01587c7015e067c048816b05b900ae09980f701f6090a000c011005600040d98aa280030004015c051004b004405780ff020200bc012831d0056250c0278aa3160e02d4050814f0302150c05c893b102a090cae19079158d00960088025011d0406008808f002206cc012812081f7004408881d481e300ec008806101e21a3c54e818115c903c62ad87b912621fb402ac01100aa074a076c127002200ec0188131010202840db92f300d6443c00f828a81d700ec0088111009e0c740d380d528ae026c55740e9824e0e6439840ad81fe02b2072c0f102c1038e09281ca8047034c011408580620212070c031236d0336018821e819300c440c40198a0e0062061c03b038502de22480fa816b03fc23640ab8076303a01ec1a10079025e37581fc812b00ec11e4087806208e2042c03b012901e6342896a80eb049c0c4406f9ffe036c80b406d806239da035c01128a9018e0b480ff024e121c057816d0072565423682bd0ca1007607f8127090e02bc73b897d07e215bc8cc85ef00ea027400e4047899e1334022c16901fe049c24380af02da00e42f685c7008a02348ba846c80870044021801a808b0134180403d8f221344040403782ee4e4a013cf030ba214dc042898a8043008401b819b01f6043418e80210206009c7858feb1fb6098c13080451eee01ac416904f007a08ac1268fa51182040201ed04f1eee07347ed803d01f600840818217053e011c89e82b501c603a405580630201011e7f5804723ae3e92022cfdb007a00841248253008a3e9410b81c31d02452c0e7829f052203a403780e301563d1409a8335012d01ae1858d7303da08ac13b81c2804f01ac7eb80fb01b6009a035c0fb04da05fa023c037008e08ec11a8f5104da3d3a023cf77045a3e92003c22b024e011c035807f010e001c0068079081e04ec05a806d00ef17342c5406d80d6011c1158127010e01fc03b80ff015e01b423640b581fe049c2c983fd01e62f72003c22b024e011c03580af000e10341f783f10076004410b82e1016a168486a82231e060be407040b5811a19c4a304087a242057c8924007805e08ac023806b00fe03fc057803b224a03cc040808708da3a94027841b21fe166c09d898b07f226c4003408780d6011c115807f0076449403b806d923239b2035c0ff015e08ac050846900d6021c01d916080d708ac07f80af08d202840238133024e17c43668ec9031201ac0494047816a05a40b0813301fe02bc11580b708da3a9400d804702da1dcc2f683f1041e03c432840478266004407f80af045602d405b801b1d4a00ec0b0807700da465402380c301e2085a061c24f1c7902de07f8161016e028401c8299022902de07f81110022058405b816d00da016c86540b780220584a62804d022200ec0b481270b8e17b41058641041e063c04080f1221e550453884d2816b058407f80af04560684091865508da028402680fd015300ec10b409d841e0fbc0174077845601da03fc011013901de03b8d6900fe03fc09385d721420ad48be407782c2463c0b44039889600e2032c77d00ca55da00cd31d00324982038c73702ae362426981a2801717c40054065827e020202cc1270a6d00ee0618059016a019401d84a7015201c408881bd00ee049c3a091f901aa03741598c8480cb00ec25380a9022206f403b80af07ce01940644077972a01941f38b8a80b302d4054807100ee34c41db8545016e4d540d58c430172016205bc111172602a40388815206a4f8c9b88c8301aa1a7c09d40b5807606f41d480b7079e02d443e40b7822202a403886a70752156c04d898f177e02dc2a2805507ca09dc420939f10fa1d2c3a385b72062065c3dc40b7977e4f2c5ad40b5a06240d40938800815302dc044c011063901c600880710582057a038c071011204440c08aa3155e047455340898076081c0444071811201c41ff803b0c72129c052811900ee156c0618b3929c20fb4593408f82222a8a044c03b094e0444044808f05822a8c0af8b0f07ce0aba047c089075600ec0888077094e156c2a280a9011e2abc91e874112520c5c05a40a983020222047c03b2ab605f2044c0af00ee090c55f83a91ade056c59c4077837a00ea038c03b094e02940fc403b820600ea02cc67d026100ee01d80af25ea1b4c099404180fa245201dc08f002201c401d81b900da02a201dc011016e01c401d80fb063a023c02080c320a60ff48d185930b1e1d840cc819b00ee0c9c0ae816f011100ee01d80710022119402c403b80e2030c0478259007640240a640a9a5aa049c24d408f816e01c40b680c30266023c05440c3823e04ca038c0b7015e030c0ad8070818702bc008801721fe031409980ed027501c60888011016e02bc33e80cb01a2049c0c1802f00e20684014807300f203cc047848a80e305340938071018642ca05bc12f016e03340578035005e07fc07280eb009a))) (q (ReplayFast.packedGroup 6 0x1a2435b80331201008607f813300321e0c0cc81950042010403180ff026600643c18199032a0084020915309961324022955d02c100863178623269e083c013400f800218bc311820f0042003c0ca934f004f009c1f8843702d20584aae80bf010203940a180bd09a5009e31d80258036024c050400f800218bc311820f00ea0094013914d033a006c05080cd0092003c35d91cb0275009e0218038804b000431d843700b602a2010c0050042145c21b814c80430a840028035014218bc311820f086e011c01f4019826603fc01d802f003200d4059802106b601cc00d80a121fe030c14c80248033036400a80f302320164013878900324554272819c804f2c54043802680b303cc040403b8266036407f8075007606640ca845308a201f403692a901c20fbc02c814b01021e4c1c580d70f1101660a1824109a61bac04a403f87e203dc0bd403b8266036407f8075002600fc2298451007601b4228845302ee067403a80e107de016403880970e6e0c7c48391dd0b0a0202038c0e10f1217ec3b5809d01d2036c154920b0095016604480650e2a01643c44065807a058a01dc19d02ee01b404480e100761e4402c80950e2a03a202cc73b018d00ee07083ef081e103404e808d01d2036c01d92e100ca1e2201fc0a5015200fc03f805a807f00d4099805301b203fc05b80a501520ac404f8099033600fc03880590732051c108403f816e103404580a501520ac404f80750a6600fc07380fd05720514146801a807f029405482b10d4200fc24195e88117461c045403f81f20254056803e81f31bbc9308ab50ed5022e74e808a80e303f423f8399028d00ee0938070804f049c013400b8076002a008c01103b503de09381a281eb00ec0ee4069807601a2078c01101f100b6008802c819f00440674091824e0242062c0110189000614a800081d700440db40e9824e059a071c12717b9037681480008127004404940178022005a06dc12705e1035e0938200819700448dd40c9a6460002061c011024e4bca060c10b000102fe00892d4817b00ec88740b18076447a056c1271e0502ae0608000811f0374000408b824e122a041c10f000101e6084800080d700ec68c4061807633ea02fc03b1721015e01d80bc809b00ec5ac404b8076004416e402980761f1a00fc013003e03fc0938189009600a40268007030202aa014c04b005200ec000886b19490136093818900960b140c0803b18ca071ca67404b824e00ec07f8189177a00a61d5808b0fb5007e01d801303a22eea009c03b00262e4401d813303020d8a009c01f0052004c000800728f62fc41628c82802700a400f80131886012c0008055029e4f9468d404b800200ec62180c10f1e0a5407f947b029e209c6418803102a035408993230276020c68d8069023203cc0564029824e004c07f8188803f004c5c980f70265004e0098b95003e0004008831d0ab64d345a7800702aa2cfc818922f058a2d8a00fc0110076012a009c001030234c4117947b190a004c01a81e50366205409980d9024e00bc027800703fe04c40508bf3143a34748d180b92b2a01342a1810500522bba009c011000251ec642831d01ae04cc06c8007029e2fcc401881529ca0b1487a8c45072e030413380e90292004c00f829480270004413811301aa020c09d81610192004c0ce4053814a030a01fc031011a19c41f78a54805300a410880b10375003e0658671007a00a2000c011007604cc007806100a61f1c02a803f0cfe000201fc12700221e3c07f80af007e4b4404880c4807f00ec7178e3f0d561abc72180691c750006008803b001e000409987c700aa1e3c07f86850f42017c1d3803f0102454c0cd80eb00b6002c079403f8076004400081330f8e1a1402f83a70f42003c07f84c9099606fc01f83f901fa03aa01fc01b007e13d202ac03b026603fc9b7807b12d60fb403c80e30f4207bc27a803f037d014e099800f01ee014c00f8011000e003c1ec8abe80a7003c017894300220484088813301ee000407880530022001c16281d303022a62029c01100020ea409080af018a009439d8150804b00ec093813301ee05e43ef80ff00a6015c1ba91752502122a00fc0a50191003e02a8111004a007c09380ff015e00d400780a1026202e406880cb00d606cc01780f480d700440008067153e150c13295bb15620db40d88aae803f049c00880ff015e00d400791bb014204c40db806b009a121c14d801f1216058c043c5090339015609380110076009402a813301fe02bc00791bb014204c40db804d090e0a6c017893b272644ac0c8823c80ab04cc07f80352356003c09880d1019600a48ff841702da1e0400140258222049c0088001026603fc0038121004a019c54c80551536021c0c490790d0a2abc37b81e2810f00ec00880010266001c54c80551536156c0308ab10756267c54e8011000e0b1454c4055807600442ad8061074e533c0a8809b133e21fc39d874f155e2a7481e8aa101ee21bc5098ab0804b00440008133029e21f4a67802500be060407b8ad4804b0094000814f10fa0154093801101fe062483c8685014204c42e8804d127600ac06a80fd23f20c6c0d2402b824e03fc057848b090e046c1ba40258076049c0088001029e21f4a67812101fe03c40c4805f20f21a1405081310ba2032c979893b0d12) (q (ReplayFast.packedGroup 5 0xa4c5bf400b8002002404481ff00ce013c00786e4801300143a0800381fe0004002800b0012001c0ff803500ce102c001897d003a2dcc1f184c3075e1c040a980188017002407f801f000a00040578089000e0174014805500ce35f42a184c516e6002c34487b31252205c45680c9169e41e434286f713560532005c00700020eec02a80af02d204ec01680db081a2d8c139850d09d9002618a800510fa40c491e80890f6e147443f8817075206ac05c800101fe00240984007800e007c0028001022202bc02e800b00ce008402f854300520374026868520f21bdc0b880890146037a005c001022207fc044802100be0ea400280010136017a003c01f001500060038011000a00040449339015e031407f8161027643fc006801700e6006c0b980c101c601da000c01f000a04cc01780ff015e07fc07a8029006a03cc028804f01be0054040813101d6105489584cd127602ec01280010046015c7488701002622f40304025800a4014037876f2005008e03c825b1dcd004600380530096007c0998023004a1e8433687a30caa01ec01880d3004e0154027802b02c204ec042840f0162162c00d803d0066004419f80d71af601e47174011835e064c0ce80490022019406782ba8067007c00280330eca0762019c33f1b4e035a015c0050062013c99c8088804f008c012807b0062009c0b4813b081a03bc01e92a901f9009e1ba803d0062174c08c840f09020fc4232859c804b001400f81af004601ec018878f01d6032c050816102760a6c076808107e202c4812802b02b9008e00f80290265000e00f80350816000c0364007800e04ca010c00500020b0a003c005003e001c057855f00521a141de9079014202d42e880d1004225ac0d980890e8248f493e892b01aa023c84c8161027600ac1ff840f017a063410880230bc62f2a010c01f000a02bc0148685016a03440509079077a03fc1ca809103fe02243a0927d1c92035478d813a803f1db400240198a8606a490984e08017002c0348168802730ec078806a800b044400983a9000a07240094005800a004c00f83a9003200041e7887d110640c4403802116b602ac06e80830a3a03543dc868902750086009801f000a0ea41e7887f102e21f481881330052001c5a280af0d0a02d416280b905d62dba00cc013026600141d4802900aa0f3c033887f0a86205c06e956916b602e43428130801f02e40dd400581fe04cc00c87810f06003c0028021032a4d04012863b0b4a02a2012c0a701410086002851722de3abc52a8437006d003e009801f01fe04cc00c87810f06003c04480210252009c31d84370049009e30186690276) (ReplayFast.packedGroup 0 0x8880ff000a00040018743000e0024044873b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38295 : (runProg 6 (evenMask 217) (s38295,get4 s38295 0) p38295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h44 h63 h64 h76 h80 h88 h92 h96 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s38295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R (R Z7798 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z934,Z4450,Z934,Z934⟩,⟨Z1773,Z5398,Z1773,Z1773⟩,⟨Z2626,(R (R (R Z6508 u44 44) u92 92) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z139,Z3616,Z139,Z139⟩,⟨(R Z1116 u24 24),Z4695,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2022 103),(R Z5538 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2778,(R Z6833 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z347,Z3832,Z347,Z347⟩,⟨Z1310,Z4846,Z1310,Z1310⟩,⟨(R Z2210 u44 44),Z5698,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2962,Z7261,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z545 76),Z4216,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5248,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u80 Z2481 80),Z6008,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3083,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,Z4502,Z983,Z983⟩,⟨Z1821,Z5433,Z1821,Z1821⟩,⟨Z2661,(R (R Z6574 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u76 Z184 76),Z3665,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1160,Z4772,Z1160,Z1160⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5578,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u103 Z2829 103),(R (R Z6952 u44 44) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z388 80),Z3878,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1354 u92 92),Z4884,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2302 45),(R Z5739 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2986,Z7323,Z2986,Z2986⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4266,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z5275,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),Z6130,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3195,Z7606,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1010 u24 24),(R Z4536 u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1856,(R Z5460 u96 96),Z1856,Z1856⟩,⟨Z2677,(R (R Z6636 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u14 Z261 14),Z3741,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1193,Z4799,Z1193,Z1193⟩,⟨Z2076,Z5612,Z2076,Z2076⟩,⟨Z2871,Z7059,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),Z3986,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z5198,Z1380,Z1380⟩,⟨(R u45 Z2335 45),Z5780,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 Z3005 63),(R (R Z7370 u44 44) u108 108),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4318,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1590 93),Z5314,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),Z6272,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3304,(R (R (R Z7712 u44 44) u92 92) u108 108),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1050 29),Z4652,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u102 Z1966 102),Z5501,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2755 u38 38),(R Z6712 u64 64),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z317,Z3794,Z317,Z317⟩,⟨(R (R u88 Z1253 88) u96 96),Z4822,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2161,(R Z5656 u96 96),Z2161,Z2161⟩,⟨Z2893,Z7140,Z2893,Z2893⟩⟩,⟨⟨Z505,Z4030,Z505,Z505⟩,⟨Z1415,Z5223,Z1415,Z1415⟩,⟨(R u109 Z2409 109),Z5863,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3046 u127 127),(R Z7516 u92 92),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z900,Z4397,Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5359,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6408 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3327,(R (R Z7751 u44 44) u108 108),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3401,Z7804,(R u1 Z11 1)⟩,⟨Z953,Z4462,Z953,Z953⟩,⟨(R Z1791 u39 39),Z5408,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2645,(R Z6528 u92 92),Z2645,Z2645⟩⟩,⟨⟨Z160,Z3620,Z160,Z160⟩,⟨(R Z1121 u24 24),Z4700,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5546,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2787,(R (R Z6849 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z360,Z3849,Z360,Z360⟩,⟨Z1317,(R Z4853 u96 96),Z1317,Z1317⟩,⟨Z2230,(R Z5710 u96 96),Z2230,Z2230⟩,⟨Z2968,Z7268,Z2968,Z2968⟩⟩,⟨⟨Z550,Z4234,Z550,Z550⟩,⟨(R u93 Z1487 93),(R Z5258 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2496 49),(R Z6026 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7565 u64 64),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R Z4514 u96 96),Z988,Z988⟩,⟨Z1828,Z5440,Z1828,Z1828⟩,⟨Z2665,Z6588,Z2665,Z2665⟩⟩,⟨⟨Z194,Z3691,Z194,Z194⟩,⟨(R (R Z1169 u24 24) u31 31),Z4778,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u103 Z2063 103),(R Z5587 u96 96),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2841,(R Z6958 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z392,Z3882,Z392,Z392⟩,⟨Z1358,Z4889,Z1358,Z1358⟩,⟨(R u109 Z2316 109),(R Z5744 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2990,(R (R (R Z7346 u44 44) u92 92) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4288,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5295,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2519 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3205,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,(R Z4540 u96 96),Z1018,Z1018⟩,⟨(R Z1865 u108 108),Z5468,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z6646 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3760,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 Z1231 88),Z4803,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z2115 109),Z5633,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2875 88),(R (R Z7088 u44 44) u108 108),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z459,Z3999,Z459,Z459⟩,⟨(R Z1386 u31 31),Z5208,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5786,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u63 Z3012 63),(R (R Z7380 u44 44) u108 108),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z4346,(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z5329 u96 96),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2552 113),(R Z6292 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R (R Z3313 u96 96) u127 127),(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R (R Z3313 u96 96) u127 127),(R (R Z3313 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1065,Z4660,Z1065,Z1065⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5510 u96 96),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u102 Z2763 102),Z6770,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z326 u39 39),Z3800,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u29 Z1266 29),(R Z4827 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2179,(R Z5660 u96 96),Z2179,Z2179⟩,⟨(R u113 Z2921 113),(R (R Z7155 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z525,Z4034,Z525,Z525⟩,⟨Z1422,Z5229,Z1422,Z1422⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5958,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3050 u127 127),(R (R Z7524 u44 44) u108 108),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z906,Z4405,Z906,Z906⟩,⟨Z1736,(R Z5366 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2590 49),(R (R Z6422 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3335,(R Z7775 u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R (R Z7819 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z960,Z4488,Z960,Z960⟩,⟨Z1799,Z5415,Z1799,Z1799⟩,⟨Z2649,(R (R Z6542 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R Z166 u12 12),Z3642,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1133 88),Z4709,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2047,Z5566,Z2047,Z2047⟩,⟨(R u63 Z2802 63),(R (R Z6866 u44 44) u108 108),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3861,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1327,(R Z4857 u96 96),Z1327,Z1327⟩,⟨(R Z2236 u108 108),(R Z5714 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2973,Z7307,Z2973,Z2973⟩⟩,⟨⟨Z557,Z4242,Z557,Z557⟩,⟨(R u93 Z1491 93),(R Z5264 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),Z6070,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7582 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,(R Z4527 u96 96),Z993,Z993⟩,⟨Z1837,Z5447,Z1837,Z1837⟩,⟨Z2669,(R (R Z6604 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z221 65),Z3715,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1175 88),Z4782,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u102 Z2067 102),(R Z5598 u96 96),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2861 u64 64),(R (R Z6994 u44 44) u108 108),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u88 Z398 88),Z3886,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1363,Z4895,Z1363,Z1363⟩,⟨(R u109 Z2321 109),(R Z5750 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2994,(R (R Z7355 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4295,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u29 Z1507 29),Z5300,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2524 49),(R Z6192 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,(R (R Z7696 u64 64) u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R Z4545 u96 96),Z1025,Z1025⟩,⟨(R Z1869 u108 108),Z5490,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),Z6660,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3764,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u88 Z1239 88),Z4809,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 Z2128 109),Z5639,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2879 88),(R (R Z7100 u44 44) u108 108),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4007 u96 96),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1406,Z5212,Z1406,Z1406⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5843,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3023,Z7492,Z3023,Z3023⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4352,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5340,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2556 113),(R Z6360 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3317,(R (R Z7729 u64 64) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4675,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2008 103),Z5522,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u102 Z2770 102),(R (R Z6799 u44 44) u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u103 Z336 103),Z3817,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1286 93),Z4833,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),Z5667,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4190,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1431,Z5233,Z1431,Z1431⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5980,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3056,(R (R Z7539 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨Z923,Z4422,Z923,Z923⟩,⟨(R u102 Z1751 102),(R Z5370 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2604 113),Z6432,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3351,(R (R Z7780 u44 44) u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u65 Z25 65)⟩,⟨Z970,Z4496,Z970,Z970⟩,⟨(R u103 Z1810 103),Z5425,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2653,Z6556,Z2653,Z2653⟩⟩,⟨⟨(R u76 Z176 76),Z3651,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1137 88),Z4768,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5570,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2817,Z6918,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z384 80),Z3874,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1332,Z4864,Z1332,Z1332⟩,⟨(R Z2240 u108 108),(R Z5734 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2979,(R (R Z7313 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4248,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1495 93),Z5271,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),Z6092,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7590 u44 44) u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,(R Z4531 u96 96),Z1003,Z1003⟩,⟨Z1848,(R Z5454 u96 96),Z1848,Z1848⟩,⟨Z2673,(R Z6628 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u88 Z1182 88),Z4789,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u102 Z2071 102),(R Z5604 u96 96),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7016 u44 44) u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z3950,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,Z4901,Z1370,Z1370⟩,⟨Z2329,Z5774,Z2329,Z2329⟩,⟨Z2998,Z7365,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z757 80),Z4299,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1531 93),Z5305,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),Z6244,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R (R Z7705 u44 44) u92 92) u108 108),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1034 88),Z4572,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u102 Z1962 102),Z5495,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2743,(R Z6688 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z303,Z3771,Z303,Z303⟩,⟨(R (R u88 Z1248 88) u96 96),Z4816,(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z2156,Z5647,Z2156,Z2156⟩,⟨(R u88 Z2884 88),Z7128,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u76 Z489 76),Z4024,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1410 u92 92),Z5218,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2386 45),Z5853,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3034,(R Z7500 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4374,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5348,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6392,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3321,(R (R Z7741 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1101,Z4686,Z1101,Z1101⟩,⟨(R u103 Z2012 103),(R Z5532 u96 96),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u102 Z2774 102),Z6809,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z343,Z3826,Z343,Z343⟩,⟨(R u93 Z1299 93),Z4839,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z5688,Z2189,Z2189⟩,⟨Z2952,(R (R Z7247 u64 64) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z541 76),Z4206,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1439 u12 12),Z5243,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u80 Z2470 80),Z5998,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7547 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z930,Z4442,Z930,Z930⟩,⟨(R u102 Z1756 102),Z5377,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2614 113),(R Z6446 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3372,(R Z7790 u64 64),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,(R (R Z7800 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z936,Z4451,Z936,Z936⟩,⟨Z1774,Z5399,Z1774,Z1774⟩,⟨Z2628,(R Z6510 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z141,Z3617,Z141,Z141⟩,⟨(R Z1117 u24 24),Z4696,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2023 103),(R Z5539 u96 96),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u102 Z2779 102),(R Z6836 u92 92),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z353,Z3842,Z353,Z353⟩,⟨Z1311,Z4847,Z1311,Z1311⟩,⟨(R Z2212 u44 44),Z5699,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2964,Z7262,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z546 76),Z4227,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1484 93),Z5253,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2482 u108 108),Z6012,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3089,(R Z7556 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,Z4506,Z984,Z984⟩,⟨Z1822,Z5436,Z1822,Z1822⟩,⟨Z2662,(R (R Z6576 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u76 Z185 76),Z3668,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1161,(R Z4773 u96 96),Z1161,Z1161⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5579,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u103 Z2832 103),Z6953,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u88 Z389 88),Z3879,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1355 u92 92),Z4885,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z5740 u96 96),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2987,Z7324,Z2987,Z2987⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4270 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z5292,Z1500,Z1500⟩,⟨(R u113 Z2516 113),Z6136,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3199,(R Z7611 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1011 u24 24),(R Z4537 u96 96),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1857,(R Z5461 u96 96),Z1857,Z1857⟩,⟨Z2678,(R (R Z6638 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u14 Z264 14),Z3756,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1200,Z4800,Z1200,Z1200⟩,⟨Z2083,Z5613,Z2083,Z2083⟩,⟨Z2872,Z7060,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z447 65),Z3990,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1381 u31 31),Z5203,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5781,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u63 Z3006 63),(R Z7376 u64 64),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4325 u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1591 93),Z5322,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),Z6284,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3307,(R (R (R Z7714 u44 44) u92 92) u108 108),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1051 29),Z4654,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1967 102),Z5503,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2757 u38 38),(R Z6753 u92 92),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z323 u39 39),Z3795,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1254,Z4823,Z1254,Z1254⟩,⟨Z2170,(R Z5657 u96 96),Z2170,Z2170⟩,⟨(R u49 Z2895 49),Z7143,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4031,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1417,(R Z5224 u96 96),Z1417,Z1417⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5864,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3047 u127 127),(R Z7517 u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z901,Z4402,Z901,Z901⟩,⟨Z1712,Z5360,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6412,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3328,(R (R Z7752 u44 44) u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7813,(R u1 Z18 1)⟩,⟨Z954,(R Z4469 u96 96),Z954,Z954⟩,⟨(R u103 Z1796 103),Z5409,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2646,(R (R Z6532 u64 64) u92 92),Z2646,Z2646⟩⟩,⟨⟨(R Z162 u12 12),Z3632,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1122 88),Z4702,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5547,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u63 Z2789 63),(R (R Z6856 u44 44) u108 108),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z366,Z3854,Z366,Z366⟩,⟨Z1321,(R Z4854 u96 96),Z1321,Z1321⟩,⟨Z2231,(R Z5711 u96 96),Z2231,Z2231⟩,⟨Z2969,(R (R Z7272 u44 44) u108 108),Z2969,Z2969⟩⟩,⟨⟨Z551,Z4235,Z551,Z551⟩,⟨(R u93 Z1488 93),(R Z5261 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2502 49),(R Z6028 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7579 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z35,Z35⟩,⟨Z989,(R Z4516 u96 96),Z989,Z989⟩,⟨Z1830,Z5441,Z1830,Z1830⟩,⟨Z2666,Z6596,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4779,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u103 Z2064 103),Z5588,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2843,(R Z6970 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3883,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R Z1359 u92 92),Z4890,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2317 109),(R Z5745 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2991,(R Z7347 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4290,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),Z5296,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2521 113),Z6152,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3206,(R Z7622 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,(R Z4541 u96 96),Z1019,Z1019⟩,⟨(R Z1866 u108 108),Z5470,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2687 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3761,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u88 Z1233 88),Z4806,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u109 Z2116 109),Z5634,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2876 88),(R Z7094 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u14 Z465 14),Z4002,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1400,Z5209,Z1400,Z1400⟩,⟨(R u109 Z2358 109),Z5838,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u63 Z3016 63),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z830,Z4349,Z830,Z830⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5333,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2553 113),Z6350,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R (R Z3314 u96 96) u127 127),(R Z7721 u92 92),(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3581,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z4662,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5516,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2764,(R (R Z6772 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u103 Z330 103),Z3810,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1267 29),Z4828,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2180,(R Z5661 u96 96),Z2180,Z2180⟩,⟨(R u113 Z2927 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,Z4038,Z529,Z529⟩,⟨Z1424,Z5230,Z1424,Z1424⟩,⟨Z2435,Z5968,Z2435,Z2435⟩,⟨(R Z3051 u127 127),(R (R Z7532 u44 44) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z907,Z4409,Z907,Z907⟩,⟨(R Z1737 u38 38),(R Z5367 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2591 49),(R (R Z6424 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3337,(R (R Z7776 u44 44) u108 108),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R (R Z7820 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z962,Z4490,Z962,Z962⟩,⟨Z1800,Z5419,Z1800,Z1800⟩,⟨Z2650,(R (R Z6544 u44 44) u108 108),Z2650,Z2650⟩⟩,⟨⟨(R Z167 u12 12),Z3644,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1134 88),Z4710,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2048,Z5567,Z2048,Z2048⟩,⟨(R u63 Z2805 63),(R (R Z6867 u44 44) u108 108),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3866,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1328,Z4861,Z1328,Z1328⟩,⟨(R Z2237 u108 108),(R Z5715 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2975,(R Z7309 u92 92),Z2975,Z2975⟩⟩,⟨⟨Z564,Z4243,Z564,Z564⟩,⟨(R u93 Z1492 93),(R Z5265 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R (R Z6074 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7584 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,(R Z4528 u96 96),Z997,Z997⟩,⟨(R Z1844 u44 44),Z5449,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2670,Z6606,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1179 88),Z4784,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u102 Z2068 102),(R Z5601 u96 96),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7002 u44 44) u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3895,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨Z1364,Z4896,Z1364,Z1364⟩,⟨(R u109 Z2323 109),Z5768,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2995,Z7362,Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4296,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5301,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2525 49),(R (R Z6208 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7698 u44 44) u92 92) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1027 88),(R Z4546 u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1870 u108 108),Z5491,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2731 u101 101),Z6668,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R Z294 u78 78),Z3765,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1240 88),Z4810,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2133,Z5643,Z2133,Z2133⟩,⟨(R u88 Z2881 88),(R Z7119 u92 92),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u14 Z478 14),Z4009,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1407 u92 92),Z5215,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2382,Z5844,Z2382,Z2382⟩,⟨Z3028,(R (R Z7494 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4354,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,(R Z5341 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2557 113),(R (R Z6374 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3318,(R (R Z7731 u64 64) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z4676,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2009 103),Z5525,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2771,Z6800,Z2771,Z2771⟩⟩,⟨⟨Z340,Z3820,Z340,Z340⟩,⟨(R u93 Z1287 93),Z4834,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),Z5668,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2939 113),(R Z7216 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4194,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1434 u12 12),(R Z5236 u96 96),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5986 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3061,Z7540,Z3061,Z3061⟩⟩,⟨⟨Z924,(R Z4425 u96 96),Z924,Z924⟩,⟨Z1753,(R Z5371 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3352,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,(R (R Z7830 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z971,Z4498,Z971,Z971⟩,⟨Z1815,Z5426,Z1815,Z1815⟩,⟨Z2654,Z6560,Z2654,Z2654⟩⟩,⟨⟨(R u76 Z178 76),Z3656,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1140,Z4769,Z1140,Z1140⟩,⟨(R (R Z2054 u38 38) u39 39),Z5572,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u103 Z2819 103),(R Z6931 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u88 Z385 88),Z3875,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1333,Z4865,Z1333,Z1333⟩,⟨Z2241,(R Z5735 u96 96),Z2241,Z2241⟩,⟨Z2983,Z7314,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4254,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1496 93),Z5272,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),Z6096,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7598 u44 44) u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R Z4533 u96 96),Z1004,Z1004⟩,⟨Z1850,(R Z5457 u96 96),Z1850,Z1850⟩,⟨Z2674,(R (R Z6630 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u14 Z249 14),Z3735,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u88 Z1183 88),Z4794,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u102 Z2072 102),(R Z5605 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2867,(R (R (R Z7021 u44 44) u64 64) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R Z429 u13 13),Z3963,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1374,Z5194,Z1374,Z1374⟩,⟨(R u45 Z2330 45),Z5775,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2999,Z7366,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z758 80),Z4306,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1533 93),Z5307,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),Z6256,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z7706 u92 92),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1039 u92 92),Z4573,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z1963 102),Z5497,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2745,(R Z6700 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z306,Z3773,Z306,Z306⟩,⟨(R (R u88 Z1249 88) u96 96),Z4819,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R Z2157 u44 44),Z5648,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u88 Z2885 88),(R (R Z7130 u44 44) u108 108),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u76 Z499 76),Z4025,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1411 u92 92),Z5219,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5854,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3035,(R Z7513 u92 92),Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4377 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5349,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6398 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3323,(R (R Z7748 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1102,Z4688,Z1102,Z1102⟩,⟨(R u103 Z2013 103),(R Z5535 u96 96),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2775,Z6810,Z2775,Z2775⟩⟩,⟨⟨(R u103 Z344 103),Z3827,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1304,Z4842,Z1304,Z1304⟩,⟨Z2203,Z5689,Z2203,Z2203⟩,⟨Z2953,Z7248,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z542 76),(R Z4210 u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1469 29),Z5244,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u80 Z2471 80),(R (R Z6002 u44 44) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7548 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z931,Z4444,Z931,Z931⟩,⟨(R u102 Z1757 102),Z5378,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2615 113),(R Z6448 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3373,Z7792,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3393,(R (R Z7801 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z941,Z4452,Z941,Z941⟩,⟨(R Z1788 u39 39),Z5403,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2642,(R Z6512 u92 92),Z2642,Z2642⟩⟩,⟨⟨Z147,Z3618,Z147,Z147⟩,⟨(R Z1118 u24 24),Z4698,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z5540 u96 96),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u102 Z2780 102),(R (R Z6838 u64 64) u92 92),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z354,Z3843,Z354,Z354⟩,⟨Z1315,(R Z4849 u96 96),Z1315,Z1315⟩,⟨Z2215,Z5700,Z2215,Z2215⟩,⟨Z2965,(R (R Z7265 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z547 76),Z4230,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1485 93),Z5255,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),Z6016,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3100 u92 92),(R Z7560 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4508,Z985,Z985⟩,⟨Z1824,Z5438,Z1824,Z1824⟩,⟨Z2663,Z6580,Z2663,Z2663⟩⟩,⟨⟨(R u76 Z187 76),Z3689,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1164,Z4774,Z1164,Z1164⟩,⟨(R u103 Z2061 103),Z5582,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2835 u127 127),Z6955,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u80 Z390 80),Z3880,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1356 u92 92),Z4886,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2313 109),(R Z5741 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2988,(R (R Z7325 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4274,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),Z5293,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2517 113),Z6138,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3200,(R (R Z7612 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3509,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1014 u24 24),(R Z4538 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1860,(R Z5462 u96 96),Z1860,Z1860⟩,⟨Z2679,(R (R Z6640 u44 44) u108 108),Z2679,Z2679⟩⟩,⟨⟨(R Z270 u38 38),Z3758,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1228 88),Z4801,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u45 Z2084 45),Z5614,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2873 88),(R (R Z7061 u44 44) u108 108),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3994,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1382 u31 31),Z5205,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5783,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3009,(R (R Z7377 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z812 80),(R Z4326 u96 96),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1593 93),Z5325,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z6288,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3311 u127 127),(R (R (R Z7715 u44 44) u92 92) u108 108),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1056 29),Z4655,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u102 Z1969 102),Z5504,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2759 u38 38),(R (R Z6757 u44 44) u108 108),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R Z324 u39 39),Z3797,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u29 Z1255 29),Z4824,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,(R Z5658 u96 96),Z2171,Z2171⟩,⟨(R u49 Z2901 49),(R (R Z7145 u44 44) u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,⟨Z1418,Z5225,Z1418,Z1418⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5866,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3048 u127 127),(R Z7520 u92 92),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z904,Z4403,Z904,Z904⟩,⟨Z1727,Z5361,Z1727,Z1727⟩,⟨(R u49 Z2588 49),Z6416,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3331,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R Z7816 u64 64),(R u65 Z19 65)⟩,⟨Z955,(R Z4470 u96 96),Z955,Z955⟩,⟨(R u103 Z1797 103),Z5410,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2647,Z6536,Z2647,Z2647⟩⟩,⟨⟨Z164,Z3633,Z164,Z164⟩,⟨(R u88 Z1124 88),Z4703,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5548,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u63 Z2792 63),(R (R Z6863 u44 44) u108 108),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3857,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1322,(R Z4855 u96 96),Z1322,Z1322⟩,⟨Z2232,(R Z5712 u96 96),Z2232,Z2232⟩,⟨Z2970,(R (R Z7275 u44 44) u108 108),Z2970,Z2970⟩⟩,⟨⟨Z555,Z4239,Z555,Z555⟩,⟨(R u93 Z1489 93),(R Z5262 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z6030,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7580 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z991,(R Z4525 u96 96),Z991,Z991⟩,⟨Z1831,(R Z5443 u96 96),Z1831,Z1831⟩,⟨Z2667,(R Z6600 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4780,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u103 Z2065 103),Z5593,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2846,(R (R (R Z6985 u44 44) u92 92) u108 108),Z2846,Z2846⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z3884,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1360,Z4892,Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R Z5747 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2992,(R (R Z7352 u64 64) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4293,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1505 29),Z5298,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,(R Z6168 u64 64),Z2522,Z2522⟩,⟨Z3207,(R Z7626 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1021 88),(R Z4542 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1867,Z5471,Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3762,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u88 Z1234 88),Z4807,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z2121 109),Z5635,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2877,(R Z7096 u92 92),Z2877,Z2877⟩⟩,⟨⟨(R u14 Z466 14),Z4003,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1403,Z5210,Z1403,Z1403⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5839,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u63 Z3017 63),(R Z7490 u92 92),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4350,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5335,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2554 113),Z6352,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R (R Z3315 u96 96) u127 127),(R (R Z7722 u64 64) u92 92),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z4666,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5517,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u102 Z2768 102),Z6793,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z334,Z3811,Z334,Z334⟩,⟨Z1278,Z4831,Z1278,Z1278⟩,⟨Z2182,Z5665,Z2182,Z2182⟩,⟨(R u113 Z2928 113),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,Z4039,Z530,Z530⟩,⟨Z1426,Z5231,Z1426,Z1426⟩,⟨(R (R Z2456 u44 44) u64 64),Z5974,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3052,Z7535,Z3052,Z3052⟩⟩,⟨⟨Z908,Z4413,Z908,Z908⟩,⟨(R u102 Z1749 102),(R Z5368 u96 96),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2602 113),Z6426,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3339,(R (R Z7778 u44 44) u108 108),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R (R Z7821 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z967,Z4494,Z967,Z967⟩,⟨(R u103 Z1808 103),(R Z5420 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2651,Z6548,Z2651,Z2651⟩⟩,⟨⟨(R u76 Z172 76),Z3647,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1135 88),Z4714,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2049,Z5568,Z2049,Z2049⟩,⟨(R Z2810 u39 39),(R (R (R Z6868 u44 44) u64 64) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z380,Z3868,Z380,Z380⟩,⟨Z1329,Z4862,Z1329,Z1329⟩,⟨(R Z2238 u108 108),(R Z5732 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2976,Z7310,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4246,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1493 93),(R Z5266 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R (R Z6076 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3158,(R Z7586 u92 92),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,(R Z4529 u96 96),Z998,Z998⟩,⟨Z1845,Z5450,Z1845,Z1845⟩,⟨Z2671,Z6612,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1180 88),Z4787,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u102 Z2069 102),(R Z5602 u96 96),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7008 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z3911,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z4898,Z1368,Z1368⟩,⟨(R u109 Z2324 109),Z5769,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2996,(R (R Z7363 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z4297,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R u29 Z1509 29),Z5303,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2526 49),Z6224,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7701 u92 92),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3536,Z87,Z87⟩,⟨(R u88 Z1028 88),(R Z4547 u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5492,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2734,(R Z6672 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z300,Z3767,Z300,Z300⟩,⟨(R u88 Z1243 88),Z4811,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2136,Z5644,Z2136,Z2136⟩,⟨(R u88 Z2882 88),(R (R (R Z7121 u44 44) u92 92) u108 108),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z483 u12 12),Z4022,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1408 u92 92),Z5216,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2383 45),Z5845,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3029,Z7495,Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4361,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5342,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z6376 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3319,(R (R Z7732 u64 64) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),Z4680,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2010 103),Z5527,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u102 Z2772 102),(R Z6805 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u103 Z341 103),Z3823,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1292 93),Z4836,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),Z5669,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2942,(R (R Z7220 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z536 u12 12),Z4195,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1437 u12 12),Z5237,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5992,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3067,Z7542,Z3067,Z3067⟩⟩,⟨⟨Z926,(R Z4426 u96 96),Z926,Z926⟩,⟨Z1754,Z5375,Z1754,Z1754⟩,⟨(R u113 Z2612 113),Z6440,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3357,Z7783,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u65 Z27 65)⟩,⟨Z979,Z4499,Z979,Z979⟩,⟨Z1818,Z5429,Z1818,Z1818⟩,⟨Z2659,Z6564,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z181 76),Z3661,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1146,Z4770,Z1146,Z1146⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5575,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2820,Z6946,Z2820,Z2820⟩⟩,⟨⟨Z386,Z3876,Z386,Z386⟩,⟨Z1343,Z4866,Z1343,Z1343⟩,⟨(R u45 Z2297 45),(R Z5736 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2984,Z7318,Z2984,Z2984⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4258,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1497 93),Z5273,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),(R Z6098 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7604 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,(R Z4534 u96 96),Z1005,Z1005⟩,⟨Z1851,(R Z5458 u96 96),Z1851,Z1851⟩,⟨Z2675,(R (R Z6632 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u14 Z255 14),Z3737,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u88 Z1184 88),Z4795,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2073,(R Z5606 u96 96),Z2073,Z2073⟩,⟨Z2868,(R Z7035 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),Z3982,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z5196,Z1375,Z1375⟩,⟨(R u45 Z2332 45),Z5777,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u63 Z3000 63),Z7368,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨(R u80 Z760 80),Z4313,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1535 93),Z5308,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),Z6260,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3301,(R Z7708 u92 92),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,Z4582,Z1042,Z1042⟩,⟨(R u102 Z1964 102),Z5499,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2749,Z6704,Z2749,Z2749⟩⟩,⟨⟨Z308,Z3774,Z308,Z308⟩,⟨(R (R u88 Z1251 88) u96 96),Z4820,(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨(R Z2158 u44 44),Z5650,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u88 Z2886 88),(R (R Z7138 u44 44) u108 108),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u76 Z500 76),Z4026,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1412,Z5220,Z1412,Z1412⟩,⟨(R u45 Z2395 45),Z5855,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3041,(R Z7514 u92 92),Z3041,Z3041⟩⟩,⟨⟨Z883,(R Z4378 u96 96),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5353,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6400 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3324,(R (R Z7749 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1105,Z4693,Z1105,Z1105⟩,⟨(R u103 Z2020 103),(R Z5536 u96 96),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u102 Z2776 102),Z6812,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u103 Z345 103),Z3829,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1307,Z4844,Z1307,Z1307⟩,⟨Z2205,Z5693,Z2205,Z2205⟩,⟨Z2958,(R (R Z7250 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z543 76),(R Z4211 u96 96),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1470 29),Z5245,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2476 80),(R (R Z6004 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3079,(R (R Z7549 u44 44) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z932,Z4446,Z932,Z932⟩,⟨Z1762,Z5379,Z1762,Z1762⟩,⟨(R u113 Z2616 113),(R Z6500 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3382,(R Z7795 u64 64),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3395,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u1 Z10 1)⟩,⟨Z943,Z4458,Z943,Z943⟩,⟨Z1789,Z5404,Z1789,Z1789⟩,⟨Z2644,(R Z6524 u92 92),Z2644,Z2644⟩⟩,⟨⟨Z148,Z3619,Z148,Z148⟩,⟨(R Z1119 u24 24),Z4699,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5544,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2782,(R (R Z6841 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨Z357,Z3847,Z357,Z357⟩,⟨Z1316,(R Z4852 u96 96),Z1316,Z1316⟩,⟨Z2229,Z5703,Z2229,Z2229⟩,⟨Z2967,Z7266,Z2967,Z2967⟩⟩,⟨⟨(R u76 Z548 76),Z4231,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1486 93),Z5256,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2492 49),Z6024,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7563 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R Z4513 u96 96),Z986,Z986⟩,⟨Z1825,Z5439,Z1825,Z1825⟩,⟨Z2664,Z6584,Z2664,Z2664⟩⟩,⟨⟨Z190,Z3690,Z190,Z190⟩,⟨Z1167,Z4777,Z1167,Z1167⟩,⟨(R u103 Z2062 103),Z5584,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2840,Z6957,Z2840,Z2840⟩⟩,⟨⟨(R u88 Z391 88),Z3881,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1357 u92 92),Z4887,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2314 109),(R Z5743 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,(R Z7344 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4286,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),Z5294,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2518 113),(R (R Z6142 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3202,(R (R Z7613 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1016 88),(R Z4539 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1863,Z5466,Z1863,Z1863⟩,⟨Z2680,(R (R Z6644 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z276,Z3759,Z276,Z276⟩,⟨(R u88 Z1230 88),(R Z4802 u96 96),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u109 Z2110 109),Z5615,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2874,Z7086,Z2874,Z2874⟩⟩,⟨⟨Z455,Z3998,Z455,Z455⟩,⟨(R Z1383 u31 31),Z5206,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2356 109),Z5784,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u63 Z3011 63),(R (R Z7378 u44 44) u108 108),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4344,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5328,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2551 113),(R Z6290 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3312 u96 96) u127 127),(R (R (R Z7716 u44 44) u92 92) u108 108),(R (R Z3312 u96 96) u127 127),(R (R Z3312 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1057 29),Z4656,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5506,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2762,Z6766,Z2762,Z2762⟩⟩,⟨⟨(R Z325 u39 39),Z3799,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1261 29),Z4826,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2172,(R Z5659 u96 96),Z2172,Z2172⟩,⟨(R u49 Z2908 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z524,Z4033,Z524,Z524⟩,⟨Z1420,Z5228,Z1420,Z1420⟩,⟨(R u109 Z2421 109),Z5954,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3049,(R (R Z7521 u64 64) u92 92),Z3049,Z3049⟩⟩,⟨⟨Z905,Z4404,Z905,Z905⟩,⟨(R Z1735 u38 38),(R Z5363 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2589 49),Z6420,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3333,(R (R Z7769 u44 44) u108 108),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R (R Z7818 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z959,(R Z4471 u96 96),Z959,Z959⟩,⟨(R u103 Z1798 103),Z5413,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2648,Z6540,Z2648,Z2648⟩⟩,⟨⟨(R Z165 u12 12),Z3639,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1132 88),Z4704,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2030,Z5549,Z2030,Z2030⟩,⟨(R u63 Z2796 63),(R (R Z6865 u44 44) u108 108),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3860,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1323,(R Z4856 u96 96),Z1323,Z1323⟩,⟨Z2235,(R Z5713 u96 96),Z2235,Z2235⟩,⟨Z2972,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2972,Z2972⟩⟩,⟨⟨Z556,Z4241,Z556,Z556⟩,⟨(R u93 Z1490 93),(R Z5263 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z6036,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7581 u44 44) u92 92) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,(R Z4526 u96 96),Z992,Z992⟩,⟨Z1834,Z5444,Z1834,Z1834⟩,⟨Z2668,(R (R Z6602 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z207 1),Z3710,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4781,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u103 Z2066 103),Z5594,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2852,(R (R Z6991 u64 64) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z397 80),Z3885,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1362,Z4894,Z1362,Z1362⟩,⟨(R u109 Z2320 109),(R Z5748 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,Z7353,Z2993,Z2993⟩⟩,⟨⟨Z724,Z4294,Z724,Z724⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5299,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2523 49),Z6180,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3208,(R (R (R Z7690 u44 44) u92 92) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1022 88),(R Z4543 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1868 u108 108),Z5489,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2693 49),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3763,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u88 Z1237 88),Z4808,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u109 Z2122 109),Z5638,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2878,Z7098,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z476 14),(R Z4006 u96 96),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1404,(R Z5211 u96 96),Z1404,Z1404⟩,⟨(R u109 Z2361 109),Z5841,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u63 Z3018 63),Z7491,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4351,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5338,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6358 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3316 u96 96),(R (R Z7726 u64 64) u92 92),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4674,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5521 u96 96),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2769,(R Z6795 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u103 Z335 103),Z3813,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1281 93),Z4832,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),Z5666,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4042,Z531,Z531⟩,⟨Z1428,Z5232,Z1428,Z1428⟩,⟨(R (R Z2457 u16 16) u44 44),Z5978,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3054,(R Z7538 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z920,Z4414,Z920,Z920⟩,⟨(R u102 Z1750 102),(R Z5369 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2603 113),Z6428,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3341,(R (R Z7779 u44 44) u108 108),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u65 Z24 65)⟩,⟨Z968,Z4495,Z968,Z968⟩,⟨(R u103 Z1809 103),Z5421,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2652,Z6552,Z2652,Z2652⟩⟩,⟨⟨(R u76 Z175 76),Z3649,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u88 Z1136 88),Z4722,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2050,Z5569,Z2050,Z2050⟩,⟨(R u103 Z2816 103),(R Z6873 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 Z381 80),Z3873,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1330,Z4863,Z1330,Z1330⟩,⟨(R Z2239 u108 108),(R Z5733 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2978,Z7311,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z593 76),Z4247,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1494 93),Z5270,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),Z6084,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3176,(R (R Z7587 u64 64) u92 92),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R Z4530 u96 96),Z999,Z999⟩,⟨Z1847,Z5452,Z1847,Z1847⟩,⟨Z2672,Z6620,Z2672,Z2672⟩⟩,⟨⟨(R Z244 u101 101),Z3722,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u88 Z1181 88),(R Z4788 u96 96),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u102 Z2070 102),(R Z5603 u96 96),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7009 u44 44) u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z3946,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,Z4899,Z1369,Z1369⟩,⟨(R u109 (R Z2328 u101 101) 109),Z5772,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z2997,Z7364,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z755 80),Z4298,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5304,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2527 49),Z6228,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7704 u64 64) u92 92),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z88,Z88⟩,⟨Z1031,(R Z4548 u96 96),Z1031,Z1031⟩,⟨(R u102 Z1961 102),Z5494,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2736,Z6680,Z2736,Z2736⟩⟩,⟨⟨Z302,Z3769,Z302,Z302⟩,⟨(R u88 Z1246 88),(R Z4815 u96 96),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2144,Z5645,Z2144,Z2144⟩,⟨Z2883,(R (R Z7127 u64 64) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u76 Z488 76),Z4023,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1409 u92 92),Z5217,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5850,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3033,Z7499,Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5347,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6378,Z2575,Z2575⟩,⟨Z3320,(R (R Z7734 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z4682,Z1095,Z1095⟩,⟨(R u103 Z2011 103),Z5530,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2773,(R Z6807 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u103 Z342 103),Z3825,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1293 93),(R Z4838 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u108 108),Z5670,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2946,(R (R (R Z7241 u44 44) u92 92) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z539 76),Z4202,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1438 u12 12),Z5242,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5996,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7546 u44 44) u108 108),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z927,(R Z4427 u96 96),Z927,Z927⟩,⟨(R u102 Z1755 102),Z5376,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2613 113),Z6444,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3359,(R Z7786 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7836 u64 64),(R u65 Z28 65)⟩,⟨Z980,Z4500,Z980,Z980⟩,⟨Z1819,(R Z5432 u96 96),Z1819,Z1819⟩,⟨Z2660,(R Z6568 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u76 Z182 76),Z3663,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1148,Z4771,Z1148,Z1148⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5577,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u103 Z2823 103),(R Z6948 u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3877,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1353,Z4883,Z1353,Z1353⟩,⟨(R u45 Z2298 45),(R Z5738 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2985,(R Z7321 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4262,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z5274,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),(R Z6100 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3183 u61 61),(R (R Z7605 u44 44) u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,(R Z4535 u96 96),Z1009,Z1009⟩,⟨Z1854,(R Z5459 u96 96),Z1854,Z1854⟩,⟨Z2676,(R (R Z6634 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u14 Z258 14),Z3739,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1186,Z4797,Z1186,Z1186⟩,⟨Z2075,Z5611,Z2075,Z2075⟩,⟨(R u88 Z2870 88),Z7055,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3983,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,(R Z5197 u96 96),Z1376,Z1376⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5779,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u63 Z3004 63),(R Z7369 u64 64),(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨Z776,Z4314,Z776,Z776⟩,⟨(R (R Z1552 u78 78) u96 96),Z5310,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2531 49),(R (R Z6268 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3302,(R (R Z7711 u64 64) u92 92),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3561,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z4584,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1965 102),Z5500,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2752,(R Z6706 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z314,Z3793,Z314,Z314⟩,⟨(R (R u88 Z1252 88) u96 96),Z4821,(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,⟨(R Z2159 u44 44),(R Z5653 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2887,Z7139,Z2887,Z2887⟩⟩,⟨⟨(R u76 Z501 76),Z4027,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1414,Z5222,Z1414,Z1414⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5858,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3045,(R (R (R Z7515 u44 44) u92 92) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z894,(R Z4379 u96 96),Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5358,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6406 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3325,(R (R Z7750 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z4694,Z1114,Z1114⟩,⟨(R u103 Z2021 103),(R Z5537 u96 96),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u102 Z2777 102),(R Z6817 u64 64),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u103 Z346 103),Z3830,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1309,Z4845,Z1309,Z1309⟩,⟨Z2209,Z5694,Z2209,Z2209⟩,⟨Z2959,(R (R Z7258 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z544 76),Z4215,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1477 29),(R Z5247 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2477 80),Z6006,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3080,(R (R Z7550 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z933,Z4449,Z933,Z933⟩,⟨Z1765,Z5380,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3385,(R (R Z7797 u44 44) u108 108),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38295 ok38295)
