import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s28138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 2080612377) (lf 954848888546983964) (lf 2080612377) (lf 2080612377)) (node (lf 105565532897460) (lf 828747553117241358) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338079) (lf 9002803831672416895012) (lf 6510338079) (lf 6510338079))) (node (node (lf 9597722763) (lf 89620667285532) (lf 9597722763) (lf 9597722763)) (node (lf 26940786647049) (lf 1008911876090232862) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197695665) (lf 1044942876092203076) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911015) (lf 9076861030542101807152) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473609) (lf 85771570872336) (lf 3288473609) (lf 3288473609)) (node (lf 105015240155303) (lf 9298023798844391161900) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947084) (lf 8560081958509419560968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577781943)) (node (node (lf 118207768879251) (lf 7822122132363240767512) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447589) (lf 117660629778496) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1153011674090078222) (lf 1761367) (lf 1761367)) (lf 3162391))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 4362280977) (lf 864776895597117468) (lf 4362280977) (lf 4362280977)) (node (lf 1564827) (lf 1098963531162615828) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 1153029267752779812) (lf 843877) (lf 843877))) (node (node (lf 86321394720907) (lf 116559171977256) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 14227767326) (lf 1417261) (lf 1417261)) (node (lf 125358017413317) (lf 1108015258960576620) (lf 125358017413317) (lf 125358017413317)) (node (lf 15906726091) (lf 9003074065242245660740) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638247921714299016) (lf 864770297587630096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8781505959233624260750) (lf 112161863598126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 9003056017858387312648) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 114852565098911132447113276)) (node (node (lf 1677910025) (lf 864774695634141208) (lf 1677910025) (lf 1677910025)) (node (lf 31339772796967) (lf 138552156323916) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272537) (lf 6051207677487115059220) (lf 6510272537) (lf 6510272537)) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 94560953106462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559213) (lf 1044925283906158628) (lf 12953559213) (lf 12953559213)) (node (lf 1089999768121016482) (lf 1153055656032239652) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 43432789811215) (lf 900818892459933748) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318390292621) (lf 1008901980485435432) (lf 97318390292621) (lf 97318390292621)) (node (lf 4899512329) (lf 9002641686692668473352) (lf 4899512329) (lf 4899512329)) (node (lf 13503516619794991923246) (lf 1153056760375722092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46731190509587) (lf 7084360451406527102992) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783085) (lf 12080234548) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085524113) (lf 7674584201973245181964) (lf 123709085524113) (lf 123709085524113)) (lf 140753462083774)) (node (node (lf 101715094462613) (lf 8265006119719660945432) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 698136016694919176) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 9003056024455457079316) (lf 1810643) (lf 1810643)) (lf 3391797))) (node (node (node (lf 79791760605869319544422404) (lf 734172511369134104) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100617059360903) (lf 954858784151683102) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228243487) (lf 828759098861748272) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 9003074048749571244070) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 684626310882066448) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 13690830888) (lf 1433647) (lf 1433647)) (node (lf 1044949476249731208) (lf 8560027915313891016712) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8389566517)) (node (node (lf 117110136348821) (lf 112159850332176) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308953267) (lf 138550679928886) (lf 16308953267) (lf 16308953267)) (node (lf 6241820741) (lf 8781587004781436207116) (lf 6241820741) (lf 6241820741)) (lf 3227913)) (node (node (lf 1946329101) (lf 774704900767727644) (lf 1946329101) (lf 1946329101)) (node (lf 31339772813337) (lf 698140415009931276) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369941) (lf 6494001601647080685604) (lf 8389369941) (lf 8389369941)) (lf 3408193)))) (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (node (lf 2080579601) (lf 8264916049926136627228) (lf 2080579601) (lf 2080579601)) (node (lf 105565532881048) (lf 1062934733740933134) (lf 105565532881048) (lf 105565532881048)) (node (lf 1843423) (lf 7674674287159932289060) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 1134996726765027356) (lf 13624270987) (lf 13624270987)) (node (lf 57727112224777) (lf 1008916274136809502) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231119024) (lf 1107993270875504708) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 8560226100085774745656) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 810727101253795856) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403519221903) (lf 7822338316140471222316) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 7231952413996934955016) (lf 130305886871749) (lf 130305886871749)) (lf 974965)) (node (node (lf 118209782145171) (lf 83565568311320) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025317) (lf 138551351017536) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650899) (lf 8560081961807954444302) (lf 16577650899) (lf 16577650899)) (lf 3473693))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 10625612833327407104016) (lf 8265042150715703230492) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 855787295240175770) (lf 1062934734277804054) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 843843) (lf 9002947946860493013028) (lf 843843) (lf 843843))) (node (node (lf 112710479093899) (lf 138549404860456) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926403964941) (lf 15033171998) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430052487) (lf 140753461534830) (lf 14430052487) (lf 14430052487)) (node (lf 15772246187) (lf 8781713142954398154832) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 1008885487810969616) (lf 1204243) (lf 1204243)) (node (lf 26941189365777) (lf 1135002771931119662) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028331806735) (lf 9003083039456151584776) (lf 61028331806735) (lf 61028331806735)) (lf 1153060609204256956)) (node (node (lf 1677910025) (lf 10200875032) (lf 1677910025) (lf 1677910025)) (node (lf 34638307581975) (lf 16912449614) (lf 34638307581975) (lf 34638307581975)) (node (lf 794709) (lf 7674584206371291693076) (lf 794709) (lf 794709)) (lf 3227943))) (node (node (node (lf 11208351879) (lf 89619861585936) (lf 11208351879) (lf 11208351879)) (node (lf 98967590576290) (lf 105557411561502) (lf 98967590576290) (lf 98967590576290)) (node (lf 12685058205) (lf 1107975678689460260) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 8707655927592038826022) (lf 7047258181) (lf 7047258181))) (node (node (lf 81604190059559036492267526) (lf 1135006073083625524) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 900819985864507432) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 7674485120582419595272) (lf 57729796874249) (lf 57729796874249)) (lf 16040911023)) (node (node (lf 83418980732527781374738436) (lf 98965710602256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544912) (lf 123157382692916) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159329702032) (lf 9076536751577721241612) (lf 123159329702032) (lf 123159329702032)) (lf 17248821441)) (node (node (lf 84122707067016) (lf 109961363914776) (lf 84122707067016) (lf 84122707067016)) (node (lf 135801968418983) (lf 792718755695558664) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 1153051256911921172) (lf 1827019) (lf 1827019)) (lf 3408183))) (node (node (node (lf 110510650499207) (lf 810737553325326360) (lf 110510650499207) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 819754091852234782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 1062946279485440048) (lf 12819292335) (lf 12819292335)) (node (lf 9003074085041038983332) (lf 8707691961886615994416) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898509) (lf 7526956208386795044880) (lf 44531361898509) (lf 44531361898509)) (node (lf 34637904994319) (lf 1135023662652096552) (lf 34637904994319) (lf 34637904994319)) (node (lf 15772246155) (lf 1153011673687425032) (lf 15772246155) (lf 15772246155)) (lf 139104664461493)) (node (node (lf 954862087519248530) (lf 116557896908816) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 31339638464533) (lf 9298059838636526469184) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 9003074034455920082956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178765)) (node (node (lf 6241361933) (lf 918820090991067164) (lf 6241361933) (lf 6241361933)) (node (lf 3825655833) (lf 828747552983023628) (lf 3825655833) (lf 3825655833)) (node (lf 8389369885) (lf 8560036937906308562980) (lf 8389369885) (lf 8389369885)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 6509813777) (lf 7527082315773431414812) (lf 6509813777) (lf 6509813777)) (node (lf 417835) (lf 1107970730014720014) (lf 417835) (lf 417835)) (node (lf 794705) (lf 9002839860469435924516) (lf 794705) (lf 794705))) (node (node (lf 24740957921293) (lf 105564055535646) (lf 24740957921293) (lf 24740957921293)) (node (lf 57728185999369) (lf 1008918473160097822) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412161093) (lf 1071971070926241872) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638249700) (lf 9076843020541638803512) (lf 15638249700) (lf 15638249700))) (node (node (lf 114908697059465) (lf 918813493921300496) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015105872015) (lf 117659287601196) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 9002839845076273135624) (lf 114912724033677) (lf 114912724033677)) (lf 7852597305)) (node (node (lf 963870386017198226) (lf 864774695634059288) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 134702322458773) (lf 123158724870216) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038103) (lf 1153022669206519822) (lf 14967038103) (lf 14967038103)) (lf 3440927))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 112160655638556) (lf 303139) (lf 303139)) (node (lf 8389140541) (lf 747687708499165220) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 8781695104366632828964) (lf 1990885) (lf 1990885))) (node (node (lf 112711552966797) (lf 918828892922937388) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403915789) (lf 864785690750451752) (lf 59926403915789) (lf 59926403915789)) (node (lf 15436677254) (lf 5239505895649074839560) (lf 15436677254) (lf 15436677254)) (node (lf 1135037413930598604) (lf 1153051262549065832) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5570224147) (lf 7084324422609508073488) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605737) (lf 100067638165556) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523155985) (lf 7231763265011608305676) (lf 44535523155985) (lf 44535523155985)) (lf 17249001711)) (node (node (lf 204821) (lf 94568200896536) (lf 204821) (lf 204821)) (node (lf 93696104730989123407855638) (lf 9298167936022699835476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794697) (lf 9002749779680795328532) (lf 794697) (lf 794697)) (lf 3375405))) (node (node (node (lf 1368199) (lf 783715955024183312) (lf 1368199) (lf 1368199)) (node (lf 1026919682631049378) (lf 138546786926622) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16980091037) (lf 882796796832153638) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 7674674288259443916838) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387275) (lf 13691543628) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915460010125) (lf 1008911876090232872) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 1152999579059339272) (lf 13490495625) (lf 13490495625)) (lf 16577896691)) (node (node (lf 86321931657363) (lf 7379562399781945344016) (lf 86321931657363) (lf 86321931657363)) (node (lf 105564995960976) (lf 105565330604086) (lf 105564995960976) (lf 105564995960976)) (node (lf 16309199059) (lf 7674638245168773726220) (lf 16309199059) (lf 16309199059)) (lf 3195139)) (node (node (lf 101165338624136) (lf 7896161310237346398232) (lf 101165338624136) (lf 101165338624136)) (node (lf 9076653869361651925158) (lf 1044920334828765192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 6789140491931134230550) (lf 1663131) (lf 1663131)) (lf 3277113))) (node (node (node (lf 900803498022609030) (lf 10939990040) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727112241189) (lf 12080021534) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362543153) (lf 882806692436803640) (lf 4362543153) (lf 4362543153)) (node (lf 7449927719) (lf 8707800048277673082928) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288473615) (lf 702640708720492560) (lf 3288473615) (lf 3288473615)) (node (lf 61026049777679) (lf 16912449576) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 7674593206973476683784) (lf 59928551710789) (lf 59928551710789)) (lf 1135041812513849524)) (node (node (lf 47830836387863) (lf 123154966773776) (lf 47830836387863) (lf 47830836387863)) (node (lf 93089501971846011145191444) (lf 963875879145553984) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 6125057700878335901710) (lf 121510330671253) (lf 121510330671253)) (lf 3293453)) (node (node (lf 121506572181645) (lf 10469228572) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825639465) (lf 1062934733606715404) (lf 3825639465) (lf 3825639465)) (node (lf 15101304989) (lf 9076545771971115532324) (lf 15101304989) (lf 15101304989)) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 6509797401) (lf 9297969746852769595420) (lf 6509797401) (lf 6509797401)) (node (lf 1548459) (lf 747682760227078164) (lf 1548459) (lf 1548459)) (node (lf 140752589668572) (lf 8560172045895129923620) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 80999653353768227677749252) (lf 95668450738216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234443) (lf 639006) (lf 11611234443) (lf 11611234443)) (node (lf 117111747322053) (lf 1071986464089030764) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638233288) (lf 8560226106682844512324) (lf 15638233288) (lf 15638233288))) (node (node (lf 114910844559501) (lf 9663922192) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959783715651750) (lf 7822284274044454305838) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 9002893888271801679880) (lf 130305886822541) (lf 130305886822541)) (lf 2072701)) (node (node (lf 1253401) (lf 10200793112) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 116561923440716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 712789) (lf 1153049057485979662) (lf 712789) (lf 712789)) (lf 3277089))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 1400995) (lf 9298113862040845713436) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 882795697320525860) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 9003074047650059616292) (lf 1892515) (lf 1892515))) (node (node (lf 918828892453707914) (lf 1135001675037114412) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 90673421238059478307651596) (lf 864786790262095912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 6789032397843495747592) (lf 5436416069) (lf 5436416069)) (node (lf 1135037413527748780) (lf 9076870070726705397868) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161207443) (lf 783705505234534416) (lf 14161207443) (lf 14161207443)) (node (lf 91880723694654925561987088) (lf 105565196386356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632368042000) (lf 1152999579327774732) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 17248936127)) (node (node (lf 204809) (lf 100065759117336) (lf 204809) (lf 204809)) (node (lf 135802102669491) (lf 138553498501216) (lf 135802102669491) (lf 135802102669491)) (node (lf 761931) (lf 8560081965106489327636) (lf 761931) (lf 761931)) (lf 3359023))) (node (node (node (lf 40134926082057) (lf 918823943845543952) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952419553314) (lf 1008900880973791262) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592303) (lf 1071947981182058534) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 8707800042780114944038) (lf 15638241477) (lf 15638241477))) (node (node (lf 783705509597364358) (lf 1135030262339436640) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8707655931444491223180) (lf 1008916274136809512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 6493992579054663139336) (lf 128107132035269) (lf 128107132035269)) (lf 16309182643)) (node (node (lf 117108525670547) (lf 105562780467216) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 12214452278) (lf 12282405043) (lf 12282405043)) (node (lf 1089988771796639890) (lf 7674674273965792755724) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3514795)) (node (node (lf 1286299) (lf 117657945423896) (lf 1286299) (lf 1286299)) (node (lf 9076653868811560468630) (lf 1107970729612066824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 8707601875600417259542) (lf 6510321741) (lf 6510321741)) (lf 3506491))) (node (node (node (lf 1138699) (lf 774708756574732316) (lf 1138699) (lf 1138699)) (node (lf 31338833174537) (lf 900825483422728222) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197744817) (lf 1071957876786708536) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908967) (lf 9076843016143592292400) (lf 1908967) (lf 1908967))) (node (node (lf 26939175837705) (lf 7084252365015470014480) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122169870) (lf 7527082324569524437036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 1153012773199069192) (lf 59928820162573) (lf 59928820162573)) (lf 7986667575)) (node (node (lf 84023517438318590189256710) (lf 6346382606463792283672) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 7896161332227578953792) (lf 101716973740197) (lf 101716973740197)) (node (lf 990909030104334484) (lf 8560027918612425900046) (lf 990909030104334484) (lf 990909030104334484)) (lf 3244303)) (node (node (lf 990895282651873420) (lf 864776894657396764) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288719541) (lf 140747891376140) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 7674638258362913259556) (lf 16980353229) (lf 16980353229)) (lf 3178833))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 90117) (lf 90117)) (node (lf 2080612369) (lf 963856087935942684) (lf 2080612369) (lf 2080612369)) (node (lf 864792845495992472) (lf 882790748645785614) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6376054815) (lf 9076590807967389319204) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476770955) (lf 954852741669879836) (lf 11476770955) (lf 11476770955)) (node (lf 57727649128485) (lf 12885426206) (lf 57727649128485) (lf 57727649128485)) (node (lf 869299194305118384) (lf 1062957274601717828) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2023655) (lf 9076897059339120836656) (lf 2023655) (lf 2023655))) (node (node (lf 5435957257) (lf 79167521800208) (lf 5435957257) (lf 5435957257)) (node (lf 97318524477583) (lf 7527172396562072010796) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939107644646129676) (lf 8707655911099364409352) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16577650871)) (node (node (lf 100615582834823) (lf 8264843990133075312664) (lf 100615582834823) (lf 100615582834823)) (node (lf 103916265447573) (lf 9298122889031309770816) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151127) (lf 6494001589552452780046) (lf 5839151127) (lf 5839151127)) (lf 3211543))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 6509764625) (lf 7822284264148849655836) (lf 6509764625) (lf 6509764625)) (node (lf 1466539) (lf 792718756635082774) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 8560226089090658467876) (lf 876645) (lf 876645))) (node (node (lf 95117487743115) (lf 117658683621416) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131685) (lf 1135023662652096542) (lf 26941055131685) (lf 26941055131685)) (node (lf 125358554284229) (lf 140753327317100) (lf 125358554284229) (lf 125358554284229)) (node (lf 15906726059) (lf 9076861041537218084932) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845489248256140) (lf 918813493921382416) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1450033) (lf 954858784151945262) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 1153049057083326472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141304224719085)) (node (node (lf 3825410071) (lf 918817891967893528) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 14227767374) (lf 31339772698647) (lf 31339772698647)) (node (lf 712777) (lf 6125057704176870785044) (lf 712777) (lf 712777)) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 95660598951966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559197) (lf 1062939682415673380) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 6789194543922755797030) (lf 1876069) (lf 1876069))) (node (node (lf 43433863553039) (lf 954862087988478004) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304007577771) (lf 11677319208) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 6051171642093026263048) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493627121710) (lf 1153056760912593012) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 29139004497941) (lf 7527082309176361648144) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526737) (lf 8265096207105371308084) (lf 97318524526737) (lf 97318524526737)) (node (lf 123159329734856) (lf 8560027917512914272268) (lf 123159329734856) (lf 123159329734856)) (lf 135255903944894)) (node (node (lf 101715094462601) (lf 105563317338136) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669479) (lf 698140414741495816) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 1153049057888632852) (lf 1810635) (lf 1810635)) (lf 3424565))) (node (node (node (lf 79791760605869320014209030) (lf 89620398456856) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981531652258) (lf 1008901980485435422) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575607) (lf 882802294390292528) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 9076861025044543668262) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 6346364587667236257808) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189349391) (lf 639016) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 8707601867903835865096) (lf 5302231115) (lf 5302231115)) (lf 7852433461)) (node (node (lf 810733705035423890) (lf 9664315408) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8929043885775664726162) (lf 7896107289032050409536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433477) (lf 8707908114877520871436) (lf 7852433477) (lf 7852433477)) (lf 3260681)) (node (node (lf 4093878293) (lf 783712100156686364) (lf 4093878293) (lf 4093878293)) (node (lf 3825655861) (lf 738675560435449868) (lf 3825655861) (lf 3825655861)) (node (lf 6241820701) (lf 6789149506826970382372) (lf 6241820701) (lf 6241820701)) (lf 3440961)))) (node (node (node (node (lf 548883) (lf 3440987) (lf 548883) (lf 548883)) (node (lf 4362330137) (lf 94568469331996) (lf 4362330137) (lf 4362330137)) (node (lf 499755) (lf 1071941932995690510) (lf 499755) (lf 499755)) (node (lf 1827031) (lf 8560118002699601379364) (lf 1827031) (lf 1827031))) (node (node (lf 13624500363) (lf 10939072542) (lf 13624500363) (lf 13624500363)) (node (lf 31339370061833) (lf 13422362654) (lf 31339370061833) (lf 31339370061833)) (node (lf 1153027620096901296) (lf 140750642962500) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047028777) (lf 9002947957855609290808) (lf 7047028777) (lf 7047028777))) (node (node (lf 97316511015053) (lf 819734300642754576) (lf 97316511015053) (lf 97316511015053)) (node (lf 96218744414351) (lf 112161729380396) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 7674674271766769500168) (lf 112713566560397) (lf 112713566560397)) (lf 974953)) (node (node (lf 118209782145159) (lf 774702701744472088) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702591025301) (lf 112163608428616) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134423) (lf 8707655914397899292686) (lf 14430134423) (lf 14430134423)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (node (lf 10625756948515482959888) (lf 109961632350236) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1548349) (lf 1071941933532561430) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 9076734923155465437220) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293082253) (lf 783720904101576748) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 1135030259721961502) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503908999) (lf 1108019659154571380) (lf 15503908999) (lf 15503908999)) (node (lf 1941613) (lf 9076861048134287851600) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 9664004112) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622121) (lf 123156980039726) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 6051171644292049518604) (lf 1712209) (lf 1712209)) (lf 1153060609204125884)) (node (node (lf 3825410071) (lf 7084324427007554584600) (lf 3825410071) (lf 3825410071)) (node (lf 65424633159703) (lf 8265105231896812109908) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256153) (lf 8560027921910960783380) (lf 6510256153) (lf 6510256153)) (lf 3260711))) (node (node (node (lf 1171591) (lf 79169333739536) (lf 1171591) (lf 1171591)) (node (lf 1026919682631049378) (lf 116553870016542) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16980091061) (lf 140748495478820) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 9002803832771928522790) (lf 7047258149) (lf 7047258149))) (node (node (lf 81605370651179753903570950) (lf 1008911880586788928) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577765) (lf 918839882200645672) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028745) (lf 8559928836122088685576) (lf 7047028745) (lf 7047028745)) (lf 131407344877742)) (node (node (lf 83418980840616371656237074) (lf 9297969740255699828752) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 105564995961004) (lf 9298167918430513791028) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229187940496) (lf 1153011673955860492) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 141304224555201)) (node (node (lf 101165338640532) (lf 7822338305145354944536) (lf 101165338640532) (lf 101165338640532)) (node (lf 135802505322663) (lf 828747552714588168) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 1153055654958497812) (lf 1826971) (lf 1826971)) (lf 3424567))) (node (node (node (lf 110511187370119) (lf 864780748853870616) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786663461) (lf 864790088797028382) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564855) (lf 1071953478740197424) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 9076626843361478115376) (lf 1892455) (lf 1892455))) (node (node (lf 1140973577) (lf 7822104113566684741648) (lf 1140973577) (lf 1140973577)) (node (lf 61026184060943) (lf 1008923970718318632) (lf 61026184060943) (lf 61026184060943)) (node (lf 128656552321162) (lf 6494001586253917896712) (lf 128656552321162) (lf 128656552321162)) (lf 139104664330421)) (node (node (lf 954862087519273109) (lf 9298113855443775946768) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 64325255864357) (lf 918839882334961728) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 9076861010750892507148) (lf 134704470319301) (lf 134704470319301)) (lf 3195149)) (node (node (lf 33537050976269) (lf 85767141703708) (lf 33537050976269) (lf 33537050976269)) (node (lf 35737953542185) (lf 882790748511567884) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305045) (lf 8707610890496253411364) (lf 15101305045) (lf 15101305045)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 6510092319) (lf 7822230220953321111580) (lf 6510092319) (lf 6510092319)) (node (lf 94905178124558540946620442) (lf 140747891392526) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 141302345490641) (lf 9076626836764408348708) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 42333143965709) (lf 123156241842206) (lf 42333143965709) (lf 42333143965709)) (node (lf 1400875) (lf 13690830878) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 1062977065811017832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108541542600) (lf 9003074058645175894072) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559503) (lf 79170071937040) (lf 114910844559503) (lf 114910844559503)) (node (lf 131404458746023) (lf 123156845821996) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 7674728314962298044424) (lf 130306155323533) (lf 130306155323533)) (lf 958521)) (node (node (lf 7896026202252887867526) (lf 900803493189894168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6936804533563976614036) (lf 138551887888456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577650839) (lf 8707800029585975410702) (lf 16577650839) (lf 16577650839)) (lf 3178785))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 319523) (lf 1008892084881047580) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 747687706351681572) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 9003056033251550101540) (lf 1876131) (lf 1876131))) (node (node (lf 774704907479523466) (lf 94568939372588) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 90671650296583557193433100) (lf 918828887084204072) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 126458200129670) (lf 6051162634893771505672) (lf 126458200129670) (lf 126458200129670)) (node (lf 1135037413930598572) (lf 9076897090125446414440) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10134659219) (lf 8264916043329066860560) (lf 10134659219) (lf 10134659219)) (node (lf 26941055115281) (lf 864790089736650804) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395977) (lf 7674485122781442850828) (lf 53331750395977) (lf 53331750395977)) (lf 17249001695)) (node (node (lf 31337759285257) (lf 95667712540696) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104703966975552176150) (lf 138552693194836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794649) (lf 9076536755975767752724) (lf 794649) (lf 794649)) (lf 3391789))) (node (node (node (lf 1122313) (lf 810737552788455440) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 783720896249823262) (lf 1368103) (lf 1368103)) (node (lf 9298023808193998979228) (lf 936839992360697894) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778560549) (lf 8560118003799113007142) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387271) (lf 1335374) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739076749) (lf 12885426216) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 5534689829625983565832) (lf 15638077641) (lf 15638077641)) (lf 16443662547)) (node (node (lf 99516071190675) (lf 7527136352371890192400) (lf 99516071190675) (lf 99516071190675)) (node (lf 105564995944592) (lf 9298023804341949300790) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 8560081960708442816524) (lf 14295916691) (lf 14295916691)) (lf 3219847)) (node (node (lf 1269787) (lf 8265096191712208519192) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 1062934733338279944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920077649821850) (lf 7231862349700968775702) (lf 999920077649821850) (lf 999920077649821850)) (lf 3359035))) (node (node (node (lf 109960827576454) (lf 1134996726496591896) (lf 109960827576454) (lf 109960827576454)) (node (lf 31339370061863) (lf 1135006070465789982) (lf 31339370061863) (lf 31339370061863)) (node (lf 11806208975238779568176) (lf 936849887965347896) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798631) (lf 9002947953457562779696) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435957263) (lf 702640709391581200) (lf 5435957263) (lf 5435957263)) (node (lf 91276186993368266130636814) (lf 7084333445201925619756) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 8560036922513145774088) (lf 59928820162629) (lf 59928820162629)) (lf 1103514964915290292)) (node (node (lf 30238650327059) (lf 9298167898639304491024) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593337380) (lf 1008911876090347584) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206549) (lf 6493992582353198022670) (lf 134705007206549) (lf 134705007206549)) (lf 3326221)) (node (node (lf 846763051944411276) (lf 1134992876326076444) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362543145) (lf 1071941932861472780) (lf 4362543145) (lf 4362543145)) (node (lf 14832804045) (lf 1153012775078117412) (lf 14832804045) (lf 14832804045)) (lf 3342661)))) (node (node (node (node (lf 89070240874630) (lf 3211625) (lf 89070240874630) (lf 89070240874630)) (node (lf 4362313745) (lf 100066027552796) (lf 4362313745) (lf 4362313745)) (node (lf 1548443) (lf 792718756500865044) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942032) (lf 8707745998485074772004) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000833945388945089052676) (lf 98966985670696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772000427) (lf 138546787237918) (lf 15772000427) (lf 15772000427)) (node (lf 125907840344261) (lf 1099008061853302892) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925227) (lf 8707908145663846449220) (lf 1925227) (lf 1925227))) (node (node (lf 114910844559497) (lf 1134986279256309776) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781442908838841073806) (lf 105564793733166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 1153029265873731592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 14020088513050675347516)) (node (node (lf 13745439023113) (lf 1134990677302820888) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 117661435084876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167513) (lf 9003074035555431710734) (lf 5839167513) (lf 5839167513)) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 936838887815544859) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 9076861023945032040484) (lf 1990891) (lf 1990891))) (node (node (lf 918828892453732493) (lf 918829992434565166) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90673421238057828838834188) (lf 900815587817930792) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874309) (lf 7674476113383164837896) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 1153052362329145452) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 7822203192758487072784) (lf 14161436819) (lf 14161436819)) (node (lf 11215841098488869093392) (lf 9298023803242437673012) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556937) (lf 6125057699778824273932) (lf 123709085556937) (lf 123709085556937)) (lf 140753999085790)) (node (node (lf 466969) (lf 7379562404179991855128) (lf 466969) (lf 466969)) (node (lf 105015777091751) (lf 107762542403652) (lf 105015777091751) (lf 105015777091751)) (node (lf 761883) (lf 9002803822876323872788) (lf 761883) (lf 761883)) (lf 3457327))) (node (node (node (lf 79790579942186610048679940) (lf 1008895936393117712) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 11543085086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 1098969578946330662) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 8707908129171172032550) (lf 15638241445) (lf 15638241445))) (node (node (lf 95667176464522) (lf 16912769148) (lf 95667176464522) (lf 95667176464522)) (node (lf 8707709976289488486540) (lf 13422362664) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455598217) (lf 6789140484234552836104) (lf 114912455598217) (lf 114912455598217)) (lf 1108019665060905138)) (node (node (lf 99516339658901) (lf 9298023783451228373008) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 116560447045686) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1153022669072302092) (lf 1744981) (lf 1744981)) (lf 3547567)) (node (node (lf 1269907) (lf 123155503644696) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 140747891343368) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 9003056025554968707094) (lf 8389402717) (lf 8389402717)) (lf 3522875))) (node (node (node (lf 1006739467) (lf 783715955829489692) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999399) (lf 918839882200645662) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115557171377) (lf 1098979474550980664) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257831) (lf 1153049059767681072) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 7379400270195359711248) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957943850287122137102) (lf 98967589650476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551661581) (lf 6789194527430081380360) (lf 59928551661581) (lf 59928551661581)) (lf 16577880279)) (node (node (lf 84023517546404981246148614) (lf 7084252369413516525592) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 8265096213702441074752) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364884) (lf 8781388847497343172622) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326223)) (node (node (lf 8117414155484147122316) (lf 900805692213231644) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107974297) (lf 738675560569667598) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832738461) (lf 8560081973902582349860) (lf 14832738461) (lf 14832738461)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 4362330141) (lf 10469310492) (lf 4362330141) (lf 4362330141)) (node (lf 101717040857240) (lf 936833944174329870) (lf 101717040857240) (lf 101717040857240)) (node (lf 6375989279) (lf 1153018272636338212) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624254603) (lf 1008895937198424092) (lf 13624254603) (lf 13624254603)) (node (lf 31338833158153) (lf 1135012667535654942) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 1071964473856475204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 1153055656837546032) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398537) (lf 774698303697960976) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403519221927) (lf 109962706092076) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 9002803816279254106120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 135805189939383)) (node (node (lf 118207768879239) (lf 85772107743256) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702859493557) (lf 123158187999296) (lf 134702859493557) (lf 134702859493557)) (node (lf 6376054807) (lf 6789149494732342476814) (lf 6376054807) (lf 6376054807)) (lf 3277079))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 6510092313) (lf 8265006121918684200988) (lf 6510092313) (lf 6510092313)) (node (lf 1466523) (lf 828747553654112278) (lf 1466523) (lf 1466523)) (node (lf 827459) (lf 8707800041680603316260) (lf 827459) (lf 827459))) (node (node (lf 112709673787531) (lf 123156241842216) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416811) (lf 14362001438) (lf 59926672416811) (lf 59926672416811)) (node (lf 125358554316997) (lf 1099009161364930670) (lf 125358554316997) (lf 125358554316997)) (node (lf 16040943819) (lf 8707908152260916215888) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845489248256136) (lf 79170072018960) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 26941189365801) (lf 1008901980485697582) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854109071898083468) (lf 9003074032256896827400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141304224719069)) (node (node (lf 204823) (lf 83568118530072) (lf 204823) (lf 204823)) (node (lf 65424767508519) (lf 15033172046) (lf 65424767508519) (lf 65424767508519)) (node (lf 712729) (lf 6493992585651732906004) (lf 712729) (lf 712729)) (lf 3162407))) (node (node (node (lf 1122439) (lf 734172510832263184) (lf 1122439) (lf 1122439)) (node (lf 88255274414891845003001860) (lf 98959536488478) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980123837) (lf 1071946881670430756) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 7231916401692590342182) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750411) (lf 1008905283517022260) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739125901) (lf 954862082686615592) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047094345) (lf 6124958618387998687240) (lf 7047094345) (lf 7047094345)) (lf 1648378493358686254)) (node (node (lf 46732801155093) (lf 7822230214356251344912) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783057) (lf 116560312827956) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912656949392) (lf 8707601870102859120652) (lf 114912656949392) (lf 114912656949392)) (lf 17249050849)) (node (node (lf 101715094446217) (lf 9298023787849274884120) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 738675560167014408) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 9003074038853966594068) (lf 1810587) (lf 1810587)) (lf 3506485))) (node (node (node (lf 79791760605869320014209028) (lf 89620398538776) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035923583015338118) (lf 11677319198) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575599) (lf 936845489918836784) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 1153051258119880742) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973581) (lf 7084234350616960499728) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 1008922871206674472) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 9002749773083725561864) (lf 15772262603) (lf 15772262603)) (lf 68727329169461)) (node (node (lf 954848893111279762) (lf 1134986279256702992) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1482805) (lf 8265042170506912530496) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 9003056020057410568204) (lf 5704818709) (lf 5704818709)) (lf 3293449)) (node (node (lf 6241361941) (lf 864776894657314844) (lf 6241361941) (lf 6241361941)) (node (lf 4362543159) (lf 747682759690207244) (lf 4362543159) (lf 4362543159)) (node (lf 8389369933) (lf 7231871364596804927524) (lf 8389369933) (lf 8389369933)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509813785) (lf 7084333436405832597532) (lf 6509813785) (lf 6509813785)) (node (lf 516147) (lf 1098963530759962638) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 8707691955289546227748) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 4496621598) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57728186064937) (lf 954875276826345502) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 1044949473161969744) (lf 565315) (lf 565315)) (node (lf 13282128667113555558440) (lf 8707908139066776682552) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114908697059469) (lf 864770297587548176) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384971431) (lf 11543363628) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 8560117987306438590472) (lf 130305886871693) (lf 130305886871693)) (lf 974905)) (node (node (lf 819738705199775878) (lf 810731499300306968) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103915996881045) (lf 13422411848) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164759) (lf 9002803819577788989454) (lf 135804116164759) (lf 135804116164759)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 10625756967207314849808) (lf 7822338307344378200092) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 4362575925) (lf 1098963531296833558) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 1153035864822644772) (lf 1892581) (lf 1892581))) (node (node (lf 112710479126669) (lf 810742501865848876) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416805) (lf 16912449566) (lf 59926672416805) (lf 59926672416805)) (node (lf 15436792008) (lf 140753864188020) (lf 15436792008) (lf 15436792008)) (node (lf 68726792233005) (lf 9003074085033454960744) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5570207763) (lf 6420241635954756255760) (lf 5570207763) (lf 5570207763)) (node (lf 26941189333009) (lf 9298167915131978907694) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523156041) (lf 6493893502061884063756) (lf 44535523156041) (lf 44535523156041)) (lf 1153060608667254972)) (node (node (lf 1677893641) (lf 7527046284777389129752) (lf 1677893641) (lf 1677893641)) (node (lf 93694038668630720082395158) (lf 117661971955796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 696393) (lf 8707601874500905631764) (lf 696393) (lf 696393)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 89619861667856) (lf 11208417415) (lf 11208417415)) (node (lf 125355869642914) (lf 123151745089566) (lf 125355869642914) (lf 125355869642914)) (node (lf 12684992669) (lf 792724804284579878) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 1153018272770555942) (lf 7315693637) (lf 7315693637))) (node (node (lf 81605370723237347941498886) (lf 12886237248) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915728511117) (lf 954868679756480552) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 8707502788712033533960) (lf 14027399365) (lf 14027399365)) (lf 7986913395)) (node (node (lf 83418980840614172431630340) (lf 8264961079325340647440) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318457409680) (lf 138550545711156) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839167571) (lf 6494001588452941152268) (lf 5839167571) (lf 5839167571)) (lf 141304157438144)) (node (node (lf 828746454143238280) (lf 112160387203096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968320663) (lf 882790748243132424) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 6125057705276382412822) (lf 1728715) (lf 1728715)) (lf 3473719))) (node (node (node (lf 110511187435657) (lf 954852741401444376) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833174565) (lf 954862082686615582) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564847) (lf 1098975076504469552) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 8560172052492199690288) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 8264825971336519286800) (lf 26939175854089) (lf 26939175854089)) (node (lf 25841409253391) (lf 15033172008) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 6789149491433807593480) (lf 1679437) (lf 1679437)) (lf 1135041812513980628)) (node (node (lf 1237015) (lf 8265105194513416765456) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 112163071557696) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 6051198666989325418510) (lf 117112149942421) (lf 117112149942421)) (lf 3244301)) (node (node (lf 85837127663780156267462668) (lf 954848888546902044) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543157) (lf 936833944040112140) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 8781397866791225835556) (lf 15101305037) (lf 15101305037)) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 1946361873) (lf 8264952078723155656732) (lf 1946361873) (lf 1946361873)) (node (lf 1564861) (lf 698140415546802196) (lf 1564861) (lf 1564861)) (node (lf 141302345474257) (lf 1153022670682914852) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42334217707533) (lf 1335326) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154485291) (lf 117653516173342) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 1071984265065775208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542600) (lf 9076861034940148318264) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316510998665) (lf 954842291477135376) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403384938639) (lf 9298167914032467279916) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 8560172030501967134728) (lf 130306960629957) (lf 130306960629957)) (lf 860217)) (node (node (lf 963870386017198214) (lf 954846689523646488) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9002857885867424759972) (lf 13690847308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 9002947934765865107470) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211553))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (node (lf 1351843) (lf 10469621788) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 792723704772952100) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 9076843009546522525732) (lf 1925351) (lf 1925351))) (node (node (lf 918820095555379338) (lf 1008900885470511148) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 90673421238059478307651620) (lf 94563234840616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15436791942) (lf 6124949611188743929864) (lf 15436791942) (lf 15436791942)) (node (lf 1067481769849749676) (lf 1153055660595642472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013707411) (lf 94567664025616) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 7822284277342989189172) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553310987325458780586000) (lf 8559928838321111941132) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249001663)) (node (node (lf 1677893641) (lf 7084360455804573614104) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123407757334) (lf 123159664394326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 598041) (lf 1153011674492731412) (lf 598041) (lf 598041)) (lf 3440941))) (node (node (node (lf 22541129293831) (lf 864780748316999696) (lf 22541129293831) (lf 22541129293831)) (node (lf 30239724216359) (lf 864785690750451742) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 1044926383417786406) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 8707691956389057855526) (lf 15906709733) (lf 15906709733))) (node (node (lf 783705509597364358) (lf 1135023665269669972) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936768500368374268044) (lf 1135012667535654952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399305) (lf 6789068426640514777096) (lf 14027399305) (lf 14027399305)) (lf 16577880275)) (node (node (lf 117108257235091) (lf 7822284257551779889168) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 8707655913298387664908) (lf 16309215443) (lf 16309215443)) (lf 3260675)) (node (node (lf 237595) (lf 116558433779736) (lf 237595) (lf 237595)) (node (lf 9076626847213796245654) (lf 1071941932593037320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 7674584207470803320854) (lf 1810525) (lf 1810525)) (lf 3440955))) (node (node (node (lf 109961364447366) (lf 89620666892316) (lf 109961364447366) (lf 109961364447366)) (node (lf 26940786663433) (lf 954863182198259742) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691389105) (lf 1044936279022436408) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040927463) (lf 8707908134668730171440) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398543) (lf 6420169578360718196752) (lf 44533509398543) (lf 44533509398543)) (node (lf 91277957943850287122169894) (lf 7379481350381815316524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 8707610875103090622472) (lf 44535388872717) (lf 44535388872717)) (lf 1135041811574325428)) (node (node (lf 47832447049751) (lf 138548129792016) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 12885540928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 7231862345302922264590) (lf 134704470204565) (lf 134704470204565)) (lf 3162383)) (node (node (lf 990878240020267148) (lf 774704900767809564) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825541145) (lf 1098963530625744908) (lf 3825541145) (lf 3825541145)) (node (lf 16980353237) (lf 6789194542823244169252) (lf 16980353237) (lf 16980353237)) (lf 3457357)))) (node (node (node (node (lf 872488965) (lf 3228009) (lf 872488965) (lf 872488965)) (node (lf 6509797393) (lf 7379562406379015110684) (lf 6509797393) (lf 6509797393)) (node (lf 1564851) (lf 1044920335634071572) (lf 1564851) (lf 1564851)) (node (lf 140752589668560) (lf 9002893903664964468772) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 81000834017446539126980612) (lf 100066497314856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452171) (lf 963886874261880862) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276964864197) (lf 1108015258624950299) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7449976939) (lf 9003056050843736145988) (lf 7449976939) (lf 7449976939))) (node (node (lf 792713258540826760) (lf 774698303698042896) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781505959783715651726) (lf 9298023799943902789678) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 8560226073697495678984) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 14020088513050675216444)) (node (node (lf 31337759301653) (lf 774702701744554008) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857885867424645268) (lf 123158993305676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272585) (lf 9076861011850404134926) (lf 6510272585) (lf 6510272585)) (lf 3195173))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 936838892849070116) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 9076870031144286797860) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 95668451000366) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 95662746484776) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120437257) (lf 8559919828922833928200) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648378493627318350) (lf 9076897092324469669996) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7748434236364146507923) (lf 95667175669776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681310224) (lf 109963242962996) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912724066449) (lf 6493992581253686394892) (lf 114912724066449) (lf 114912724066449)) (lf 140753999085758)) (node (node (lf 3825410057) (lf 7822284261949826400280) (lf 3825410057) (lf 3825410057)) (node (lf 105015777091735) (lf 129752774959212) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608356753915930) (lf 8707691946493453205524) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244337))) (node (node (node (lf 79791760533807327459983364) (lf 10939924496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120682653817520134) (lf 864786790262095902) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 1107976778201088038) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 9003056034351061729318) (lf 16443613413) (lf 16443613413))) (node (node (lf 95667176464518) (lf 5756068777307456864272) (lf 95667176464518) (lf 95667176464518)) (node (lf 8707709974640019669132) (lf 112155421147176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 7231862342004387381256) (lf 128106595131529) (lf 128106595131529)) (lf 2007157)) (node (node (lf 117108525703317) (lf 8265042144118633463824) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308936883) (lf 117659958689846) (lf 16308936883) (lf 16308936883)) (node (lf 5704933445) (lf 8560226075896518934540) (lf 5704933445) (lf 5704933445)) (lf 3178761)) (node (node (lf 1269899) (lf 138548666662936) (lf 1269899) (lf 1269899)) (node (lf 35737953558581) (lf 698136016963354636) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 9076861016248450646038) (lf 6510321693) (lf 6510321693)) (lf 3350935))) (node (node (node (lf 2885804043) (lf 810737553593761820) (lf 2885804043) (lf 2885804043)) (node (lf 57727112241161) (lf 105558351282206) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728441) (lf 140749837656120) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577847527) (lf 8781713125362212110384) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473613) (lf 7526974222785304559632) (lf 3288473613) (lf 3288473613)) (node (lf 97318524510375) (lf 100067101294636) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 7231916385199915925512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577880247)) (node (node (lf 84023517546408279848181766) (lf 7379400274593406222360) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 116561118134336) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 9002749776382260445198) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195157)) (node (node (lf 2080563215) (lf 918820090991149084) (lf 2080563215) (lf 2080563215)) (node (lf 106115288719513) (lf 747682759824424974) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353181) (lf 8707655926492527198244) (lf 16980353181) (lf 16980353181)) (lf 3244369))))) (node (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 6509813789) (lf 1134992876326158364) (lf 6509813789) (lf 6509813789)) (node (lf 105565532897432) (lf 1044920335231418382) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101321431) (lf 7231952429390097743908) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 10940022812) (lf 11476787339) (lf 11476787339)) (node (lf 57728185999397) (lf 109956397858846) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231151792) (lf 1098986071620747332) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892519) (lf 1153056756349190192) (lf 1892519) (lf 1892519))) (node (node (lf 5436219409) (lf 783705503086919696) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155279) (lf 9298059827641410191404) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082829) (lf 1153018270757289992) (lf 114912724082829) (lf 114912724082829)) (lf 1112522164304265398)) (node (node (lf 118209782161559) (lf 9297861658262689251352) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 9298167925027583557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986667543) (lf 7231916388498450808846) (lf 7986667543) (lf 7986667543)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 6510092305) (lf 105563585773596) (lf 6510092305) (lf 6510092305)) (node (lf 1400987) (lf 1044920335768289302) (lf 1400987) (lf 1400987)) (node (lf 876647) (lf 8781587017975575740452) (lf 876647) (lf 876647))) (node (node (lf 95118293049483) (lf 1335336) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403964965) (lf 1135024762163740702) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909065) (lf 1108016360619688046) (lf 15503909065) (lf 15503909065)) (node (lf 16040943787) (lf 9003056057440805912656) (lf 16040943787) (lf 16040943787))) (node (node (lf 936845489248239752) (lf 954842291477217296) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416622125) (lf 11677581358) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232238784527) (lf 9076861008551869251592) (lf 52232238784527) (lf 52232238784527)) (lf 141304224719037)) (node (node (lf 31337759301641) (lf 954846689523728408) (lf 31337759301641) (lf 31337759301641)) (node (lf 30239992635415) (lf 1135030259721961550) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510256201) (lf 6789140490831622602772) (lf 6510256201) (lf 6510256201)) (lf 3211559))) (node (node (node (lf 10134610055) (lf 79167186255888) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 100059182333982) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 1098968479434702884) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 8560081975002093977638) (lf 7852597349) (lf 7852597349))) (node (node (lf 43433863667727) (lf 12080930868) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511141) (lf 1135006070465789992) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416009) (lf 6493893499862860808200) (lf 5436416009) (lf 5436416009)) (lf 16040943791)) (node (node (lf 46732801187861) (lf 8264952072126085890064) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 117659824472116) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159329734800) (lf 9002749775282748817420) (lf 123159329734800) (lf 123159329734800)) (lf 17249050817)) (node (node (lf 828746454143238280) (lf 8265042148516679974936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 100617327796375) (lf 747682759421771784) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 9076861015148939018260) (lf 1827027) (lf 1827027)) (lf 3359031))) (node (node (node (lf 84122371432583) (lf 774708756306296856) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981061849222) (lf 1135002771930857502) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581247) (lf 1044931880975925296) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 8560118009296671146032) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 7379382255796850196496) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026184060967) (lf 14227767336) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 9076536749378697986056) (lf 13758980235) (lf 13758980235)) (lf 139104664576181)) (node (node (lf 954862087250813074) (lf 8265096187314162008080) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 29140480991253) (lf 109964048269376) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 1153049057351761932) (lf 64327135043605) (lf 64327135043605)) (lf 3326217)) (node (node (lf 4093878285) (lf 900805692213149724) (lf 4093878285) (lf 4093878285)) (node (lf 3825655849) (lf 792718755963994124) (lf 3825655849) (lf 3825655849)) (node (lf 6241755165) (lf 7674593222366639472676) (lf 6241755165) (lf 6241755165)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 4362330129) (lf 95667980976156) (lf 4362330129) (lf 4362330129)) (node (lf 516139) (lf 1098956382659313678) (lf 516139) (lf 516139)) (node (lf 794719) (lf 8781478931584518651940) (lf 794719) (lf 794719))) (node (node (lf 1155085) (lf 98966985670686) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 963882476215304222) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 1062963871671484496) (lf 1613893) (lf 1613893)) (node (lf 128108541542600) (lf 9003056044246666379320) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316511015049) (lf 900799095143383056) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403384971407) (lf 116559775957036) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 8707691939896383438856) (lf 130306155323589) (lf 130306155323589)) (lf 958569)) (node (node (lf 963853893275631750) (lf 819738698689265688) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702859460757) (lf 116561655005256) (lf 134702859460757) (lf 134702859460757)) (node (lf 16577716439) (lf 8560117990604973473806) (lf 16577716439) (lf 16577716439)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 10625756967207180632080) (lf 8265060165114212745244) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 4362575917) (lf 140747891458070) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 8707908128071660404772) (lf 1925349) (lf 1925349))) (node (node (lf 112711552868493) (lf 900814494413422636) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416781) (lf 783720896249823272) (lf 59926672416781) (lf 59926672416781)) (node (lf 14362935430) (lf 140753998405750) (lf 14362935430) (lf 14362935430)) (node (lf 139104127590573) (lf 9076861061328427384936) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3422740499) (lf 6641602564839673528336) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622097) (lf 138550143057966) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412365) (lf 6789041407241773760524) (lf 53331750412365) (lf 53331750412365)) (lf 1139544861982818492)) (node (node (lf 3825410069) (lf 8264916047727113371672) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 123159530176596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696345) (lf 8781388850795878055956) (lf 696345) (lf 696345)) (lf 3326247))) (node (node (node (lf 1237127) (lf 774708755769425936) (lf 1237127) (lf 1237127)) (node (lf 125356406513826) (lf 327710) (lf 125356406513826) (lf 125356406513826)) (node (lf 16980091053) (lf 828753601303609382) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 7231952430489609371686) (lf 7852564549) (lf 7852564549))) (node (node (lf 81605370723245044590043142) (lf 112161125417036) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130304007577741) (lf 963875879145439272) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012101) (lf 9002650693891923230728) (lf 15638012101) (lf 15638012101)) (lf 111830139851395719213236274)) (node (node (lf 83418980840616371656237060) (lf 100065222246416) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 864788446912544912) (lf 864791189248278582) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 7674593209172499939340) (lf 14430150867) (lf 14430150867)) (lf 3162371)) (node (node (lf 101165338640520) (lf 10201186328) (lf 101165338640520) (lf 101165338640520)) (node (lf 7010591510958326464662) (lf 936833943771676680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 6493992586751244533782) (lf 1728667) (lf 1728667)) (lf 3211577))) (node (node (node (lf 83572548509830) (lf 1008895936929988632) (lf 83572548509830) (lf 83572548509830)) (node (lf 22542605918217) (lf 1008905279020367902) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 1107982275759226928) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 9002893910262034235440) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 83572547584016) (lf 44531361898505) (lf 44531361898505)) (node (lf 34637770711055) (lf 1135030259721961512) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 7231871349203642138632) (lf 44535388921869) (lf 44535388921869)) (lf 1135041812513980596)) (node (node (lf 17044108140563) (lf 117657408552976) (lf 17044108140563) (lf 17044108140563)) (node (lf 64324987297813) (lf 9298077853035035983936) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 6051207674188580175886) (lf 134705007206597) (lf 134705007206597)) (lf 3260685)) (node (node (lf 103914386137229) (lf 1008892084880654364) (lf 103914386137229) (lf 103914386137229)) (node (lf 31339638497305) (lf 1044920335097200652) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980386013) (lf 9002758795676143108132) (lf 16980386013) (lf 16980386013)) (lf 3260741)))) (node (node (node (node (lf 1335435) (lf 3195235) (lf 1335435) (lf 1335435)) (node (lf 4362313753) (lf 98966515908636) (lf 4362313753) (lf 4362313753)) (node (lf 1548467) (lf 738675560972320788) (lf 1548467) (lf 1548467)) (node (lf 123709958095056) (lf 7674728330355460833316) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42334217805837) (lf 94568939094056) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 123151745400862) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 1099005862830047336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638249672) (lf 9076897063737167347768) (lf 15638249672) (lf 15638249672))) (node (node (lf 114908697043081) (lf 1008885487810887696) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010555477762724118670) (lf 98967723868206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 8707745983091911983112) (lf 121509793800333) (lf 121509793800333)) (lf 1024123)) (node (node (lf 963870385950048390) (lf 1008889885857398808) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424759956) (lf 8265096220299510841420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272597) (lf 9003056021156922195982) (lf 6510272597) (lf 6510272597)) (lf 3244321))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 116558702215196) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 828752501791981604) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 1153049058962374692) (lf 1990887) (lf 1990887))) (node (node (lf 918828891648401546) (lf 11544059948) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90673421184014633310388236) (lf 11543085096) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 6493884492663606050824) (lf 1646665) (lf 1646665)) (node (lf 1135037413930401964) (lf 1153056760107286632) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161191059) (lf 7084333429808762830864) (lf 14161191059) (lf 14161191059)) (node (lf 35737416572945) (lf 8265006135112823734324) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396644407632502259728) (lf 8707502790911056789516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17248936159)) (node (node (lf 3825410057) (lf 98966247473176) (lf 3825410057) (lf 3825410057)) (node (lf 101717107957927) (lf 138552827412566) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792315561036808216) (lf 9002758786880050085908) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3457325))) (node (node (node (lf 22541129293829) (lf 918813493921341456) (lf 22541129293829) (lf 22541129293829)) (node (lf 88858040197222780681601030) (lf 963864884028997662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592311) (lf 1062940781927301158) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 9002839861568947552294) (lf 16443580645) (lf 16443580645))) (node (node (lf 79174434898054) (lf 15033720928) (lf 79174434898054) (lf 79174434898054)) (node (lf 8707709976289488486564) (lf 954873077803057192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012041) (lf 6125057697579801018376) (lf 15638012041) (lf 15638012041)) (lf 16577880243)) (node (node (lf 99516339626131) (lf 8265006115321614434320) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 9002803818478277361676) (lf 14430134419) (lf 14430134419)) (lf 3350935)) (node (node (lf 253979) (lf 8265105198911463276568) (lf 253979) (lf 253979)) (node (lf 9076653869361651826838) (lf 1098963530357309448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 8560027923010472411158) (lf 6510321749) (lf 6510321749)) (lf 3473723))) (node (node (node (lf 109961364504713) (lf 89620666974236) (lf 109961364504713) (lf 109961364504713)) (node (lf 57727649128487) (lf 12214255646) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197744825) (lf 1062950677531951160) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577798375) (lf 9003056039848619868208) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957193) (lf 6641530507245635469328) (lf 1140957193) (lf 1140957193)) (node (lf 91277957880799342247591950) (lf 95669054717996) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 51132727140365) (lf 9002758780282980319240) (lf 51132727140365) (lf 51132727140365)) (lf 2023543)) (node (node (lf 84022336846697872777953286) (lf 702645106767003672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593222676) (lf 1135012667535769664) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364932) (lf 7674584203072756809742) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211535)) (node (node (lf 990895282651873428) (lf 783712100156768284) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 94298575369917379513745432) (lf 1107970729880502284) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14832803997) (lf 7231916400593078714404) (lf 14832803997) (lf 14832803997)) (lf 3490125)))) (node (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 6510092317) (lf 7527136358968959959068) (lf 6510092317) (lf 6510092317)) (node (lf 1564843) (lf 1062934734143586324) (lf 1564843) (lf 1564843)) (node (lf 140752589652176) (lf 9076680879959936892964) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 81000834017453136398098436) (lf 112161125400616) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8633859947400709554314) (lf 1008922871206674462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 116561924391109) (lf 1108015261108060268) (lf 116561924391109) (lf 116561924391109)) (node (lf 16040960235) (lf 1153049061109858372) (lf 16040960235) (lf 16040960235))) (node (node (lf 936828446616682632) (lf 783705503087001616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781505959783715618958) (lf 109962840309806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 8707908112678497615880) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 14020088513050138345532)) (node (node (lf 1677910037) (lf 783709901133512728) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 9298167931624653324364) (lf 1499191) (lf 1499191)) (node (lf 794711) (lf 1153051256509267982) (lf 794711) (lf 794711)) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 29140078370853) (lf 138548935098396) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 936838890701586468) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 1153052357497307172) (lf 1990819) (lf 1990819))) (node (node (lf 25840603766799) (lf 11678277678) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390292645) (lf 963865983540641832) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028805) (lf 8707493781512778776584) (lf 7047028805) (lf 7047028805)) (node (lf 1648378493627318318) (lf 1153055660864077932) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1220629) (lf 9297942718657935556624) (lf 1220629) (lf 1220629)) (node (lf 11215908654132547092496) (lf 112162266251316) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085556881) (lf 6789140486433576091660) (lf 123709085556881) (lf 123709085556881)) (lf 140753998954686)) (node (node (lf 84122774184073) (lf 7896071238244798824472) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505339063) (lf 698134917183275016) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827037) (lf 8707908119275567382548) (lf 1827037) (lf 1827037)) (lf 3375413))) (node (node (node (lf 79791760605864921497911300) (lf 1134996725959720976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 95662746484766) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 140748629696550) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 1153049059096592422) (lf 15906676933) (lf 15906676933))) (node (node (lf 95667109314694) (lf 684626310210977808) (lf 95667109314694) (lf 95667109314694)) (node (lf 8707709976289488437388) (lf 1008918473160097832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 7674584199774221926408) (lf 128107132035209) (lf 128107132035209)) (lf 8389566549)) (node (node (lf 117110136316053) (lf 109960827043856) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 8707800028486463782924) (lf 46734814781461) (lf 46734814781461)) (lf 3211529)) (node (node (lf 1286173) (lf 85764591566876) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 698139315498287116) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820749) (lf 1153051257046138902) (lf 6241820749) (lf 6241820749)) (lf 3375425))) (node (node (node (lf 5033287691) (lf 864780749122306076) (lf 5033287691) (lf 5033287691)) (node (lf 31339370061861) (lf 954868679756480542) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197728433) (lf 936856485035114564) (lf 141300197728433) (lf 141300197728433)) (node (lf 1958119) (lf 9003074054247129382960) (lf 1958119) (lf 1958119))) (node (node (lf 5435957261) (lf 8264843985735028801552) (lf 5435957261) (lf 5435957261)) (node (lf 97318524510351) (lf 105564659515436) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827885064449117683724) (lf 7674638242969750470664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16577781975)) (node (node (lf 100615582834835) (lf 7526974227183351070744) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322573461) (lf 9298113881832055013440) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 9076536752677232869390) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277077)) (node (node (lf 86441664369572064459407374) (lf 85767141785628) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288703129) (lf 792718756098211854) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 8781442902787499622436) (lf 1826911) (lf 1826911)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p28138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40e61c58166a06f120471650358e0e19f42825033859a3fe60f78ff8a0630b9c12d502f8d6640b631d86eca05712343278563092d40a60288f34a04f153c2ca50258da2198c32050238aca125a810c3ab202d407e38a870f1c120e2c714501d804200746a043d790221d921eac3d5083a0f5a80dc1091fc105e601c81fd02f13e161188f84a0331bb41ae86b8a02f08cc806501588ce3bda809c7a90ef320b43bc5011846609e412d900f9f7a0182806c66f007a09723c2c8250f090e7602584b087330e7420b8398a01717ac804c6070c2d3c4e0288f12a00f05742fb857aa00b14ec378500389b2065632c868e832306540088190849308d412446f58266058a378c5eb0c2d1ae637a86310de11ade35c862f0d6d400638b85e5012a3df435682b91fff20f43dbc8290f6d3ff637086e316fd094633382509ff715b42e94ff9810202ca7fbc6d10ddd3fd636886630ddd3f567ea8fee9fe70efc1dc84289fdb3fb44e1820f13313fc62f88fef8c12185a7f6c20904422a0a7f5c469079d3fa6099818e9fcf1c5469a4e8b8fba2082744ce8b1d4e1c4c7444e8b8e2a1c3c7454fe58266059a7f1c08101a93f8604080b69fbf3bc421486d706c53f7636886f29f3f104c7cf883482b305647e94fdb9eee276c7ecc21113313dde1048223155108567bb8215130a080c4cc4fd78e9218727eac5eb0bda12927bac44108ce121a30fcf751fa9187630f85bf0c391f6e20987e70fb51f2e41787ca9fab3f544c18203132d3f56104821513dd3f4e2fb8ec49fa33f447e98227042226427e9cfd1132e083c4e04fd18412088c1108a8083f307640fc4fcf810202d27e6c1dd03b202d273cc08101ad39ae7358e7891db08e414c801a91bb237c46e820711d93f2e23284829f931a043654e978e1e1c5474b4fa986823ea27e3c35908513f1620d842705a93f0e11b86810c813f0611981a10756016c7dfc25d1f7b03743ae496b89ba1a3a4a5c681008609924a2c96b12961b7c4a2496b8dc21b8c4b54fbb80be1e763ce8fb990661d7a3dec82d0f793ede346825b1f6b037440c4fb390621d727d8c8f3040e240a7d7c011002a035a7d6c297062d3eae4ac8901040a24627d4c34311e6248410289029f4f3dd47d2c901040e24627d1ca3d12e2080c5544fa18cea1a427cfc8430fa53e7622c84729f372d9c7ccc68b15a53e5e24684949f2b17142e8851c943b2d9c545820b1391090e118824293cf28744f3820b12f93e4e40d868c8e371c5c38d4f9183c223ca6a8c0f7020604046a84f8f83fa240a7c6c717086e1c6a7c5c6750d1d3e262468649097612527c3c6cb052e10a2369c6d30ba53e161b4864b005609127c1c6eb0e553e0609981649eff182c381873e9efb10ec356871e9ef7119c30487490e7e19f422285ef0b731cb434f8f708a0b18247bd44ff89fe16e42824f7b8e923de623387409eef261410489f09eeb088c10e821112ed3dce2fc872c9ee31cac39686d10cba19023a9c007000a13d404d448b846a19941c4824e8913122c20a84888ea300343a987509edf1a942754f6d810a141c05b4f69809e3da27b5c3411df13da62c98f249ebb164c7ae4e799cce1c3473c4e6b8e2a1c2c7354f6788da1d0a7b2c8050ec53d8e32582429ec308dc1e082668adf134c34b456b8ad615bc2e94f5f846e19ec1324f5d879a3cfa7adc087061603527acc6570d213d5e3418f558da20f14383436186c210a27a9c35907a13d462ba8166832704cc0c947d1904a1f427a7c23500353d362a785d29e97133c3d14f498cbe14542524f4790661df2411c8311045302e60585d29e8b199c2504f4390221fc27a0c8330f393cfe36887069e7b134c3d1c67909611d5e3ab87a2811b0774046430186020bf42144805904a201279dc08901ad3ce633f8f378d0e0c6279ac68709613cce342826684d308dc1344f3182660632797c53b0c2d1e2e2f8878a9e5b11340fb4f2b82b2006a794c155003507de2fb81f69e4f17cc2bc4f258d0612d2791c68709693c460ec8f109e4308dc34382689e3f110c243476d905a1db278ecb9d0e922db2787c1d91e1d3c6e5ce874517413c66412877e9e2f1b443764f1590661faa789c68704cd1ece41c87b29e0707647814f118bf63c3e22181f89e1b1fc440887a09e17110477748038fd620cc40140b18bf602c2784c7c3105e1e1a40ac62b102a1fa2781c5fd1e053c1e3f5883310353c160ee80d69e0711440fc4f018dc210dc38e4eff8f8620bc41d4efd852e0c6277dc6770d1d1a6632b86ef0c6e1a3a34bc6970c5a1a6277cc44109053ba621a8ee89def0ffc7644ef587b23bce21183209de308e411d84289ddf0a5c16d4eed83920dec0e74eeb807e01ca774c7170bd21b8438e4ee79dba11ca772c5af171d2c1e218842f160d1f0641c87c09dc70d64770c297088e10a276fc71707da1b84239871b1dbb20dc3f04edb8892056c7624ed992be083c5454ed786ae0ec276ac15f03a13b4e32b868e9da3198c2514ecf8f36037641887a481b7036c00780dc8fcb14fc29d874912be1f941078b668fcb14ec545475b8eb61f923ddc8290f751ee642187b89d9b04cc00d4ecb8a9e15ea41bc839106d1e3e421878e9d9310fc2414ec7888e0b5a40ac831102902c60ec80b10f1711340fc47598eb21e2a0fbc1d902ba07da762c1d903ed) (q (ReplayFast.packedGroup 6 0x16446f380370b22379c84e876519be0024385870f1c5638a471685931baa05346d4904f1c2e192401190408b23428c84e414d8352002400f909f02561d7c3b388330fba1cc43f5877d1042389c33690231c2e053471286450d19053633185910e46156c7fa83650299408e246864920451d9684e8cdf00121c2c3878e2b1c521d947ab8dd48ecb00243858e2b0e1e38a48568de7006e06a43b2909f00c236a4011904f1c2d1d9600490ad1bce1d9440887ad202e0e7c3418f3ea15b1a141e18f3e9fc70c0c7f14ffb80a23c8a2b8c5711ff542ae246849684bb08cc12e43a5846619bc1d250a98c921a32853c0e300bd429632e8590904f428400446bf904e20840048e2d0e62389c33686bf0c461a3284cc2372131428e0048f13846e3c4c1e190a18e1638aa84fc01f036a018284ec0090e2a3822818c2332061426e11b83c31e2542661e08f12a12f19bc8225095809612d2849c649212319b4346508f90621e9480b504f8da23ee6331904e9f671a147dc47759f661dd2846c69f0e461ac2745ce8b0ecd422e2b08060a0bf071403a458f8b1e417a844c679210f12dc2585085809e164c25950838be615ea840c67920ff01142584e2380a212c2004c009096e1a5c711507d90621dd283dc4b70d2d41e625b868ea0ef182430d4007800e05da828c8430fa6104a004ce230012012c6bb804519be013c6ea86790d2203ac8285075846603b417280631f7a095a839c12b033e1594016814ca08b08cc13a9044a0e30bfc06d48158cee2052837c6551fb941b61cf8176a0d718ec36550518cb2195c70b90511c510026711800919be418e33c84d7096115fe11b8f128afb15f42e0857ea0bb070c037505b8cae3e82826c029025615940f08148a06f17dc0fa501d8c5e1b2a61ec423062d205682687068d9f0b841a646cd8cee3d6235ec419062d1a7626e819482f700b42b2812b092e05ec3f4800b90621e02004ce230012416c00543a58746097202bc38b081101561c1837b0851002e1d2800b00ae03848318de7046609d46fc867920ae385c02a8e2b0ce603ac6bb808101b238ac1848e270d22123432b86551c523894366902b0d3a20522b9c38b02d5015600590571c2e418c6f382751bf209e4704805500a61af43f888110f5a15cc80e43bf87720efc81d4573a06e19e411980e10d9e0b8418383091c4e19c4826825f073e100420387070ae6164c77646cf8102038406c4573987a40ec1a9400b801600dc0198de71aee41a482e43a581ee3502005c573001638ac8318de70ce608cc0dc80610eca20443d6825d074a1b3c70445738cf2008c2b9506986063d7a833c6390035419617080d8a0c741747af8303203b03ac6bb462b8a321282005c00b1bce00dc80e862b1c1206e43678060a03b19dc61e8023203a385c32c84cf096612842c4858f20c3145c28585d28c5700dc0de862b00c1417e2c485d2801719dc61e823704ca099c82b83c307920f3470b8e091baa123401181bd006a01843af88330fd6002c8158497020238a42ad8df90cae1b44376844b060141760808df88013388c004905b8cf2416a1e5c3c9079610a282dc6430d211a6e0dc80628013388c34d8008a0a306a401a9050a0b319543925053846e099a34dc67920a61a6c7155053a0ae385c01190531bce00dc13c8e090d7a1fac419875f03720172829c679046e414c13350578cf241562678194a0a70f0c1e68e091baa06f401a90490cb2195c70b8e2920a3008c815856100b9413e2ba838b0de541363188690a097005405c40099c460024821c679205b19543484fdd8d3e1ad2032c46d0851018e031800100c93ee61e18266905712340118496902f1a7c365480b8382064a392c6770d211a9681686b08b231b4439186ec8013388c0048de7006e1a9470485910d9f1d7c41987eb0d9e1e8c2678e17091a008c24b902b0aca1af42ad8e291b5238ac1c583ab1baa07047f246bd891a1af22c8c679187a018c02f81a9036a008c80e8dd51b52385c267865909461284259854f0ae2142c2c885d28d9f00dc119875f0eca20cc40887eb0f5a097431486731c561e8c2678e170d7b008c24b902b0aca002c714838b1b511a9601b81bd00c618ae3af88330fd61d9440887ad006e1c347168e2b0d4a0e7c1d1862b0b263752352c23304ba19c482140098cf208dc0048e0904ce0f0c71586790d371c247ac8e288013389411b80091e2518ae33c84b30e0e133c3688e1702fa38a22b9ce17099e12c22b0cfb90fd512560f7816882fb008c815400b8046125c815855b1c52195c7ee4009873e06f411b86790e1a1c4c7168e2b1c520f341e483cb0cae1b446ea8641006a018c3af87670eba20cc3ee8831102e1fac4138781001218a4005817b0b02413425980232095002e3688c3d025636a42b084b50b12163c2e986a908520e3c39386ee80131a6c7158e290da2195c7168679187a12d42c085890b1e05f40bd8009000a04ac098812f1b5215842e986a51c4e002c61f862b0d9e20ac417880b092a1af22b0c5730e4a1bb224ac679187e30ec30284b1099e385c24b84950ac213c42de504d8cf216042cc84b3092e412e2678e16a09319ec34850478cf63d827dfc233034e0e8c7df8062a08b0b9412d50438e62389a820c27d0cde06a481fc061207b1d9c3ee88210d1940ee16682c10851) (ReplayFast.packedGroup 6 0x40e43ff87150e1604a469f8d491f66352a834c1c3205d413e3f8904d8c2214da819d0331bd1387e8238e19008a1c2c7928e1ea08f13447094fb3878a3eca822c56509253cce01680f300f613d47995039808201ba7bec46b08513c06246803b04663c02716c07d1a7603a43088de51a7638b47be43a5807a0e923bdcd431ec601ec27a861101961dec29a4e279bf213d43f687f10c2214d23ffce271a8504a6246807b1bf200a409487e88ee714d404d87730ffd389e27a802900f603a42468e270252156c2b287691b56026c0ef8f809c4f123403d84f5025240e269fc0e1022a184469f8e271ef941066eb8f63031d40e63f48492a06f19fc25a418f834a2622094c74f0252063a714c5eb0af138763378df71c06380485486831e7e20641cf908e9b9b3734385870f1be23d5c6f74dd39c52385a405c66f00761c2c3878dd30c921a3440d88191e2a03743f38e1704ba36944058dce9ba7374c70f8f571c3940ce38a8de2a05f3da46ea4193873e064a809c529096a19fc6f64e318a5212d433f8e309e0301ec0148f009bf300a46fc45878b0e380a808c2e504b5403620a83d8a003196425041a383462692704c0f51c111dee3bd87fe931f07f44c74fc188863b127dfc94f02ea25ba7dac35f027927064e08e0b1bc609dc6fa4f858bf607d2780cf011bf13dfe2e48616932f010c4cb4f7d805237e429a87f10fd92b261d1827b15913dee2ba8ed09c2701142574dd59baa384c3858e0a906701144194f6b89ce023277ac4691de93d8e0fe8dd69ec307f46e64f5b83fa3742783c4f51f2d3c063a787e89c5b34ec27a8de49c573c1c8544e299f6a42a2713ce0709ea34fa712c7f10a6d202e1cf880a9c2f00ec172866f04b5382601d82e504b6404c0674df989ea3e226f3c65f094137563868dd495b3184456c4dd58e2a38d26d4cad919be27ea6bbc0a1003535063a4848899bf17c40fa4c3f81e603fc6954c3b819a404c12d49c1938237ec1398de8938309ec1468de0932f0c144c1c68104c9210e78c800c907327044cb8205130512ce34384b2906719e425940c5818a1d420bdc19f02f520c601a8fc0905f09d483a482d806e4042414c2791f7d209e3378e26904b06c4826481388764002408c033212d203e01b9044901b042c819480984623d8a403c7171ef91ff67bd85048e431c5c390424184620902122c231048907b60ea81ec8927123424941ff83ae07fa12fc23304bd095e119825684b708cc12d4259846609623fbc7171e011c7638b871c8e3f1c5c38f47e7897e42ba3c6c7e70f191f7640987f68ef71f743bd47738fba1dca3b3c7dd0ecd1dc640887708feb20a43fa47c3905e1f0a3eac8390fa91f5e42187d68f8f210c3e34799904a1e623f8c82d0ff91e5e41687968ed720cc3b5474f90621d3a2dec80f0b791f5e40385bc8fab20242de44138faa104a3aac7d7082500363aa800c8e9f1d3c00647eb8e46197481747d383b240da3d7c67f0959094611a82508f4b0a1c7c2478b88ca3daa3c0c04d1ec11dfe0248f5a8ecb07643c5413d83b604f214fc239053d099611b826484c708dc13141f383b207ca0fac1d903e907ee0ec81fa849f08d4127424b846a092a126c23504990d8e11d83628d7f013466f45858d06421224bc04d208d0ea60249068874f11ac7bf437f80a23c8216fc511094101f608a806e801301f400487150e161c3c7048e2b1c520b662c98f5683cb0dfc21441e3808608dc181826480fb01f484e414985b2106416f407d8eca01f4827882680ff1344258407d9baa06946ea8de7001219bc1198765214212dc2688e170c9201fc03e8df904ee3894806407f9baa379c84e81491aee002401e90a1096e19bc11983ab1c5601f46fc827705ca096c3d787dd0d7d01f66ea8de7213a01f46d4807f1c59052601e80090eca42842688e170c9212dc337804500fe01f46d481e31bf209dc119868d1036206441988310fd61e9412d82e101be0024324848d002a02046a08029092e40ac2ad90391c5101f601e87652142134470b848d096e0f6c004866f046630fc61d812b0aca42bc01687f10fd21fbc4088831104a1eb43a787810efe0034839814903ca35dc03e83a704be03140bb43a7886a0e9c1d484130fa6210c3df870f06e507963b290a109a2385c00484b7215e1fc4408881f00fe1924022866f03ca41046fc41e58eca078e087806e80ff002401e87652142134470b848d096e01141198c3f187607140368da902561594857802d0fd21fbc41888250e9e1e043bf800d029201e40f281e300fe035c6bb4583808a12d203fc03d03fa05e403f807d02ee16142c183a707521f662de84130fb22032811c4bf204542863b280450962002434190a0a16303c47c750af805a408a713c2771c4d407e0228ff58cfe12c279ac0451e693b8e34f86b09c5b002438a901f1c123fd4716462b8cbe18aa4a5c4691dc51f6640987d884cf010c11b894b0d020c341898266a1470d940b3504f80861df2820c2770d193fd62408408874b09ec1d2426784ce3ede1db84289f6712042034f3383c2026a789c10f01ad389e11982e71f6d38967da868c99bf08dc1e68f328ecb1d9466f80090522382413e8f131bcd208611b83c30d0a098a400c23704ce09941db83008efb08dc7d9476599be0024265814c8b2320e4400414d99be))) (q (q (ReplayFast.packedGroup 6 0x3a8c33d81948a6b136c03944b38cce09320f1c0f32099026e0158e63132e3ae40218ac91b8e078c6ce86870afe0994170809b1ad6045403984d109ae13547518eaf1d561f9c29487e920fa1c5474a83c11bba03cc0c9409b8056398c021809b023636ca04dceab0c222b246e381e103c6367475580e90056398c4cb8eb90a52009403d808f00861dcc27684f51d46134424f84b30fa6402c514402b9592371c0f18d9d0056038408d81151d5635ac0d881e10c2225f402285351bba026c0fe876f0f3208aa4becded0056038408d8eab022a35ac5648dc70362078430880410a6a026c3b78799045e36a44be81c307e63a524bec97d19be271a04dcac91b8e00ac08a8d6b004a078c6ce807b03c2046c75580e11bda3ccc04d8ea309da3d14800849f1c763abc3e9827113f535d602080728057374c6ba802a9c3f010482e4e1d89a213543a9402b80562b7a6b7cd6b1b8e07cc0728f908057078c6ce8ac91b8e00ac6b78e3a805700ec0158e1d0f4a202474a82a11c320d4a70ec66f0f36037412d82e10e2a0d4474a8e1989023b0270ac2451c75383e15082c91c7609c44044e099e823e4a6f8cff51d7137b66f68eab023612dc421c04500e500b6016848d0256210c8394ded896e13146ebd0811d5d2b265648ddd037e010403780e1023604547558d6b0c2201d429aceab03c6367425b84d109ae3a8c7578df909ea1d4c3f68e630fe2265c29a85291d712b265648eab023601146d94ac99592374e7578d7f808a418a564c1e31b3a07f4262852b03c636745648e63132e3ae42948a989593011456484d10ea52b26129816d20be2b2474a48259e46398a24dcd7f1b8d078e01f810f1ba6043c01f8dd703c63a5403781c50386371c6ee8ded0fde3c644128d6b0936135c7574ded83c63a5401f810f00de07146e387e71bda3aba0f1c1e3021e37b4757827b1cc60c0c06d4ded89ae375e0878eea9bab12fc75784b91ba33cf475541e3821e00fc6e88eaf1baa3a8c087803f00e612dc0f14dd589ba01ca6e8c10f007e37446e9cea309a201ca6e8c4bf03c536d638a8eae83c7043c01f81e31af73abc26b807283c735ec335866f03c6398a6bdc49b1b6a35ec7554ac987aa2b22388c7111d7936867bd8e968937043c01f807309361344751449b893638ec01f810f00e612dc6d08db51d560e946d78e630cd6078a24dc03f021e01cc25b8da11b6a3aac04082c9016e0934316849b03c63a8c1d28e629b430204087803f1b4201bc71d82c9049202dc0598dcd82b611242fd8ec49b4300fc08782711b4136d6087803f1b6713540394daf805e192c346881b1e2a3d047cb824309da0a8480d4da19fc6398a6bfc715038a3a521d2c66f1af6042403790a91036206478a80dd0fce371c0e281bf1d2a0e946ee4d7b833a35aa3a9cea31aea36744d18e810ea62b7e38a8e94959700bc85582450ab6428a3a9cd9d1d561d4c0e1806d01e63e3c6ee49a38cde374a3a9cea31d5601f40378d6b0a3e03843088f0109ea37e44d18adf0fda18743b684810ea6085c5654d7584e209ec71d8e951adf122c6b6c70f1d79352e337827d04b5149601b827d213d147e28f85c30a4934fe016904493070374832825a84d30c5434082688d470c544c1419d9c5637e20bbc12b033a05da162c3fd0905096616286a304b130fe1ac839292271a1413246c185d61b02393c7270d71202e2ba84a48ff718d43584385870a11f4204477b8d4e0966041829e832700e448940cf819e010c79141298b66167c4ec40cf9c26033c6b881291ae612dc26b804509a235e46ba866f04ee42a440d88191e2a03743f38d6d096a1a0c33f8d7f1af640841738d6f04b206fc0c9418f8cea205a067c1291c2612dc00480f3031e378430884d7008a404c6f485370ff241f4819870b1b9a37c46f9803903fa1cc406782eb1bd9063e70984d7031d097e2f581a38de2171c2bc418f8076002409480f30ff6384c25b818f0346411c022877b04be18444058dfb1ec60b94067907d0ff214da405c2770e163c94701425fa08219bc385870f101638740fe8e088347063c020803b001204a407987fb1c2612dc268877b0346184461f8dfb05ca0644004839f078a38d4339825f1c4a1ea261fc2770e161c3c7018f571c01068e0b6880b1fd236ac0d889a4831f002409487fb13821dec81781a31eb6063c6e841a38e2a068c6eb47fb9c26135c61f8e1309a240cc6f281c30ff530fe70984d71a7e070c004812901e6384c03687fb208e38646fb8277187d34fe0948e1309ae34fa6a4c6551f4134fe4e0800901e601b40048c3f8ef62492489c1fd019d04a60948e1309ae01146bc870b1e4a35fa094ce1309ae04a23ffc12b02f11dee02287fe8253384c25b80091c3e123c02281290ffe1fec6a580091c26011403e8c3f0ffe12dc01d877b0012384c022807d187e1ffc25b870b1c4e3c946a447fb8012384c02287ff00da1fec7b089128fff14a471884b50e161a0c3ff47fb9c2601b425b80090ff63d8c489c0f312251fee00480f30e161c5401d80090c2214dc3fd87f91e2a41f43f38d3f038a37547ad8e150e62033c1788e0e9a7f00ec6d08db51b6607f439880cf05e236ba094ce131c3e123c02284b7001241a469f81291a9738b46f44d3f8a5238c425a8f690e161ffe33f8e3c825300ec119807d091e) (ReplayFast.packedGroup 6 0x41e402e425f80a23d7a118c67b193e06ae028880082f3003469382311d2a05e4731827d04ea06aa118c00d1a4e0a2c14881ab9d023abc0cec2c9007105e60068d27193e00b4740828f1d5e196c824402d805a0b2412682490c5a18bc1bc88010602003c131829f077610a2016c381074900ae01382ab048500a601e83a304b90096332824e801b327c0128e3b008a35fc757800d1cc615fc014868704ca252c01640299afe3abc0128e3b0052093a006c02b09aa13446bf8eaf001a01140bc875282df16fc2ca402b808a009471d802b0263093c31684b0805700ac74080451afe3abc03a800d15b60a3413b8e951cc60fec2bf400d808a12dc1338045004a38ec25b8075001a00ac25f84c51d463aac33384a3022e093c126815f088e384c16d854f084623b4038c181027900e632d824c805b0934014c6651ad90096006802b1d0208f40148025022204246b58149055600fc26887a31d563abc2628b04804b00a400680e100563a046ce802d1bba010401280391d56045c6b58027055601c475788090f361e7c06e87bd1c2e0cfc7318471026101c626d87a2807300ac740802d1bba00946ce80290c220104268803909a20104133800d01c200ac74084c50a6e1fe406e8e1700e104c684c8e94805b00a42688dd7005236740168eab09a207f42628045150e00e62948df0805b367411e800d01c200ac74081171ad6052415581a503fa00b46e3898b038a3a5413f8a40805b07f403d82ab004e00e4118812b03c202643b4876f0ee241f43a787990f42032431282290656090a014c231001a00ac7408ea302de3774014828304d609fc7578e631d2a010c33d81310222045c26f8d9d1ad6417c769803900f6371c75e836f005904c60b78ddd1d460694014802b1d0209ac731804305063abc33d9053073e0994170827f1d2a00bc329823d001a3aac25c81311b3a04246b581490a3e067415584f500da2c0a098c6110972069400680e103fa001c3c987e9045605ec855902b03be371c2ad8ebd038a15ca003c03920fa002c00380c880533a8c00681ab00ce375475181311b8e159400681ab00da00bc0158e8100520aac6b581171d56097c56c413183560714098425f9d46371c2b2825f15ad08b62e38616835705bc6ee81ab1d56069424d41ab82de377411e800d00563a0408b8d6b02920aac0d2899c826305bc6ee8ea3005e194c2468231001a03840158e81193a328474a81ab0f063aac08881171b3a35ac01c807b03fa0aac23882430f361e7c83e874f0eda1e5c06580c9026204bc04c809d045a138c17482e303d2079c30787d88f0705bc6ee8e950356003424d806d0d2e36d224dc16f1bba0034015819d021236740fe8988833b14ac751823d1d0235ac0a4851f055613d44d6416f9d460034070802b1d020104012819d1ad6042408b8d9d1d5612e430887831d2a11c40dd816f0f2a1f3c24d81df0eae371c0df87848eaf00bc329817b06d21fcc3ab82448f0b1bd47988365073e0fda0b7c02b1d02009401786531e2a3d040bd90ab048a371c2ad836502de3f923c1c1c31d463aac25c80410f064264731478380563a044d18eaf09ae01d224dc471037608ba0cec02b1d020094020802f0ca6003407082ab04861e7c3d0876d1e8637540bd90ab1f2e371c2ad84f5037e3e0475581df0222026403d8d9c82f71594855416f837e070c74a83691b8d0096141826b04fe3abc73184971d290036006804100563a040b78d9d004a01cc70f84d71d2a0a347574025808205ec7318025096e134426b84d51d463abc75586490cde1a340ce881b1ad63c540408daf0fce38ec6e382351d99099e3d18eae82f7010434384b121323a5426b8db482df003405e802509ae3abc0bd80719cc6426456f4025808201c40e18e951b6a01043d1400d808a35ec0068d6b004a05bc3378e630cda3ae41338d9d1bba00ac8588e8084cf01140158e81193e0a34141806f0afe3a5471d826707f60e96168824882df0114012816f0b0220942c0817b1c2505be0228ddd004a367401c802b1d0205bc73182e504ee096c3d387ab1e2a1e140bd80710332126c75183a5038a368224dc7e7093505ee02284b71c3905be0228ddd004a367401c8f35096e1344751848d0c9201bc2bf839f02f605bc6e343a58ffe371a012c03f00e600947318179896e00fc0158e8109a2135c26a8ea31d5e3aac13b83a4804b00fc0068d6b00de01cc040802b1d0208dc26884d50d0e15fc00d8ea31d560994234835f07a607146e3813d020e15942a98968801b00346ce80251dd500a632982431e1a42aa012c08f004a134426a8ea31d56147c27a8960804b00ac07e8e80801b210c6ee802900d605bc6e3812b004a00320b7c02b1d02327c0e28e95216209fc14682731c763abc3b98e62801b01ac0cc802b1d02039c03d8039011e05bc6e381fd03c2211c42588f1001a337c3e98785122e24542cb81788ee719ec32d8195a0a60994127894b049905be0cc803900563a040e28e9503fa42c4423884b051a09cc3a88eaf1cc61e0c33d906d20a500a6421802b1d02039c03d8ddd007200a204dc667049d00a604784d109ae13547518eaf1d56147c246802909ea37e442b891111d21fa40b7874e805700ac73180430136065408d85351d4612fc2b78eae832b3aac04d84b70056398c26284b91d5e)) (q (ReplayFast.packedGroup 6 0x3469380031d02040400041578ca63e5c12184ed05423f82000c19302f200346938c9f0096126c7558157000200d401b8ddd1cc6097c26380630ebe0cf478a8ea30622126c755800d1a4e131c11b804b0eda1b146b58dc701023b320abc1930096422475c817900063a040068d2702ae371c00f81b100b61d7406e82311cc61d7c78a81930096327c19e8ea306221b160068d27003e194c0bd433d80963d2a0abc19309363aac025800d1a4e0cf40ab80230c4f3d2c751433d801a131c693415780063a0475c819309363aac0258179001a349c02f875f0eba1d8478a80dd0f7a1fc41188e63046e0cf46b5808102ae006c28fc1331bb90cf664f87a3099e3a8c3b683118ee638ea0abc16d1d7205e40018e810462398c0c9804b0cf2055c13242318ce240c20abc0031d023ae40c98179193e0b8419d833d054211bc28f84711d2a055c188823082af07bc040804b1de2006c09a815102ae10a418583d90805147e040849b1d5602e427686110a71064e0018e811d7200346938d9d05d603b428f8e950d8a037483e86271cc6125c6ee81930a523aac0288f3c8d8b147c74a8783001a349c0018e8101da00cc0bc875d0ed2017c02d86c51ad601ec3c281b11b8d1e163628d6b096e003469387850f27130475147858f0619643b884a11c7613b4155809c8d8b12dc0068d270f0a3a8c26386590d891e1600684c11a4d1e0e0068d270042007c71d8dc70ee3196c361c387049d147e0068d2700063a0407681791d721dc46b5851f0042008c71d8ea30cb606f4361875d00c612dc26386c585be3aaa361c00d1a4e03743138e6300a23d2a313c671101d0d261b583488a3f05e40068d270066000c74080ed0ef21d7475c82eb0a3e208c36186270d89147e28f8eb88ee3003469380031d0203b475c82eb006605e400e807b0ef21d7483e80cd0a3f14a428f87708ef3003469381bd00b51dc60068d2700063a04076803302f23ae43a98ddd0f46069c028805b1cc61d7433880dd101d1d4e02787a2893719e424d456f8ce2007407187528693194412240038d2e15bc71d851f096e003469380031ad600741a4817901f6017c3af8f150eda133c751476d8ca63c1a2b7c6790779147e2698eaa877b196c34843a589b21a4a1c0c35907a50d260068d27006e00cc73183a91b3908c6731867104b5000e2b78002835700340dc8d2680073aac0bc8eb9001a349c0d58e950462398c33d83a91b3a00cc0778529077a06f4031875f0eba3c5483e80511ebe0b8406680031eb23af481582cda0aa3a8a118c1791d72003469380370ce208c46ce80ef0a520bc412d87a90ef2033400184c70ed908c675c867102f2042c74a800d1a4e040c0db83bd0102003469380371d2a20a40318ddd0eba011c4c141ab9c323aac83d8c9f04620b341a48e630cf606aa1a4c00d1a4e3aac83d8231059238ec01082a102f23ae401b86710ee20034693803700421d7c3ae8f4101ba090412e83650a3d08c61c083a50eea08c41a48e628eeb00346938021049a38ea1a4ceb90ce20034693803702f21db46ce810b06920b8412d87ad07ae1dc6081805e874b41ec1c081791d7200346938c9f0c5a196c71d80210356398c3b68d9d02160d4a1c0c1791d72003469383811c7600843b88e630752125c0288d9d1bba3d7c1d2803301de14a417080610eea064a3b8c1791d72003469380370ce21db46ce810b101a0d246e382e10362403c12d476d8ce200dc077875385e2183e02f85379f7a096a28fc39f0801126e269839c874b0034693849b04bf00346938497037a3a520bcceb9001a349c64f81791ad6097c28f8e3b20f63abc13e8291051e398c74a83a51d01147e0068d27096e0a241378eaf1cc601443d143bd801a349c82b856f1d4612f47554267a0063a8a12fc00d1a4e097c1338eaf077a38ec13782851cc63a5424b849b834237721dec00d1a4e327c32d824f049a111c24d8ddd0a3e398c13c82751d2a3a0415f83bc8a3f01343b943bd893637740cc8c9f06f210a423a83bd080d126e0068d27034e066c74a83871b8d099e0068d27193e126a12fc00d1a4e007464f825f1b3a00cc071805d0ebe1d743b5907d04ce3abc24dc27d05220a3c1448e631d2a3a0471d83a580a21a1c4008381858e0e041244267801a349c071807b0066099c71d826f1cc601447af82e1019a14a46e842678cf20034693801d0cb60934150809d09da099c75184f51d560cfe269869284cf133c250425f801a349c00e833f1d5e097c1338e811d560ea407d8e6304de00dc13c8e3b00ba3a5432d875f049e3c541c48ebd20ae40ac751433f80960034693827d051e398c7408303060f1a1c13242e9849e09341c082e3857e10a2133c00d1a4e327c12f8e8102260ea4731826f04f238ec74a865b049e093416382bf06f210a4183847506a1097e0068d27193e09d41408e631c7601243b94179801a349c64f81791c760a241378281050a3abc7318e811d2a19ec12f82cd0355097e0068d2702f238ec1378e6305023a041448eaf0752367401982851d2a125c6ee80211d72099c32c8ea301d606840fe825f05c20b8c08c8eab0a5212f40c9877500b90b8e0068d27050a3a541408e8111be241411f890907fe0d4a133c00d1a4e0ea46ce8033092e377433d80eb034207f412f82e100a2414c1cf80070eba) (ReplayFast.packedGroup 6 0x1e0c24b905b1bba3af41a48dc703360c34140865106de016c3ce82448693001c75783131d2a00b4740800d1a4e1dc471d8281000e3abc1898e95092e37740068d270342145c4d443138a2e001c757800d1a4e36740168e8101da0004340803305161e1471d80210ef21d7c3b08f150f2e0d246ee81a70eea0c4c751836506d2194c6e383f708e205aa1a4c00d1a4e06f402680071d5e0034693802d1d020a2c3c28e3b0042367401980ed0ef21d7c7a083491d7a195c78a851700021a0411b831306ca0da46e381330d1e12dc1e38d6b029200ac15588e30ca6048426c8ea2878f0f1c751865315951e160038eaf0f030b440004517800e3abc28b87271d451dd632c831306d20dac6e38ebd0aea133c25147278cb2147a28bc199000e3abc0068d271b3a00b474080ed0066000401185171d7a0b4471d828100b61d7c78a84c12055145e00385171d5d11c60ef81fd08e208a228bd05b00010fde0068d270046156c26090aa878f15d400d84a5015205a2189c00d1a4e0a2c01080ed0066016c3af8f4106923af432b82450ca63a8c267868e861b38ec168c65b1f410b1e00086e3032b3e8432b8ebc800f00346938d9d005a3a0407680010d02327c14782c705a20664031875f0eba1d8c78a87d100a2099482982e106260c341cf85170eea065475186492156156c0038ddd0f020f1c74a842908e20fdc1b286e31d821c9c75e400783fa001a0cac0010d020b1c0068d27051e03b40cc80630ebe3d0464f81951c761dcc6b586c50cc635b23bacd9d005a00346938e81051e03b4092892a832b199c0ca451780021a040068d27193e00840118e3b1d46199c3ba824f04ca252c82942d1801a349c0168e81051e00043408c9f0f0a371c3ca8e3b0a2e01343c0826520a63a54189830d078e06cc214800d1a4e367474080ed11c2047423882d1134210fc1244795858e00346938d9d006600b4740828f01da1e146e3801f00be1d7c7a080010d021e9474a87811bba066c4d44785858e0034693802d1d020a3c6ce80ed00021a040198c9f0a2e0134099826520a60c4c18683c1078e10a474a87851c760084325805f0ebe3c547a08acb069209147518ebd06ca3d423c2c38d0492113437a4517801a349c0168e811bba0a3c0d089a8858f000434082c68a17198c7dc8575094a142c28b87370da51dce325802a8c4702147b742e9853e10a2016c2e900590ede353829e85d300041828681203a0004182868104c600346938c9f0a3e3abc14882891d2a38ec1dd83b705d1147e7d08000805b00041828681005a3abc7d08179a03a0002016c0010d0236740bc802d058f12dc711402d801a349c01986471ad600b471d80210a3d00b600083050d0200346938c9f05920994126802d009a199c74a8ddd1d46069c128c02300c105e600083050d02327c0bc8e3b04c61b2c235862f0d4e093412782c71f8d05e60bc8ade835718ec31786f282f31d7c7a0800d1a4e008440482a100020c143408c9f04c60eec1db86cb06961a9c23d842880033ae40bc80011d5e09443118e3b0356192c84841ab84a206ac6b58179001a349c40f83d70d351da6325866d1c1200aa323c01d0066429a311c76907ae207c1288eb900023abc33681790d1a190c32387150c451da612881ab1ad605e40068d270d3703dc34d46c187220092311ce951d7a0cf61c4824e8623007433680fb207a017a185c00d0996349a128c00d1a4e00042658eae83570004757800d1a4e132c0068d27062200d401b8ddd1cc642640068d27062200dc73186870066367401a8ddd006206ac0008eaf04a238ec325833d1d7219b40bc8c9f1d2a15fc132868d08d20f1c185881b103e10a47a083d710121e9403182a11b8e03847fc43118356000475782511c76192c19e8eb90cda05e4006903f1a4d097e2768f9684a305e40068d2704a2371c1888d9d0066427c1888d9d1d720004757866d02f21d741eb825f1046207c74090a90d1a3a8c31186430d821b142948eaa8623012c73c82350096020400d8251001a349c070810d02163aac7408311006a00dc6ee8e630d0e1da425a431182f23ae40068d271b8e06b4031875d01ba08c47318687096a0c443b4c1890afd0c466e3800d1a4e06b425a855703921654308860713b5094611a833d1d720004757866d02f2003469382511b3a0204025801b0266377401a876900be0f5c40f877321521a34751864706223af23b9c2511b3a012c73c47698096038473c4251867a09443b48e8084a3003469380331d720004757866d02f20bac076805f0ec20f5c3de881f067642a434682a11d46191c12883911d791da60068d2700660cf40bc825f0a3f03ac02f425f801a349c01980011d5e3ae43ae80dd04be398c1788d4a867b00346938021004638ec75186670d8a3aac19e851f12c61c4600681031a4d147e0068d2700463a8c0108e3b0cce1b147558eb90a5236740258e79067b3ae40008eaf001a349c0118ea3004238ec33386c51d56007c6e3866d02f203841888ebd0c8e0cf43468529103e36741eb80810096018c7a781a10a3d1b1626682de867b0004757800d1a4e008471d80231d46007c6e383111d7a191c0708eb90cda05e4346904f10390c46333857507221294057824a84bf00047578c9f0592093401686650e223a520c9c6670949000e0dc80608003)))) (q (q (q (ReplayFast.packedGroup 6 0x3abc027835104ce3cf408f4267892a05a47788d76848300340e78e95000e398c6ee83a3001a349c0d3898f1b3906de00581df02d106ce00087391d8105de23381768337002c099804f031906560f58141001a349c6ce803300523a8c011834900be1d7c7a0819b001505de0068d271d2a06dc23781411b3a00cc0148ea300460d2402f87610f2e1d7c7a08f15001606cc0bb81950266183411781df0481066e1b2819a83673a540d980071cc636741338ddd07aa0e8c0fe8a4684cf05040068d271b3a00cc0148ea300460d2402f875f1e823c540058133048340ac75e81eb0d820fdc71d824504530d940b441b3801a349c74a81b708de05046ce803300523a8c011834900be1d843cb875f1e2a002c0ef8443045208bc2418345036605740ad902b0c223af475581191e061ae20d9cd9d133e031c4d24195801a349c74a81b7069223841a48177001a349c74a81411b3a00cc0148ea30046017c3af8f1520563af40f590ab036606520f5c0291d46002c32986c11c7506ce0068d2700523a8c01181411b3a00cc1a4805f0ebe3c548158ebd1e82002c2d483e3128e066e12283911c7506562d48599129a061c4b641779d2a001c7318d9d1bba0f541d181fd121505060068d2700521e4a065c64b004219bc019875f0eba3d0406e8809048a20446a5825d06ae10cc17682ef018b41443d882b8813b002c0038e63001a349c137827904fa38ec74a87711d5d00a63938eaf005235ac0058001193e1c543878e951d7a142c7604029801600a4757809d1ef635b204ec0071cc6003469380291d5e19bc6ce827d096e191c3ae80dd0066096c170800b00021c5474a870f1d7a3ee4016c63720d500a632c800b000219d426784a30ada00a42e487a3095a013c2ca40298016196426784a3000219d464f85710c1612b2005c0071cc600346938d9d0066371c00f830d1d2a09e40d9802901c2016c3af800b1e2a377401686210cde3abc02786270133007c260817a805b36740068d270066001c7318dc7003e0c3474a8279036600a4070805b0eba03743af8f471e2a404412d825d1d020bb417783a1078e3abc0168ea3091a027475584bd0eae05ec71d86430132093204ec001001a349c0d9801f023235ac0f081950ace0db40a7402d878e1c9c75740299b8e0034693830d1d2a06cc0038e6304f2007c6ce8033013a032c75580ef00b61d7406e80292022096c3678e80805336740068d270066001c7318dc7003e0c3474a82790366032c75580ef00b61d7c78a8621098e0504016400b8eba002c06e875f046600a41d1812b0c52095c062817682830f1c757800d1a4e371c1868e951b3a06cc0658eab01de133c0e888e6819700346938d9d01d6371c04e800d1a4e0c3474a81b3000e398c13c801f1b3a00cc02d875f1e2a032c71d84b31d4600043f3812d85a23aba065c75f1e820034693801f00020da43d282451d5e194c33a8266813b02746e3800d1a4e0c3474a81b3000e398c13c801f1b3a00cc1508441025a3aac1898e810336016c3af8f410482032c71d412d854202742378dc7001a349c1868e950366001c7318279003e367401980ef00b61d843de812d1d020b9419c412d9b8e0034693801f061a3a540038e6304f20a846ce8033036603bc02d875f1e82090471d809d0882032e1648d6e813b371c0068d27061a3a540d980071cc609e400f8d9d00660b34310862506163aac077805b0ebe1d747a080dd2022096c12e8e8105c20bb417783a1069e0a8404c82411c7502660068d271b8e007c0038e63061a3a5413c8d9d006606cc077805b0ec620143ae907d0ebe1dac1198c9d19420a841648d6b00f6027404c875109da13d427784f703d604b40a08ea30fb63d142de84b70a4e032c30186010b6d0c2e16686211b8e0034693830d1d2a06cc0038e63003e0c4c740830b06de20b2120c36904810c2e1668643000212dc1858f8b1d5d0b361668eaf078f0c3456f42cd859a3aac1898e811b8e0034693830d1d2a001c7318279003e3674238875d01ba0d4417083c688e30034693803301d61de21e3c0071cc6003469382791b3a00cc1e343139b8e0034693830d1d2a06cc0038e6304f2007c6ce803301da0b94189805b1d5e1d7406e83c784ae0e8c6ee84d30ea50b360068d27098e0c3474a80071cc6003469382791b8e007c6ce8033036603bc02d875f078e3abc00086751e2a05ec16643c7801a349c6e3801f000e398c1868e9504f2367401981b301de016c3ae80dd0626352c740836f85c20d42186c00d1a4e371c0038e631b3a00cc1868eaf06263a0426585250eba03746a582e11d8212041a88dc7061a3abc1898e811d8212041b780071cc600346938d9d0066371c1868eaf099614943ae80dd1a960b843af8f4106263a0400f811f1c1e0d2a1b7c00d1a4e371c00f830d1d5e0c4c74080071cc6132c292875f1b3a00cc3ae80dd1a960b841a4876b06de0d4408c8d6b00f6078404c82a106950dbe1868eaf06263864740434983363672189c0071cc60034693827d003e367401980ed1c2e1eb41eb81b500b50c360068d27036a001c731800d1a4e1e0471d826f003e3674019830d20f60182186d07b0ebe3c540068d27003e147c32186590059066e00680eb1a4d00b60bd8ea2800f00346938d9d006600040168e8101da001c75783131d2a) (ReplayFast.packedGroup 6 0x1d5c4dd8a79041225423abc757041e082c473475793260884487475388821134393c9e70e4e085c10289928e4f26ec1008a788e233ffc15a46cf888a15b2360c6830959016602c86bf88821a8e1a3830c8117022c35484ea8cd70e6c328c42305ad189e2a785768c4b107c16b430d88ce1d2424340598e920162185c5e10dbe1c7202cc30d087e01642b6830b0a0a17ac20184670c121cfc300d0350cfa41aa0b0c1611d890c2e185830c8bcf1ab451f430b887e15042de83ff061516f62338484861b14fc18685ef0e961114395872d0cba1ad431e87fc8adb0d142b3c465090d147e232831c8a2f17c47e044038c0e1862186c51f0a7e150429586090e92159c2018b8d172a28d41868b4117521ab428b85251745145e24885270a2e13fa293c4330bbe025c27bc14703d9100e2b387490c12147c02c853f08062d5c5188b3f17420d5c0ea84390bd20f8c38b86e109ee1f143e1875910761c8429381ed0552104c22f8a928a4f051c2928b9889ef10e41b9823f15c1100e2b3851f00b214ac27184030866149c5b08a1b0bca1ab437080970a0213dc390440389c6285c5a685e70805149e27185670a3e15042958527147e025c2a08b9308ce18243a4873f0a3e1a5c578823f0d1615b41248d428adb2bc408b810d023209246708d791bf609d45568de90d7e3d8a2b3c74908ce17c422181f90232121a293c6ad0bca10cc1ab86090e920f8c3708721107620f43e187f506ea140427e813f011e025c66f8a2b092228dc292c5eb0c31147e2a08749160a182430c85eb0b5a2c3a28bc7f50f11126e527868b1515016602c85410e92126a285c68320fd13de3ee883e89df1994125449b89120ff430486190bd60c2a238c4eb0ba5100e3568807012e0fde41e87f50a010f1e05581f8876f0b541d0c29b0d610dbe6f3857686170c2c4e485ad13a90c2e2da8ee485f31974377863b0d610b4623183f91d910b1e52d809713e1016629f854102360d1c08c82c71516293c34b8a5b062627c4549809705a21a2c5498a5b197a01644cc81f1088a1adc17c8aac85a32a4c52d874b0d6e2ab434582f8858f1d2408c8345068e046c089853f0a820d24189836f05a20b1c185436f9b32334469c836f14561a2c502436f84020e8404b8ab706de26c21d0cae1139a0dbe14883fd1b210d262a086968673196c12543138be23c3a186cb0d172a025c51a430b861607c4117830d018e28d410089ce861b283c10089b28617110c22286b7061a031c5908af7141e0c2c597430d8d6e2c345ca8a3517520c2e04b82f98d5a358a168cae3059b031c56142c7858e031c3458b8c858f1a2c58f4241840228aa117c5f103f108ae02784ae83e3118c1fe84848057194c01541eb89ae20ca0dec6570cb23a820dbc16903b207c42e941b3808e3b320cdc02b01f23eea0cac13506c503661db84288017192c010875f0eba3d0406e8809048a352c21982950015027601080f91f761dca014c31501bd003607b8062801719bc01b8d4b04ba0d5c22e800785f21eec3aa4001832a00346938001000e00a473180370016027471d802101b2017c1eb881f0ebe3d0478a812d02ae3abc2678ea30ca642ac163824482af19bc325868c81b30004003812d032a0034693809d1c7600840148e63006e002c07087111d56126c2668eaf1d46036417083091a963a043d380f91e2a3d040ab8d6a81b3001c070804b001a349c06c808101ee35aa0cac007000205e625b812d80963fd204ec001013a04b40bbc4b71fe904b60968dc70d823af40068d270002001c0148e63006e02747fa81770e1e3aba0bbc00b001a349c26787711d463a5401181bd211640aa096c0010cfe04b47518177077a3aba0bbc00d1a4e000400380291cc600dc0058141803e427c2b09022825b02740008ff50cce133c1278eaf0e1e3af41c48ade813b012c003400b800e00040068d270052398c137800b1c7500a602486a2801700040068d2704fa04b2003c09d001a349c0148ea30046002c0038e631b3a00cc0008c9d194205041a4805f0ebe3c547a0817702f206640e08ddd205607f475e81eb21563e5c3608e3b0486065482d8eae832b1d843cb80cb0b52025c115417982ee05040068d271b3a00cc0148ea300460d2402f875d01ba001c731817920220974740839f032a3abc324819b1c32100a0cdc177028200346938d9d006600a475180230692017c3af8f4100160d941c38e14832b001c731800d1a4e3674019814100523a8c011834900be1d7406e817904ba0e7c0bb875f1e82002c3b88e3b080a194c1b2824482f305dc0a0800d1a4e367401980291d46008c1a4805f0ebe3d0400580071cc618843378eaf0ee238ec1228365080a003469380291d46008c0a08d9d00660d2402f80071cc619bc757866b0eba03741cf825705c205e43484177828200346938d9d006600a475180230692017c3ae80dd0ebe3c5400580071cc606cc0ca839f07aa0f441af825d02ee0d6431090ab0ab6059a0cac2410336090474a819902ee0d240a0800d1a4e367401980291d46008c02f87610f2e1d7c78a902b1d7a07ac855800b02660fdc0ca81b70b520f941174177801605040068d271b3a00cc0148ea300460d2402f875f1e2a40ac75e81eb07ee06540cc8133036605dc74a875d01ba001c7318c9f04ae20bc38a82e11d02)) (q (ReplayFast.packedGroup 6 0x3c8a073c2eb01ce0cea6cec05f1d1642a26ccc237003522c64588d9917e122c615582af1885148e29182eb05ca3162291c5d10b9617142e78bfd05ce302a27cc1dd01bd0e9620d842705b617440ed85c503ba36746348be71b7230d415884f90a42148c00d8237189a18e4319889704e20e9463344f9986a0ac40ed81dd116213e427d8c6518c6006c11b8633189a128426d8bc904de225a6dcc1db03ba3d3a6cecd9d03b607746dc82ad055e3d3c5f1460f83ba037c78282e101c2183a6e3cfbd00bd36e620d842705b6076c0ee88b7003522c60ed81dd1162006a6dac1db03ba225c00d4db39b5213746d7cdaf04d60a045e34daf986209d45e24da99b520a0c13b8c309b5331041358c549b4304447824d9d83b607745f8801b046a310c155841b084e0b6c45b4d99855a2f8a6c8c0e11e0935ee2fa844b1f05238e11388e28fc716a44b447cb8f961f8a6bcc239046e0c5a6b7c54f0af10e461c884ee90670a7418e46e98bb220ca373c6e70dd219026b6c6370c5a1bca205c4e10cf212d215ec5cd0b92165215bc2bd08160ada50ec8e311f323e4103890c91c7087410889e490c7218c109886e8f4f3b7c155837687ef114439542c18bca0fdc4714241848228741208a8b05821e9a470c5fd11c12e3e2fe8b8e8f4f1e9c5b34c9d82b60e625d1cce31c5e09f46f54b3d9dfe0dda583c5fd17450c7e305873e86370c7c20f831a95b705743e949ad889226b2160c24115163274160455f83ae181427187d70abe140a160c24116ce28ac6b58745167a0b045838ba915b52cf65d48b3c95971c0c5654d6b8c12349e2f88618967b0fb459e47e58fca1862668c15d0af115762ae87d6994306140e74c9f88da1d0264ec20516cd2ea62f88eda9747056c5c74b93815a3c0a5c7c4511d892c162288f030a263dca56dcb9305822c14545845b171e11cc1988ada971f2cf43f08837061617c437088e31db22e3c5c5815d03eb02b40fa496d8dc21ab44718edf106a20ec82887c305451ed6233874915ad09061608a8b04821ed44b64b2f86ae0ec23dac7b5163f1d243c0496d92da2a2c5978a2a935317bc4d4496d85822a2c1208adf0f69257e3dc82f28f6b2c144b68ba31722084422181f706462b6c4af8b8f11d20d145c58b1f052a2ea45c985fd1e063b14047813f02b62cf4219823f0dc6271c3da82b2975307dc5c7843b0d5a0c2c41e87b7056a0ae411f808f135a2cf24b6c96d08862e8e5c88207145525b65ca896d1609098e34282629743176c3fb496d858a119c2418ef717222b6c5aa8b9307b62cf421d85db12d92e5622284670e8e121a5c6c2950652204a597c20312bd2c363728374960711143964adf8be22b663a48ac895af10fc1ff84849597061c1e94ac98c121862543cd5303c236e253cc7c306e5291e23389fb8e8e12124f3c7470e5527263058f78938f10cc11f83f106ed26ee2328345090526b60ad81f291cf1984126478d88ca239a293c4390a4e1b943c6884111c526a63a5872c934b0e2c37740c5852a03124d0c26108091b5636a8558933f3ffc38f43c187820134798498f8dae0652120ca8b131e09044e4498f93922a2c4c7820912be26762f8805913271d2483b498f972208344e44983811e0aea3ddc04d1e411e6e330824a8eab117c0eb84130eaa1f2c3dd879a92fb0d9c0f6496d86ae08fc37087f712c73bfc1b949518bd6100a4a6c4431fa5252e2088372921f0d5c1f18372920b1d640f648fb8cca198439748e9815a3c42473c3451ded238e35685e50e412386228872c900f1794403485788a207da3dac7c30f690a8e20882a306e5212e239840d06e9211e3fa883389c61402416c6070c3520a632e86f30c761ad2412c2611fd50b1623182c490471b843cc42c185822a2a40ec35707c61e42406c4670905200622680ab03e605441e385c300ce006c4768797021e02323ffc53f0bda185a3fcc0a300351fa632f84a28fbb3b9c38e47db86ae1f6637287908fa311cc76e871e8f9f17bc3e747c58be21f123e7c6090e8a18623e6c16d03911f163b28ec5014e054400d479986ae1e4621b87988763117c30181750df207fc1d887cb0f211ec633184a08f571a0413142c185822d9c76c82c116ce08143d38a2b06f711341bd47a784262e423d2c7450c39154e2a9813c8f4709bc723479d84c2034c18b437b8be20f1a160c44105820dec1a38467061a120c2438ef707fa1d1c5aa8b91040e1e74515879781561e5a3cec293167a117c1ab8b9303ae1c5c2ed843720a220d43fb479b875a07f4179479785b61e0e16a8661049d0dee3cb8441061a0dec51582030f050dee220837b06191e661ba87c310761c723cbcb910422257a3cac46708821d1c2438f030bfa0b3c396456788820d042b3479381563c0a3c2c255075d1e0e1a3895e8f03016430e47799efe14823bac04900351dae2a2861c86f7076418985f11d8a110423386090e9240ec39f84850dae04d41bd83bf06c50b0616089c88ea7110418646a3807e037a1dcc7bb0f990b060cc820b041a1d4c16086a307711d5e2f087f68e4f0e2c35c46a38d462e421dcc7270eae17c45b242c183321d4c10682010416082447d895d12a207642f887650c123b143b582c108ce1d2439f8429090a0ee41bd84048ed70824106895d03321d4c105830d12a11d5e3a98727078e) (ReplayFast.packedGroup 6 0x87c10289169247248c626828f18a9248e13a827d18cd2476481842708420c74492891f018e2ffc0288522913f003444f804b1781227e006804f17862f240288bc705ca108405e8427062e227a45dc67f102d227e05e8899023a07f44834899801a22645f380f701ca2f2401f8bfe9133040407e80f1177e00fc5ee479f943a255a26dc6330035039e32f84db1bf100366f680e7001a308c213841b0ed208d411b82d51b52225c3cf82ab1b4208dc5f284211af22f7417288988f3f076443b8639046a2f8c04b8091113e213429e84b08efb137c34b40e78ee6039a34fcbef055631020bcc77d1c1d03e607c8bea82ef01b434a40e781ce05dc0738f0501ce308c0068db902f236a40ed81dd025a19d633a801a8c9f0764327417982f2039e20d84271b720b5461183a508420c5c34f879f0a46063c6d480e7103730c41728bfa8f3f1a7c2108427062e106c6dc82d5001a07643b48639115621ec04b88bb00fe3e523b4c1db03ba006a34fc421084e0c5c6dc8c2317ca2f745f1826b05ca076c0ee889900351a6e4798923012e247233ac1d900da193e43282e790ee066e100888a82f30e9420d84271b720b5400686550cea41bc4b58f9482ef109c210869a81f30aac61c40e7855636d2006c1db03ba3664006402b897a066c0bb40299df61652006c00d2112076c0ee8f4f074a0034014869f01ce19542e884270836171416a90571bcd00a60148bc701ce2efc0068c23084e076c20d842103ba0c645ea82e700563d3c26782d5178a0aac57a402b979e2efc2e885c50a3a2f3427a8b208053308c0ed81dd00523d3c6d740299846039c014800d074a00ac5f2803702f203e4327805f0eba03741188d4917e505e601580e717da12f407c8bea805700348448c2301ce00a400683a501f235240ed81dd1e9e00740bc8c5318a230c4015819b9e1a1db20bcc01d006e017c3af875d1e8203741188c450056321207ccf4b001b039c0068c23084e076c20d81dd17de2f4462a801d01f209d401b8769192a3d3c16a8c41055624740908179033618843074769806e09d407c81db03ba0b9c11887a90f7a0cec1558f4f1881039e0068c2301ce37b45f78c9517a2007407c877318aa09d401b82310f5a0f5c02f84b704d2301c6eb87688ee7076c0ee8d988ed3421c32346fb823a247a34dc31909f1193e00e802317d515ce193893487233b3c12d40e7874a3524073418d804200745f14177850200aa073c3a50ae606340068c2317de2f44640801d01f21a6c0738c410056194c3d083d702ee066c3238037180e374c62a40e797a205dc33f869f0cc23f7407383910066374c60343918cc23f74276869b031a320402f875f1e2a3e5c3278c97072234fc60e40e781ce090234dc2811b7231022b9c427083636e416a44bb8df61902073c4270842077429e86cb01ae0c5a006c00d02ee039a1e0c3c10986132463f43c1979e12ec5e640e7801a132c6dc800d096e308c5df8bd5178a0aac14187730f3e1ef40738bc104d3109c21081dd01be3cdc1ce418d8cbe0632014c10501f22fb2006cc23074a109c0ed841b03ba00340148bbf179a197c7a782d5178a0a0c3b48bd50d3e1c3c5eb8bdb0e461aca0c6c50f1fb900a6611828f074a109c0ed841b03ba1c54387870b00523d3c16a83c1031a2fd463d8c47013a1da401b8033194a316c60683c304d10f061478bf7189202743b480370066329c62e8dd3182106360ee81db1e9e0a3c0c690a517f2312c04e8769006e317a0c6c1dd03b63d3c1478575078231f45fc8c4b031a37543b943c18e460f020c6c1db033206a40da8c15078a06321e0c65f03b60774359816b8c7a006a014c5c50b9e31c46438c8b00523222006cc23074a123c38a870f0e1605ac147800c82d717142e78bcb17ae2f6c5ec80298cba42943688723134a15e2006c3a518461c540b5800d1e2a206c8548c23074a1c540b5800d1e2a206c849870b0cde00a20b5c70b0e1e1d7c1eb8f15103e424c0b5866f0c9232aa0b5c3d7103e424c01186490ebe3c54855855b02d6329c65490a5194905ae1eb881f21261d7406e875f1e2a19246558811006e096c17084f918261cc4608402983ba05ac62e8ca717ee00a43238c1082d73da40b5873117e63854615416b985e38545fc400d851e008c32487e7215640ac2ad800d0d362fa2006c16b01f2003402f8199078200dc0ec8c5b0ae630621e0c3c102d707645ef8bf5071605ac0cc81c100c200d45f043c183b200340cc81a9195a0f040b5838b185932b684c8c149957008c0be8f97215613b42ad8caf194a32ac3988cac995f197462f8ca7211a32ba62fc65d0da242946548c5f18c31a7c7e14c239bda319c611871518c131be1388c34984737b463383a51c3a387c6378e231846076c0ee801b046e313401e82350836109c16a863d0c660e941208e2509a213546f84e259bda319c11b8c4d0cde08d461a827117ce009c5e480f70c1e04744264e2383b60f142c981969c3f1c2c6334e1d896e12fc2628c6318ca386632f8df89c2b06a40064e0f8b2a12d2704c6350d6937e628784a09be317442e28de68a73081c29c4ded9bae40b41d24de78a3a1ad26eec893040a232a6ebc1db03ba419a33ac4270842077433a867b0632037a27dc4fb09863e5a6eac7a107ae00326e9c1dd0051374684c877d0b2a))) (q (q (ReplayFast.packedGroup 6 0x320c02d8c43005e009c25b800b191e134c6498289019a000c03d8c1f00b6310c0058c8f004e134c64982890192320c329802f096e076c0ec875f1e2a3d0485582450ab608a2097c1131e09033601b830518ad01ee02d8c430016323c01384d319260a240648c830ca600bc25b81b502f605043f9803100661d9c6048d9100c5016e0058c8f004e016c2698c9280b701ec245805a8193009c00584cd191d01ee3878c9a80b71c5463b4027819a009c0258c08804f0334013804f1851009e1648c830016323c02d802717a6008400e8c4317e2199c16f402780b60b24641800b191e109c20d807b022e046c5f882db004e25aa03dc07b0191016e05e833d18ae0b24641800b191e109c20d842100b62f4c03d80c9022e046c634831705b60b9425981fd1162294a064c16d067a315c1648c830016323c0ec8421084a05e403b8bf103fa23c40f08c1f038a31dc1e783a3121501ee1648c830016323c070817901ca2fc202dc2c91906002c647805b01c2038c0bc8bf080b70cf41648c8300b6415c4d2405b9f1e0e9419e8c5704660b2464180cd0062002c6478bbd03a6106c0ec85c502322fc40d081fd00f6016c44689df0ebe1d740f381e103d21d440648c1f025e0bbc1768f7b20a21cbc41a871f14a10e9605e833d18ae109c2108c69062e09d4172839183fa290a19ec05101990b2612082c909822f4a188c67310610b2602280cc825712fc12040cd819a04ac5f8842703b6106c0ee8f4f05ba006c1648ff5181208dc62b842703b2108464c832105e2214443d809111550b260668f0484af24bc04b8942819b04ac1d280cd1926002c647811b17a606a6265824082570334649800b191e109c0ed841b03b20774095811702322f4c12084c319063d3c28882c882570334649800b191e3fd464c866d02f2320c32481db03b207746eb80b3060a006c1ce82a118ae08d46048c4300760bc40178271025505e62888fcc819b002c79e8c8e8057045c039400b8352002c26880451439002e00581a9019a30240158c43177a074c5e9802101de00cc0bc830518ae095c02f80cb20ae324a182c1db03ba08dc028801a835300ac6218c830a5617142e8851b019a30240058bf103b207740d480e1060a2f4c25e803302f203a415080b8860b109c20d81d903ba0454164c2d7017105e60158179188506a629585c50ba2146c0058fcd17e105e61378289050a315c649817918ed03a6329802f1f76090a066c00b17e214ac2e885c5019a31a408580e90a363f32095c391048503ee18480da81d3002c5f880cd18d2042c0158c4303b6077402580d50036375c1818c5720aa324c13888a6819b00ac0058bf10a56174421381db083607642e281dd06460b5c066810917a6012c05c801b0a3608dc62b84c7006e00ac62182810042002c5f8842708360c8c16b80cd01c2090402f84cf07ae324c40f8156819b07640ee80b28057076c0ee82350036013c614804b181201145e98031019a0c1462b800b17e214ac213842100560b24634831705ca09d45218abb09522afc0d48175105d033612b80451b7100ae2e881d90b8a077405c84b30a35002e0058235019a30240ed81dd0096006a005c0e917a6007407d80cd177a074c621802b19261324144864b0256315c01b831100be0274005412b819a30240478049074a0c0c47f402b988600ac641812b01d2095e2638bd28257133c120402b81d22f4c00e80fb019a302425e802b0eda31a43f983a90ece315c01b826f00bd03a60668c09011e077401f8f130749033629585d10b8a023c29081db03ba03a40668bd30256315c12b8529193219fc022833d0962320c26b84f51926006c11a885918862bd4138864e867b01143b484d10c66128212bc0cd17a6011429585d10b8a023c290808f084e076c20d81d903ba1da47a78881119e0b7404b88b2825703345e981db03ba08dc021801a819b023c066812b03c70144006412b819a14ac2e885c5011e14840f18c77025632642948257060b076c0ee80511e9d095e04784270836076416e8c43050a2b744ff8097156904ae09580cc82f3125c33d85cb0b9e01440bc41e3819a05ce2e585cf124904ae1828306819b007401980e900f614ac2e885c5011e148462b823303c630a412b8279134a09bc63b8c430ee2196c60f817302560cf43a887771f4203342948c98867b123419e8c8284af131c3238fbd00f603a40198c570c5232640f18c29003a191c3af8f150756405c12b8c9287570eac000873119450cf62e285cf0cce064c19e824f070e15ea12bc67f20aa1a4464186431e0d078e62b8257098e191c3b087f103c614dc0748053017a023c29585cb0b8a031c08f86170c22245a29bc07b01d200cc3148c99009e3da433f84b1000212dc33985370c8d18a617886710a5230ea12bcc5700a603a405e808f0a56109c21089a504de310c32d825702e63e84190811f127105ce178817284af14a40b9cfa119310326119907d01ba096c12b80c90c5205cc3a74af580da28766eb84b0934b315c13e8c9289f3012c27c496b8966310a47fc1dd0092037a1e0c3c11b3a31fa3cfc1d911fe07643cf49578bd210f438f486383b60774120806d003621860ec886310fe2184112888490c7218c435c86b04022242431c21710c50c1e0288306924b01446e848ff924a23c410988fe924b) (ReplayFast.packedGroup 6 0x206c0bd418f98ca063c6294033860a01ec01380030066039e04e8c53006e039a04ec427084222ec04e831681cf19bc073418f980a03b46e3881081cf002c0018427084222ec307831680670c14324848f00f6009c0058033189a319401b80030a26002c0ed81d903ba00a400d80b901c208d415080e9186900ce0ab852301ce00cc0bd80ed00bd05ee3ae83d701ba207c6a5817a81cf2ff4073818d806e209a0abc053017a3c1407380e1021a19b462980370781039e2e885cb0b8a173c605809d192101ee07380270016000c0ed81dd060a07a42768519031a055c0f5805f0ebe1d7478a80dd031e3e2461c8c51046a204400d804b00f507ae0ed81dd006200dc00d82351861055e01380e703d20634001851909da0c14005815703d5063600181d903ba038408280b3031a3c340c741eb83d6017a0abc0030a3213b4005875f07ae3c5440f8f8902ae31420f5c1db03b2077401880370036314443b888b1f121fb43f8853883d3039c013800b03b607640ee80b91f9a0a8407081e910121e841eb805f00c600c40cc864f003507a67e680e1000607740ec80b905a60c140058c35186200dc337805f0eba0f5c06e881f1022352c85481e881cf009c00181d903ba008c010801f03c6197c28c84a501720b4c0738c1683d301ec0f3c2e109f1078e0da8c38831f13b4289851918ca3e24631418d8016000c15082d3101230d2090c5130a3231fa03dc1d903ba300c03d8bfa813b0434782407b8a320b4c05c402791320034029800b0096009c090892a804f003402880270842012c21383170062002c00188bb01f201ec62a8c31189a2f9404e8c5081f3133470c407b801a00c403d8c6b192a31145f98c85013b130c04e407b831a3f1400680311132063c3d683d700be01ec1788aaf03c603e4261869e83c7319c2618c62831f19c4118825b05e22ffa0bdcc5518b2424c62841738982320203dcc070986300a013c00d00962264029800b02e6319c03d8121004e247203dcbe7001a012c5ff8051189a00c4005800300f615bc0138c6a80f712dc261807b18c505ce00684210096109c02883171132014c00580270a461bea03dc50f1e89009e210800d0096109c02883171176000a005c0030016410c013892300f606d40f1407b80f6319c1448c3480f70a3c1408c40804f410c013889f17922f440da8283178901a66d78c4d186a09bc5e4400b8006002c32a87250b9610840bd400b8006002c013807b00d1039e2ba870f188d01ee0b9807c80d3009c005807b00d2039a03dcbcb00f62f420bdcd490e850326392874280fb032403e8bd082f31a0440b416b8d160902073cc75051230da034c29100d103260648c5504de3102064c27d051230c203ecbc704e22f1203dc28705222f12034cbd1050a3102013c0691e6a009a020c1870395009e034804100f6002c01380e70d2e05ea034c04100f6002c01381db0b9617140ee830501ce05ec26f84dd0c2e01a4064826d001218440dd807c819317142e5861718a618440dd816a80d317442e2811500d21474064416b83b6077403ec1e700fa01ae035801a81af301c0728bee80830c1401381dd0082300401f816b01ad0106013807b0016039c63a8c4f084e076c21081dd017a05e402081eb03d20b3c5f480e5031e0c8463c82f110a2006a0c7c6550b9617147c584df031e185c3c5879e83d3109c21081e9069907ae05e8c4f084e108408d8c7303d608a41908c7905e214a445e876883d7046c63981db03ba0d0c0c78c7905e214a445e801a82f3009c03d800b01ce31d432a85cb0b8a30940fe81eb023608cc7c58229096e01a41a38178846731cc05e8c4f084e10841908c7905e214a452f4229822a046c32a8f8b20de13747ca41eb804e30940fe842508420f3c05e807b03b207740f580e517d20b3c05941eb80f6009c00580e718ea313c21384211216095448381e99a920c8203dc04500f506d633082d3049901ee21080270836120c2e585c5001a01ec03a806f096e045c0bcc61710c501ee0f48dd71b721084013841b0906076c0ee801b046e05e434981db0b9617140ee84df00da185c03d81e7003505ee620826d18a9039e073828704f630c2073cc3704e2313a013c0450ee6009a03dc1d911c61e7a014c5131f99009e03d81c30b96173c013865509ae00a40f54027808a36e403d81c5084e10842e285cf02f2039c2bc8027036a05ec26a802b1e0a09047fa84bf0642325462a8c1d17de301c178856501ca24ea0bdcdb902f206d40ed85cb0b8a077430b801b03ce18440bd41e783b2216c4428203112506d6036811b048212e425f8c8c81cf011403d81c30b961714073876909a2185c0398241021e1a2c2d88c27180e07f44494027804e31420b5c109021e0032064c4b702d607a435a834710c501f60ec861f11b901ee03d80c9008a01d403e806f02d606d40ee81db0b8a006c2e581e682f705ec00441e983b6077426d41e78c2e21820dac347090206d42688f94836b106c2e286b70d6a1974395416b83b607740b5417b98a609c464640c9808a032403a877309ae05e66d48c6718de3132064c6610016032412641418cfa1b2a066c4dd0d2d032616980c880f701ec08b811b01930114006407b89aa01da013cc3904e23202005c2cb11cd000e013800b191e000c26a8bd280b7158484f40038192)) (q (ReplayFast.packedGroup 6 0x1b8c5d847d98e06409a3e2c6d90aae0d8a3dec35706e51eb600a80b4828b1b942f081450f210dd60a383748f530d7c1e9441394f2104a3d1c6ab16050ece23583b28f43094c3cfc0bd062d1dde14b82d70eeb196c12742fb906a3ba217bc2fb081e0bda3b9c6570d2218dc37747718cb605223b6c14716190ea633d83a88ed317a40a387d88ec318b4377475d84c61eac3a147518cae1bba1bacf0906e918462f487908a73009416b45158a2a14e4560448588961844242474f87fe0912392c42f0571012618e8319009239e238dc00f016d1bae22586eb0bea1cba380c44902b60e5a37ec6ad17391bee14e80a91ed50a9e153871a8dd3196c32b83988db7153c24c8f268d0b1a1438346c5847208dc18c46a59ffe1c6a34fc60b0e851a4e7ff82ba8ceb0c7418b868120a519ce3a38467069a121a338c5f31e99184630881e68cdf16bc5d542cf84a60b3a333c6df0ca50e5e1cb824d0725192e4038fff0c95199641a830a872f0e4c33283968ca710ec15c8fff0e4119464af88348c9f10ec185464b812a1ab415b429f853e10a2323cd8b056235ca314c295056518861438e468c3f33b466b828719e50f3e1e7891307a518461c58b8e8c1f17f45c7838b0e5d15862b08dfb0f4634022b0c56104fa0a246f04583830620922bacbaf0b5e276a2b7cd071c9a09bc702456199b209c46754539865a2caa29bc28b051e09d4729452f9a460a0c674452399f2341c13b8d22879f0d641e740c99f42032228ac32d15d9144e376839a89bb137467c450f84aa2d7a284c6911f4219dc39e437d86fa10a2097c247025d13e63d582630e79052e236814a89bb33a41388d2287671c0c3a1414f8d923d9a0a5c6c90d8e0eca023c03f008e0722002c14f000a052a14dc29b0851136e0e88d75039513262a79006891b076c1ad8ee0891708f41c942f388220bca132c04d04c90bbe2f982ee884b18b480e43f782a6006a1ebc35d0db50f1e12683948783235c32043b586b6006a1d9c4471dc23bc41ae8640875705845bd42d38be61264169857685cb1c04172429f89ca139c14f43a98092414a1d2cfe103f10de6214837905a90e8e318862d0e0d0e462148ef105361902175c44705d50cfe19f8b250182298a19fc0bf01862a5a171c44706f20b8a19ec5130a8d0cee2c184e0860b010c79042ef8932146a176c33516250bae16b837908510b9637e8640831f17dc0c7416188920582169c5cd0a350b3e35d82f485970df416e426982f6200201dc03b0c5101ee03d8268854710cc15142c988d62b2a12fc54f19a1096e29786e881cf011407341bd8caa06f2122c445148d05f6260817c848711341e341618bee0582119c4311dbd08c63858e968453110c0fb41eb8cc6202a0f4c4451351079e2fe83f683c7137480041d392960aca0c7cec503f20204795418d889a1f120bdc0ab135905e60568ada82e711240fb4157868e121a0a6c319063a02043ba412f888e19441ca412188620c2a086c5fb03f103e628485150ba503d61da840d076503b60f7904b0929039e26a802a819733141358cc2813b35cc6c1826f198d01ee025812e806719743524029808e037a013c003084e1084013802900f62f040198bcf013a19e41828317019614a440b8bd48197009c014842100f6109c182831717922f045e382e500162af204ec027005200cc5e78bd1098a2f2403d8bc101ea227c005800303b207741828bc705ca268c70b8bcd0f5214643de80e680670c140658027005201ec5e08003178e00ec5e3889f179205ec04e8bcd17aa03a40198bd081d3192425f8826819700a4013800300f62f045e4800b084e10840658305009e0c5c1c88bc281970b8417582e517aa05e45e3407b8096009c014889f1cf2009c014889f0016172c2e2810d179e185c30881db03ba229400d40298052011425b8a1c805300a400580450482076c0ee8674805301140068e790016210c25b8003008a003401480f91f9a13b428c81dd03b202cc15080cb00f6076c42e801a80f703b4074865300f5041605786b081f307640ee82d3016501ee017807a819730d4631802f019503b663f80f5180503a600480f517f500a608b802881cf02e4150833a8197002c00181d903ba02d405984ed05420b4c61a865300f73e5c786824280c7087c109897680bf081c4bd4027804e19e4816800280a71fcc3b38062806719e432a833e804f00cc2658033004e000c25b862b02e500ce019830518aa00dc0138c670006014c0da8c4080a7014c64086530046002c00181d903ba01ec02f80e90ebe0a8478a825f017101ee070810500523232029c00b000607640ee851901723f3415082d31882014c1828c5480a70084070803700be1d7c3ae8f4101ba090c310880f04b6079c6034033804e014c005800303b2077403d80330046008409081e3017205ec169814c806701ec01380030066032c076830501cd03b6182802700f600cc065800b0006076c0ee80ed1e9e05ec0048c9118ca314c325818c81db31440ab803718c6300c07680f900bd05ee32f86c481f3318c291817a8197000c090808f0016074c0ec81dd0062014402580b91f9a063c16980e101f230e402f8bbb18a2032c601403380f6009c0058003084e076421081dd091e0c14019803100960c5c0c78513117600a405c80e105420b4c02f80e9186a) (ReplayFast.packedGroup 6 0x12c431a84ea81330444775407f808a01fa02dc05b013125e65a68afb0d5a2cfa1a6c979069a2822188c4c104810086010831095bb119c34f4393884610641c94acb814a006a4f0c331161525e64bc89e10432262a4bcc207041a25e239dc6090e752b061fc8f52957f02ac16a4ab18e8e3de2496c92d1bfa38341458ce2925b24b468782811cd124b6496827f1a05270626e826f0512397a310c9c10c4209fc141826b1ca51886558826d0c412af61ff8c9c8e7b119c39e4abb88860b1228ec0af0a3927964f286b095730a04135828319e52ad66f18df504ea336a558ce4304e2399a557c3fd0f152a5e7028e3704ee37ca4dec34113792a06221848294f3119c2144a55821a1e4c52a4a63847e0cc46fa42ab855607b252fc7470911295e3a38d7a94ab1ad44704a5388a207ea0fac5fb03e9291e7008def04ea33923eec4310fb9290e21b8ee70ead290603681d0944b172c30c497788ce25da50eca1d01ee04046aa4a1d9a0603f465f40e581ca03ac65f49ff999a03dc69b49ef86823c2a4f2c0b10d65274674987151d5926fe1ff88de937b11947d649af8c16174a4d4c6150ba50b461a282d0934b08341038984934728c4549820516d90eee1dd8fb6916318b4704476f8cba1c8c7fb472b8d16293a2bdc5790f6215ea0d6caed0d162e4204fc5ef0e55001607b81e1035a027c0028f190edd20ae0fe88b089871924261882a89f7007432284fa84a3130c128483980be20e44d1820b040228924d1ca81042e27ba395c4450e55171e2f585c693233dbc2e9497782ca2b5c0b4496d92ea1ab44b0496b888607ca4afc93512560cc44ac49439c42158c720493b9c22158c703479b8f362d2249ccd090ac6344249bc26d19e1218e221886292632c3c3568b988a2b14545a4492f925e338c687826d19e924be497828504f237aa497ce0d04de3952496c28b050a37f2492c01102c9248e05783470291171e2bb85c70c311cae3a5872a924317ac765491f888a1d2c243491d87ba11ca096c679095901ee096807a8bc7117c2f146c5884e009c355841b05b5177e21d896c8abf177c2af414d8d8a05320e9c43303a523fe2268796825f195c097487590ea23fa48bc00f017101c60a9807091e3198c25245198a3223c2225c44b0e5d0e5620e84150729244e0ad81d0921708d4485490d8bfa1cba46fc43f1f950a3614688de921708e416b45578d56009a038c55700e11b9e3738fb0878f0f1c31b86ec8cb7195c32d83948b5716ac4de85a116f116ae2d58597137d21462cf85a915391b9e10e821113bd14de22586e70e5d03fe4288d5101fe041c65b428d8a6e242c13b828d19d9242e29b8cf304e634322fcc5f90a35240e2d88b6286b7295c55386ad151d01c61ad807087130e1c1c44391888e0e4247fc891040e21fa43ac213043e21d2335c5db0bba175c51c4063888e19aa02fc06300be018c4c8821913c9018e112806280bf083402f48f98cbe1272478c65f094922ae20e84150735218643088aa91cf16cc2cf85a913a123961ac8f7c91c707241c381ce8c3f238c47388e504e20a2430f48e791c60a4413d861e91cb336c13e8de291c7238c472826d050a187a472ce5304de3432471ce0b1bd209e467048df91be390c723829119d5237e46f8d0104f633ea46fc27d04f2399a46ec59f0b522de2467c6370ab11fb647188f9043e084c47845738ae61fb21c4cf45071215f244fc44903b20ed677883b50851216602281248fdb21643f6889f156121665798ab9066624da2b9c8590ae522f631b862d0dd922ce80c8c9c839b00fc0e648b1916622c445dc32f066e290a459c907121a0cac48148b194ba0cb4524410d815a0432329c6df0d5a194a455ca4914ba0c9452a478588ba1e1244fc32506522482446c60d1fa2223410682251219223646f821311c921864308a43064e2902430c32b0662294a2b9c573125a0cc448f4859866a0cbc19b8aae85831ab421d82c08fdb0cb419289308f4717dc1214611802205a22f1c60302ea07fa0abc4670882055a17ac325052a0bd228acaed07de276a287c3fd09110f262e287a300150d3652c8201135d0cfe370861081f703ec42c42ff841e29ba17bc18304c20f5207dc46701f62b5c7ed40fb88ce178c221848710c20f6c19f846715522e9406087ed0c163de439f86bb0dee03ec1a082f681f7119c19f8aa9174a030443083db0bc6110c7ed87ed0c161cfc7bc8b4904522ebc37180e103b203ec778834d0f361b1c364887b0d7209246be40fb81b603ec17f8faf1fbe1cf219fc3a710c20ff419f430187920c0219fc9db0b4a2ed217bc51516560cfc5768aa90a1e2d7c5a4846105ee0d5c1dc87849103263c21447ed8fda2d7a43dc5fd1ee11fb65548b49165e2ed2394c7290fda2d2a394c6e10e51097e2fb825e90c717dc0fc48618bc6110c2de4859970a083c55440d9802a0d7c06c450f9656143c57648519aa232ec07e8cfe906320c407f8103197120c66ac80f71a15035600a801101a920be3058c9e904f1b5c1b145e381c23e8a27bc4350bc613da412cf21060a01340e3481f83e61b9409f87909037206c10d820f13dd206e51282031501204613e8e4c8f372bb411f8b128e531b7c5a144ef89de1e6c394480f87da2d22405c4310e3d202621b872090032ee437ec6fd16251fc622784288fdb))))) (q (q (q (ReplayFast.packedGroup 6 0x7a45a88237046a01fc0348877111602ce10388a480ff009c22285c50d561cbc319863f0de6004c00685d10c72045c2fc849909610066319863f05ce09dc00c843f088611f403f86ef0d162eac4388dcb06d6231a03fc2e704ee0064221843f0d1622dc0bb86330c7e1bbc059819b00fe15f2059c6330c7e1bbc31c8235002e0ab4059806d0d2a229c463823f06d101fe173863900fd006613b82e702ee1aac3198239002618fc11d80170852173c2e281d90ba200345de80b9022e146c00c868b0dde0594036908309450596319863f0dde076435585d1177a004c00681170b8a005c05c851b06da07643458873046e004c11a807511aa36cc0d88c1a803318cc00980190c7e08ec11a83ff00ea12640b285128d1700640e28162855f236c35688d0855b0ab415882af1c010ab66a382ad1aad0b9e0bb82e70d3a1a2a390cd4d196e09bc69e469d887e1a7431982370c7e08d437782ab112e3a141568e408d3b08dc11a88ad11aa15bc1568ce904ea37ca345c2e7090d0db600c81d902c608d46368c21188e0ab459842e7847208ec1738429046a08dc03488a685cf11f413bc8a7037708d411b8621035f18e431986908337232437088c282ef009c778842b087e110c0bb819b08fa06ec13b889711520db431e86330c7e1bbc0d782e684ef18f43198237046a09da1b6c63d0c6608dc11a889b04ef1acc497419b888610fc215819b118e18cc31f86ef05ce2eac319863f0dde08dc11a8277112e0aae5238b631c9609bc68242778c6618fc377848907fa0f6c13b88a9113a17a41ab8721106a20ec3e387c30eda22844458207133a0aac4a888a28337110c21f86330c7e1bbc0cd887d05cf21e4444827710ed066e319863903361a4411b823505ce2ae42b0419b83362192173c43f0c6618fc37780190886058c11a82e7113622a443281430dc236c2173c43f0c6618fc37780190886058c11b823510a6291c439814306d909de11b823504ed0aae11b8235118a23644528277847e291a0bbc0271de22efc221843f085618e431980190c7e08d40bb847d055609dc37786950d3a137c036861d02c60db4173857d0d1621bc46c88a5110a050c11f8db08d1708d43a8821910ee1a2c4414751846a2194436868b847e250a173c68b10f109de0138ef1087e110c5df842b02ee11f4155875105ce09da345c8b50432219a13bc8b9112e18cc11b80190c7e1bbc370868b00da058c5988db71b7609dc6e0468b912e22bc3458eb485cf0f6c319863f0dde0b9c03681c50a1e213c43b88a9113a17a41ab86e10e4220d441d87c70f861db4450857d0942420c2a788a3133a222a1b4c237046a0da2173c6330c7e1bbc11b8019046a058c173886510e608fc1b4c3691c010b9e173823f0362214e11b82351b4a368c13b8daa909f08fc426c237046a2a5a3a8c43f113618f4319836d00da230434586b3046e08d47178e5b04d639d21b6c43f088621f44348201111d0dae0a1888685570aac42743699c6609dc6f742ab90a618cc31f82350dde213411f885f1c8105de0bb8853109a0fc40dd417782ee06ee0dd863d0c6608dc11a86b31c1a39541358e68837718f4319863f113622a437786e10d663a4a0bbc63d0c6608dc11a81770c4221dc4548897035f255c41f87590d6622a42f4889b0c6618fc11a86e10dde39fc71c8369055505de31e86390c6618fc359875102ee00640b181bb046a06bc434836906da38e20ddc23506d606ec4344bc1956a33ec1378e4286d736f46e2836b1b592efe0138ef1087e110c00b80e1016618cc31f86ef17822efc07e8bab1ad12f0631e86330d652efe319863f0dde2eac73f48898dc222225dec013002e0764059800c977708e411d84411216155c2144bab918e1b8446d48d9918a1b8446c485f90be1b84429487590ea37744424b63850209ac67b4b61836206e40dd8cd48e4b06c40dc81a519a5103e41e88410f6e1d6c392840f08e52d7622680b696b7115c52147798bda1de25acc63d0c6602c422686b1121527fe44a8203110d039607289fe908b2d64102820f10892d6643f820310a92d5629d861c96a307642288ef0915b22b437088b890e721a43708872966322b4433814310f1235644d86e11151232646486e311a9230e36f88c2964b19e484a4afd8e1a1c24749496d92da24d218ec31d18c20c5a05ac00f016926760ba83e30df2117c76b47d58e2e17843ea450388b629da0d1ca7703462d7c4ce821316a1068e0d1894f133a2d441078a76891f0c9c7ce41a3834626e42f88fef0a8216d45aa41a386f62bf42f88b2516b607dc56d815d02f211440478b5716c22d642f288070d5a138c41e87f50a02140c295848f03452c965d48b31164a35aa5a5c6571e2d26764ce822916b62b7c5b1499d93722d2c3a48a7716ba26e4104820d129e26745af4b5d84522d6c2d4859916be2c845ae45b98b721cfa5b1c5a916bd2d2e2d98b5e89771bfc25d4b438c121d24233873e964b1d143a4860916c22d443ab883d0fea29dc102820f1436253c2f8837b15fa178430b852b0a7e15045ac8b5716aa138c356849109f92c863038d268e8318242f7873f0b721d0233ec5410c39193607d885a80a7193425e80531f2d06ce04081b28b7319f42dc461b8bda14fc30d4b0d82fe060c5654af58a321294331872e95e71a8404284ea9413) (q (ReplayFast.packedGroup 6 0x239c33789d687970f2c36b868490df21bc438896e8a730d0414b844113de0b5433086c3013615f217cc2f90a7121d62f68ad890e3080c552486f90de21c456f8a3a90e7023c0e9487192de2e041078aa490df2ed44b78211154921b64298f1090d716a45d64869868226fa09ec13d0031219e2f086e5101121961ab878490bf04a45da485d827e25323a0c6e10e811bee37d8018903b1b942f0881c90b719e426784ac90ab11144f343d78aaa0f5a424c74d01f507ee22680ab03f51fa634a869082ef1fa4768884902ed214e05480188d2b195c32a8694909f056c03889ad06d20614426c06703911fa67bd87e90d29212e20f808c9093146434a48458e9a1cfa3fec17f03060da23fcc3fd048907ae22885fd15ea05dc0f584a50cbe1a523f8c13f03e903d612a80f48fcb17ac56c47d98b4609023ebc5ef0e9618623bcc7a50e8a2c12359c5ed0fca185a345c607204d1996256862d0941190637083ed0bca1f7231fc31507b118f61ac83fb059118e630485ca8c671f5c33245cb8bda3cba29bc7490c3106ee23581ba8a5314a406180bf153114a659380c114c9144e3988320897705441b444a3853a0232243c44d03f110262f083df0fb5101e20e8ef287ef1e4c5c988b111c1002e005868a855b002c156432f80160cba0d9c00b036501ae005806a8783002c586436b801612ea0ddc00b03750da60058d7685cb002c56542af801614da13bc00b07ed09a6005887a8473002c172418f8016063a11bc00b1e5108d600587f8835f002c134418d80160632082c00b204900ae00587fc8037002c32040198016006a009c95311fa0814488400b8016004c00c8409005608e408281af03b223920d7c00b002600641b441058016004c00c84090892128a015c00b0032101c009c0130017002c13b4013835e229c11a8237001600ac08280130ac100ae4668019855e002c23b801880270f040e2846f055e004c3a6836b0c1217c466f8617022e00ac29d8778878311bc0e28b8f090e0aba082c8a706620412178c28119f10ac613a8ce88197032c13a82811ae109ce139827f19ad0abe453800b0c7218cc28941b18a7a049a059c5f1201101fe5d1807d80fa396c1378d1e80fb0a241388cf4802f1124086400b914e002c00b807d05e1005e00587f1114d002e2e58017068e18cc31e80b30d6622dc1a288bf11a618e436582350236043c08a81b1055e002c1e085291d760ac471f400b8b96045408d8017068e18cc31e88a701661acc23f847905e21f642e8800b0a4201fa1e0cd9f05623602178c2f1002d0abe2e58115021e005c1578d3917ba0bc623f84791de10abe2e58017068a22fc46980c7112906c611b8235001206c41588d331ac20bc46a741b19d5239641788d92816702cc00bc8cd002e0abc46b40178f9e23342e5863d0c7218cc11c80130c7e08d400b88a7108a0f041b5837b06961acc45b846d113e06c44638bab047e1bbc71c4845919a0abe1098894836301fc44a86330c7a1acc10282af110e02b40d8407d846e08d40d7807c8fe318e43198235046e1a4426e42af916e235c15788950426081c46688e9110d1c4621d88070d5a1c4226ec9c109ba37cc13e8e368fb3171477847798be2005c7628b5d19bd172e42e85cb119a083c44a45cb90ba172c4ff476d907621043e1875b10951d461f88e108b97110c0ec85ca8e830fb43ee472f8cf2013c25a46eb8e4600ca373c4cd07391ad604285071edd1a760ec860b0a9e418412f469588a22432345c1db0ff21b12313c60b0c4d19360bd88fe8c4f061c3ec460f88c62b022fcc5eb0c4d01ee025807a8bbf068c50d450d8a1a2bca2dcc4d5203d155e38b85de81b3076c06c412f8caa04ba197c60b09761cfa156c60b088a119c3a385b9156108ee1af817f1fd506ee3a28740820b0c8c45b81bb055a22dc1918b59065e041411d864d117d0cbe220832316b2128a156c8b7047208d419185f9065e155c25141bb889e0ab40dd432f8bf20cbc466423b908a0dac44841bb847208ec0dd87f08bf31104191890b0d56009c2e5c239047629e2197c32f10b9155e2268abe820b18f43198239046a0b54082890a86d30da42e541bb914e18e431981bb0a271a4411b884d0a2639341388e7a8a2709ac1418e5e8377105405985130c7a18cc31f81bb0aae17f43c9810d0d6a1cbc30786f303ee10222e5c86b10fd155e05984878e8a21d21e4cab504d60a0467640b38e8e02ca00ccbbb003102ce22285130c7a18cc11c823b0aae119c21484870b8a172c1e4834716061ad444588770c3602ca2abc5130c7a18cc52a451390ba155c3e780e10a25155e2ab85f88c9b11941a08bba8bf31f3c07085f90e8e19322fcc4670e8e111477880e107921b9a2abc46716a111c62ac84708a27144c4488849044e224a289c5130426084442a45139196083c42d44a386d623321b6c1c30b290dae443820511290da64388217110d0b9e2e28a24855b155c48541b18a7e1de20cdc6090de105161ab814482ef17f45294165852a3e7a00cc467003101fe15788b680d3150437840198472004c11d8017003211145a88429004e00345de86ab017207a403f86eb00d2120c0b283ff00e9059601386ab0ba214f426885f880d308dc11a8069114216a4452407f80322d4400b8013047208ec2228429001a02e45de80270d56) (ReplayFast.packedGroup 6 0x13b410582ae86bb107418ec42306ba0c7240fc343052e19323c9c3fb0f4d0abe1578b9c89ef028c11a887d00ce073a157c7931709052e227829705ae3bbc236848d048e053436486c7029617141574375886a13dc3718374859f061c167480b9ada3d623c9c1fd0f26202c55488d916be2ee42f2881f1199236e1f58a4291b32364554481f8f4611340bd80ab175e207c5a448d98e9a23341d38bb50f4620a62cc8bae90171e4c4008b131552116c5dc85e5085e202c420875b1051235e03380188f4f0d6438047938f4e1e4c554432b86562bb23c9c79311991e9e0fe8aa90f4e23361028a3c8f4f17f476d885716922ebc1f686e30f4d20a61798aec8f4f2c4c3d3833115d91e9e2fe8edb16922e3c09f8aa908b62c4c21784730fc21f043cd837687af0814554436b8bfa3b6c42b88e11052079a10ac36b07ad07f64ed81fd0a0208523c2c6070fad085656f821511dd18ce2f589928a0307f458f89da87e7153431942f386620fcc23941fd93b607f43c2837b05e626620fec9cd03fa276c4d8899905e617c44e1845b0d5a10c42f28807107620f43e187f5139e138c7f8852b0a02023c0fc8cdf089204fc4db86e107da1e9a3c2cfed11dd07f60fe89da85e7270c102898483fb1f3c4ee40f587ce095407a878503fa0bca460c45b03ae0d5c207485d8e8e2172411c5e5104522c611a814890b301243c1423984721d0a260ce99098234721cec4b1073a216233fc67f20520c6a42fc67909c10ee61db842311810bd61dc82f48b43036430685a110bd0b3e2358743059e0f6242ec467090a0962314c3250c511e5e3db82ba8ef7296c1988a4e87ef036447342598886119c0ec874711c22e3c78186cf048a0fdc40b82590e7a10a47f9898e87270afc1c9412981b204a21d0c29d07410dc6208837081b303644684219827e241206cc5b301b2084c4e140d98aba16cc4d280d90b5208644ea43e994b61ab455643a188d23f1a1c0c0d101a6006210cc161068a119454081d90a9e17dc4318159135e02844d080d31ede0c6a0b3c345052e059c3cb41598886218c0ac836882cf02ac1bc40d981b2273406c820d152503664588681119a086406c82ad0bfa0e8206cc219133208641d080d902c20fa206cc8cd04320e8406c846103ae27742ec8717137226dc21b835707c61fdc3708791106a04fc828896b052a02ac4d840d988ce1c0c1d9838113ba176438b846103ae110c0ec89b7086e1fdc41a885d01b226c414a905106aa10a43bd896b10c6059a42ec7a307d316a44ea43a1934a2662160c6e1058108664668219041a0e8415685fd13e10e861068aad119a083446b88d910ba1eac0b08a771542293c1f486df04aa0e8435b8a5b0d5a0c9472a8e650902392217ac45d05e90e8653b844308ce0d1c0558a8112d60e2c3d58a4f070e09541d08e4b1cba0a0c6f7485d8bb229dc53883e9028a0d5c3708aa110ba1e4246cc70307660e041068a7111b21adc52d82950d5a236c1918711047e293a46dca5b14e2293c124823f064a37f246cc20d0f4621e246bc20d117308644f842f584aa0bd2458c60d1fb6220a3cbc4430f2d1aa62fe82ac8d0316cc4d9438d887a22c20abc15709d50e0623383f911720e04340826482af1aa421440cb8e8e055a04ec0cb01390df61c6837c8597111c16548998682237a2abc0e111310de63c5829708ca0d04362844106f1103e1f68556803b10bc2074005803a001202dc4c100b509a6228826891ab116422d8a6491a7023400c48d18b66266240fc3dd06ae207a247c42f091d23364668213044a2662466c5b31385232e1448e04904f209c43b468f8d2a1a3a464c28f04ea397a463c28f050238da462c4a70d21230e47682d4918319741cd432f8b1a26ba18fc467065d038e6c48d0101c6354a0a0c141063d22667e68898917f1b8c55148b98e06183a3b8c6550ee10ece30583b28d630b6c33086b087ab40a428583d4915b02fc45647c588521f144138594916f002445b8d0b04de394245bc285126d22d645a88b7117209b4677856319ed22e6672856319b922de14282791bde158c6f248b5927622d41378938916b395c2b18e4e916310dc50b478386820a5c220878313dd1fee31687fa915f173c3e248ad81822ca21dbc3b70291198616d866105a91f163e28428890f0a64243480992c62022454c4cb097e344a453c5a916f922960279026914716a451b48a18e060f5244ec5dd0bae288a44dc595030a3fd2032c29700c9225e31684a4912b18b4318862f06c63e1a449c0bf01822c8a448c08909d5062e2d48b188313062c0c48018911f3ff459d86df166915de2bb825e82df17040b7488b8b5225522bbc7b109910b2e21182ca813723b40464025813600942bb4889814e21f60c2887c8daf061402281c88abb157436b8fa48f0b0f9c3c2488787be0d5c12a83ac8f571eac1318adc8abb087436b821113e113f6271855d09f9221636f86e114d921f60c080188daf21f436b88839232083447746d78dae21f411487e290ff06040a881ca90fb21f43068fda90fb1b5c114887b842221e62d48aa090ef23b4214406b803201ac65046d78dae21c4109891890e3256436bc22704222a0a1d0c2d5029219541d046858b5223aa243c0a7011a170c243414587c20512178c5a916fd0ba61788df2826b005409a82e88cdf))) (q (q (ReplayFast.packedGroup 6 0x1674120439986ca0ae43c6859701f10ae610882b90c5205844b442b987fe18a43d386291b9a056c4b5871b011e08442e8896d0d6e07642ad84671dee0c8c1ff8653126a10ec38f883d0f6e0adc11e82b9073222f421f82930852406482986e9034224aa329c5d1042225d2314c207042224022e8c213041a062c2e88b07138517460c58485840e084c513418b86ca119c122874707fe12140c586cf1f4d0a7e2e8829e8a67167c5c1452f909e2372291c59f10d5139e2d48a4a87430d642c1827703ba0e821c7c397049a22ca0f2c38f03c9130614e8276863b11b42468447068602bc18e86c500c90c762238297068602bc05282db0cc20c7400c42d390be138434886570caa0b4a052c29d01a2139c052808c863b034c18e43038606098437d448b8916231c297448b9cf6232c68342c78a4623244088e7a856b176c2ee89868317167c07cc0f90c52062c552820d042225bc15a8347202a276215acaa5040e083423081d7087e27641ff82b516222edc51d87171b9a056c4d68b9b011e122a15acaa5041a1d3c4ec40f98c52062c07c82c7040e157427680d907fe1b2c233860b0c7a091477b875d068e1adc5028a0b0bbe179c15a448b852a1a9a163c4ed01b20ffc21f855d058e0d1c40642c78916157427680d907fe1b2c2338ad71dee0c8c329815f1daa1304520811504821a5c299872b058e3572329ca5b0bb20a544f88097155a194c55046a7900e10ec35682ba891713b43a780d881f318a40c5848b0d4e084410383ff01f225843658a30856b09541f38e5481f308441038dcd1202119c77b834701f237341ff82450c7a081c15a80c714691b2e038815b135a02841b4887d00ce071a353c48b0c521a9c06c88e913491a9e106821111dd122e314848b0d961a9c54946cb9526373410ec9f1043a24620d9c1b3039d1a9e43c80f988ce3bdc56b815f098203e2245c6290916036447485f391722662245cfa705cb058443c42bb906a20f482887b706aa122c15d40f98c1601c42a785f302be3c9c36b801905ca077407c46a5818e02fc4b246a38bb617744f9469382461a8c09346858bba175c4f64651802e1942340c5db0bae2a8a328c88d1b9a1fb2314c55d0ca2084c5528651043e084c31489f08ca32a0c5c08207144e18a6224810d109e0362284c5a9161d062e0c58b16836301b40d8418b8d02062c2848a65040e283c1ff815b12d6119c5408521822a244a284c52104521424108893c83171a040c58213043e278c0b98508831729741038a0d02c2062a290c521040e084447a452193c6087448345098b522982280c017107113d631b8760898b2bec59f880716991306240811b03a10d8e36c83628617024c0488af8860b1b7c50942b5947e282c2ef8a37140a0a5421d845d064a0954328830a855f167c48142a78dbe2802148c59f14750a1e1938a0a84fb0584342427b8bd21c5c219809704f6201c41a883f20a21d644be427986ae10cc3f082790f821ef20f1c4331296078a13dc6ad012e1a4c40342798e2e1f7c3f09051106e0a9a09ec1c5027909963ab86e5028e2cf2001cb4904ca0d1400188e9068e10e45898bb90f362cac5768a3d086617a437087f7107620f43e187b7138e0784314426584ca2e12138c17f0f5109965a4826508722ee2132c003064609c457688db04c909c622d8aa884cb2aa45d788cd040a276c0bc8a3c83c71a9415a407d80fa3394719827d1bdd069e20b900c80fb01f4138828919ed01f672e826f1a41000e21c82af068e0d1435b880100062bb403e8249022a043c08d81a70342078c3cd88010d6e35140048e1b09ea2e720d3c249132e0c141d9879b019d06860d081a7050e09b472d41a79c5e09ec6f541a19d1a38341388e5480fb0abc1a3807d0672000c21c86b710020d14497867b04ca0ce421c88010d6e1e6c7068ce31bb2069c0e7850080fb000c21c82af068e200435b8aed049201f20a0c85d028209ec1488cf48283396c13c8d1e80fb01f40a08285050e347a0a0cd0f05123a3203ece0d1c5e0a44671400388720abc1a388010d6e119c1a284810f36000c19c807d021e046c06789c9028218bc284407d88ce338c28486310c5a18bc365873d13921c1c1e283fd1bb206840fe400388720abc1a3834509021e6c576847b10021adc0018249022a043c08d80cf074e101403681c5035a25ac7528dbf1ac6078429040038006119c260807d10420eec39e86a71f91130627c807d80fa09245d144b9897222a426044b9897213142638d14855f0abc466cb8504162aa242ece8d1a1e09f472a4711852a1c42382ca5911ce29ba195cb8506562caa337c1990cdd10e621c80cb119a2e12162c347058919fe1d9863d0c4e35b40d586ca8aeb19fc258455381a220ca296c35f02aa154a131ce4d04c63a1a290ca2f146614b451442e585ca1482277c70507b110e64668b8508ce1d1c21c8d7b15ae15d221cc8cd170a2e545768b4907e21e6c4668b85088a1d1c2778b1310ba28f421c846706460d14595829511b207c45548b5f09f20d5c12a8c330ea923664668b8510ba28f44ed82011551196e1fc83590cb61a4482486770c1d19be2d2866e919b2aa446c8b9d17262332473c23f14992396036853d023d148629084e70031017625b805c91b3236455448df987a0f62125c4510bfa23ec12548d988de) (ReplayFast.packedGroup 6 0x12ee16984918196157221ac0d90c1a3f6c06c8882885b23a409440c3818602fc54d41e383c6101a211c54709c10f2e352893e85eb0bd41d0c3df10c90cfe219833e821b043441c43998b3227521c6ce13095e0d76025811c867f1b94356880885f3118444342f382fe3ed210fcb930251081e4e28213133506c64c58213135504a6065812881f3072c0e78067046d032e065820701b203e410f886914e221e406c80f9043e21a4179806d0362110414b8343172a0be43c583db04b2032c29c80a314ee0d5c556859f067e2a9409f887d0391087e541821f019503e61ae80f884b7189c20040f984b6167c07c8a7084b70d7406c82f304b60d1c220846709060f6c5ca8259019601b42ee838d14c906c61a380af03610e365568a4f14ee3ba4370825506ae117441a87990f8e04fc3e683ac86ef166456643718e621652179c2f306bb081c06542f38b622a2a13ec7311135096e06581df040e0bca065c0d904fa0d1c220835d01b209f412c85df019611041a38a3f0e2e119c77b8a17071a0d5c3708ba1106a20ec41e87c30fea27c448781d708be08f4828829305aa0b5c04780af0d5628c412d8a3486bb06bc05581f3023a0544326804b11d9032e06c80cb04fb036413e8f2d114e09f406c8f2d042621e213ec27d144d052e1a1846d091a052c1c086ab0d5e0d740138ee086c70fec1d042d3934a17ca132c43504c90b1621f865a855b17843ed405389e6014a10ec21d1f450a4621685d0842b18c410a425988820b1207cc36501f104ee09d836283c7108c1e5413583b604d20e9c42d0ed9014e011805281b303640e9820714b5074e06c81e304b208a450540d983a6081c156825903c608a406c8a17174220ec3e182910452124450242af80da14f424c82d2855b078c12c8229147e09640f182290bea0ab414841d383c6096411481d30439078657e800083a70e6421981e304b208a406c89f1149e177411f837114ca0c9428483f1055e2ab437087f7107620f43e187b706ee07840e942af94ca293c23384450e8e07c453b84f9055d0dc6527823f08660d145ca8aad0dc21fdc1f8883b0f860dc41bb8a77027e0ff41248a410975142606c824889772a2c34b872b1c15115642f833d8d22138212cc50910f609643f142459e062e3c2fe8747048a215447081c51ada146419e87e909c10876314821c836706cc0e8425983c6036425d88e904b21ae435b82490b522ecc5a2893108a912ee43c820711451246370843b047e0fc41b883730bbe0d541fe82c8890b1b8c5d9445595ce1b841f5c23f1c710abe12a8df283c7078c1578afe86b712445b342f18b521152157c1e310e2078c296848501b2183417887190a5e1ab4157835b0d72223c1f542af83c60bc429782af00da201c41e87f5106a1f1c356848501b223740ae87d30392023c3fe825b169e29f4599899d16e10bc60f184850a4612ec1ad82f08977148c0f1848510ae12ec2cb452f83c614b45b6452383c6175c29944e781822dda22ac955042229fa217c6ad17110dc6219823f0b4d078e10981e314b50d6e0ae852f0fa6028443e41e38426078c2ce42b386e20aca0f1c213090a10bc1ad845503c6148a1f5c6b70e9a3afa0f1c80710761f0c35683eb0a5e16a452583ed0dc20cc411f81e287d7201c420875b0302061c0c2836915b60fac5258a7508ae0b921f5c80710761f0c1f584e68a5f05742a781f70fa6072c0e484170142019c09e45238a462ab222ac523085e0d6c06c8a4514e6201c420875b0c1a0b9422a845714d2182c38188448a47084c242835b10ae14bc25dcb8f1e0612a425d442f8a5a084c54943eb8dca10bc198823f07d60dcc2068a4286b714b4242852302ba176c2eb859f0fa6023c1098aa706b6201c41e87f504b62a522edc52d0b3e084c54745d98a4205743e987fd109a0da22ebc48510ae148a2e8c457123916ae1f883728b4f0f7c3de452d8b4e14b42d5821112b116ae54185a78a5a1686109859d844e2462296c48502f214b445345978482169c5be452d890a05e45c982130d02043421581f502a204fc05680d90b2e0e04430859d0a5a2a8453886e507da1db22cec2131559165e10988e50a5f09042d38aa08a5b0364442871c8a4305fc2964485890a0bca1fbc3eb14c50e6606c8a7085831a0c84a42b989c60b0213dc29503aa09ea0b2c75708ba0d5c0b242b5864e1d02111cb81031716645be40d981b217742eb85d903160ae415a8161002e0e64111820d12290e664ca821111d50ad606c818b07320fdc15a820d0d450fde3068a5710710e662eb85dd0d0a08344c042b98b4225fc0b089ca831703642ea8edb0bba176c15c818b0732295c51f439981b2175476d85dd144d062e335818b11390ae606c85d51db611bc13ec21305e5036613e82b9111a0ae41cc85a101b226621ccc2b904fa183428042b981b20ae41cc8161109e21421ccc27d01b20bce4f8821f15050b9621782f284fb09f406c88d084fb03641ff836505721e3413e80f885730ae406c82e48573036410e427d8b0216744288ed500da090206cc207041a084c13e82b912f619440b080d90b550ae610982b902c209f4108852f02c2222a15cc48504fb083410882b9134a058413e88e907ed0ae623383ff1dee0ae41cc815b0a4225aa1ccc2b907320d943c680f907fe081c51b815f1482)) (q (ReplayFast.packedGroup 6 0x152c0d686971d4e3a7412084bd108634820a6c44d1d8a07cc444816e81f7365c73b882b1bb5019603285f1000221bc0c680b120120306254854480cb017c103820c807f017c07d400180be00fc5d48065045206242248dcd160e0ffc43487930d6e20040ad8581071e0e8c000406580ca00fc5d480c10277017c42440c18b320daa032cb07007f04ec56f8065007e10d401f894880cb00fc59c400180021be40d140438666380201fc03f15be04ea01fc03f027606ac30480431e5a019406083ed0dc2053410781d30346115c1fb8a5a829b246437081a3133a1f242d188370d6625b47c640c180ca04ec304803f150625640d1835707c626741d887c90182168c41b86b30fee17945b54065827606ac0328aad041e25d2032c13b035600fc5a9895b150a0f8c1ab84e70761010e09d81ab007e078c0c5818903be0fb43708599085a01940d885df161e115c1fb403f8276062401f81b7029a08447968d6b06a6010c1f681e70756083c5494211829a00fc107845083cf083c52d40658dc20fb42f881d9089a02c40328ec506aa04fc2cc87910bca083c546414d836e00fc09d818903163cb46b58aff06a62b4c0218333047e192c5b6404383ee106456d852108d2010c398814c836f06dc01f813b0356083c55641e38b322eca0dbc13b03562e2201fc919007e25640db893508b60fb4370892b12be0b9411f8a430fc225a43d987c110e62b6a0dbc13b035625d201fc13b0c12062423485f10b0207642268297031a1d940588f2d00ca3b141b0800f002209842ac81b709d6188c3178efd1ece101c064824f077e00fc30f8599124d04ee02f8b4900be078c38c82f104521ae4394813b049213c411980fb044e0ccc11f8e0109021d420f1c13b05e208a42c081e30bf6079c42a82451ada12b20f3c05f0452079a0f1c05f049208a41088aef162a1adc40087290d720faa09dc05f03c60624178844308ca08a40ec829701621e2c2b383410f060f6c214835502761e5417b84bb0e5210dc36387370c46174c2ea871d10761f0c1b9823d05ae279444a80111f5e19d217bc05f04521e540f341e383120bc4112849100be1c6422181f115762abc12483fd045216040ec87290d7213c427985fb1e223f040a8886d0606160c17b87310e661b540f185d3007e141c113823f116e040c672422780be089a279c05f09e21c6437e86b71c7208fc11344f180be2c4a248c4730ff20bc2239c05f17710eb62f187a107590fde21b847307ee1f7222cc7cb05210fde2dd827887570cd43568095003a201a178c2f100be0fda17fc05f15510bc6112805f05e22aac1078b8685e3083442b805f041e166454f418985e22b7c1788ba903120bfc1d58435841e29c21d5c2f11752062459c42ff85e22ea40c489488467017c11942f180be16641788229175d0bc602f859903120bc422482ff06d6083c0fb8a9e86d7017c0b0896685ff017c1d542f180be2cdc02f82ff128d0b4e02f8b48846716644b34061896e01820c4c2d309222b6c17881890be23fbc796815d086a08cc3048a6508de0d3c45d871906ca1164294836a88b311643a085e51525124621a84518b322a8221ac233041e0bc2119c91905a618241788189085a3cb4237857308b61c64119896d0b461aca216c59912d10fde38c874d034f03ec4b8404395b607dc0ae852110a6060c0e48043034d0f2e2f086e50b2220dc3ea856909e2219a178c2d315be2c6c1698adf15060b4c56f82f1017e0b4c2f881890e320d94304818b02ba3cb456d8fef0ae60d3c1b586b71fc2362c57f86ad16d90dae80286b30a22036c2be8d870d3212fc6c442f185a62b7c4ac42d3844a017c0c4871901f61d34114882884d3017c5af42278b322b92112c05f12e1084e1fb89288313084c5568225041e0622112c21312e9087e02f8b2a8427084c1b281ab8e8a06aa109c05f0312081e554805f041e25c20c4c189040e017c058844315be19cc5dc420780be06241038b870c12172c2d18b68840f062402f87791709079e2cc8bb083573c0c42b81e711c219742fe81d90c121e946b681ab0de609a436986b50e7506261b28207042608440c4805f0452036c56f8b9f1556151c39486b90a6222b46ca42118f2a0842109cb890f9e083602f8b84840f081c10683650422062402f86b704522b7c4008b9f15562cb458a86b90e5202fc04a8d691fc2366a108c74706d508361038573069e08341088a8512b62dfc58e86b716de2c0456d80bf085e3f846c5421180be215c1088b7a841b081c1a7857306ca156c10686b716de2c04217888f0d7239fa106c20d04231d141b5420d80be2dca103c05f16ea1e5456f8ba68313017c56f897282530d0455d40cb8312165202fc05f085a18342ae80cb0a0204a202fc2070196017c1068213044a2632106c2070196017c2168a6b041a26d2103c05f085a081c4a0821114d5081e10982271211030e48d80c314cd07d645683ca83a70cd452d40d988323daa02fc0d9085a074c065805e83a710b43f680d981b2087c216888d08a217f4762815d0b4210b417841b192d20cd458740d98b6610b406c849105a602c4094888c81b310b430680d9040e10d409484f3042606c441c81f50dc22e841f6813f03a60cc44c44207885a081a279c0d9085a270a25dc29706822162216c5b3097610b42488fd911dd) (ReplayFast.packedGroup 6 0x824149832f04a6204c1b5443588ca10fc4fd42b38f121e1c3db87c3056500e61a389ad07fe056c3c98115104a24bc01c8140885b1d1c01f4057838a015a1f4c3e91525108e50585e714610fde4b681e904490fb60ed81dd0096006219fc5e1067d0106000815b008221ba1f5c44707690f9617f81e707c7081410643d791ae071a195c0bd165d04f60e1813c85a710c43e8424b897e1f9c40183a2835729c40d58a17040a2ce4101894905a6092c3c0405f80be0caa001c05f00050efe02f843883fb017c0fe41ad80be06b21ddc05f0a290ec602f879a875f017c40043ad80be3c721d5c05f1e350e8e02f85b6871f017c5cb437380be274a1b8c05f17690dae02f8a9086c3017c537434f80be276a197c05f14b10c1e02f8aea85ef017c50a42f180be2b92176c05f1749098602f8b9c84bf017c5d7425380be2aaa122c05f172106ae02f8b490be206ac5a38607048a18620d5c05f04c226dc5a4800104a618240d5852504bd098602f8b4904162b7c59c425380be2d241228a708497017c3a48b48848b1d2402f8b490496094c0d5805f04a609145a4824b0be2090c5a6860904be2b6c0bc86f1011e2cfc26289790a56179441e88471681097e02f8b4d169217c41218afb168a193c41a883d0fea097c2cc8b4684bf017c5a685e10e2e075c5a490090ffe14ac5a08b3f12f2181427e42539672082c4db424b9672081450b42459672083c4a44231846208ce10b8201150508c65138227841627c2109c5f11db602a2065c70301950846425887c829f1bfc0a742078c0e172a0fcc1f913ea02544fe41f98122024c559418b80be206a07dc18b01f507be02f8aec82eb05d43c787c70759031619380c483d718440e441e780be28f20dbc7cf08a506c60d88a3b040a2a920d8c1b1036e017c1eb41b7836208142cc8aa10bd63fbc2a085a3151506c602f8a3d031b06342cc8a36831b066c2a085a3145503ce2f6851c81c715047f740d99542081451b40c180be1f3c21c40a981b2000443780a915b61a742bb40a9800221bc07985f1201202a40c68607034601ac0ef80e30d6606c444780c1128906c60f181b1036e083c53b8aa1155a29c41f28b5a836f25d448c89351292177c22d83ed07ed068e2dc83b281c703cc000886f0be206dc06cc0a901e6000443785f109aa4022060c20f016f038c53686df14e502a6079800110de181c06086b301b202dc05481a3041e069e2d68aa0834703cc000886f0c0e030435980b7000221bc05481e28183000443780f3016e030206cc00110de03cc05b818d0c0e02a435c806b128a036435985ad12d1036624f86b712da3a841888d24816f068c07980b700d6000443786070b963f8466f818d0be240240d386b903b203640c281c11e760cbc0e940d981e602dc035800110de181c2e585f1074a105c06d81cf01b21002071c6e1117d036623683b30e0618fa05bc00110de03cc05b86070b961a5c000886f016e035406c8185039e038c20041e38b5a2df20d8c5ad0361038e000886f01e602dc06a80d9030a063430385cb01521ae4035846b0e060d4c071902911bd02de079800110de17c48048545016e068e07985f1000221bc269900882ef1c0c20040e384920c1c2b981770ac2053205bc0f3016e000443780c18be206da05bc18d01e6000443786070be21864804806b0d6e02dc0c381a70d72030466f822f01c604fc0e08415083221f40f380e512f2074c37b8731064220cc12983230346083c1f68a7708ae0d5c22c83ae83472e240d1881d1261074e0e981e283cf1ae435b894512da27420d3c4cd04bd03060ec800110de01ac07985f1201202dc7b6858b135d02de079800110de17c406a9009039e02dc117841901821002071c6b90ae60d3c0d380e30e1e03ee68280eb1b19030638180c1057a234a05bc1cf039201ac0f780b7010603ec20041a78d721adc4a2896d1cfd03ee0ec800110de063407986070be218640e481a702ba1ae40e7806b08d60eec1248353062e15cc2b0814d01f61c2c74141e384623a3c3868eb283a71b7438482310e263a420dbc545201106360d580f383121d340db818d01e506de000886f01e61a5446240a982ba132412f80a90f6105de0db8240815307247c280a910f903ce079818881b317ec429801901b207e2079c0f30e9904a60c388a081e7017c5c780f3038a215c094817703a62d944ae820f1511074e2a484b8834f1cd43818880825300044378b8f02a2215c78180f3038a12a442981eb084503ce035824b01e60d4c10681d3034e37d4107812883a7017c4a38213126506de73b84cb1a09069e02f82ec831b19e4347418980be069a094c05f0e0903ce02f880f166e0fc4568406b80ca0004437844d00d60a5c23281290ace22bc3c180a710fa12ec058c60b06e101ae058800110de01ac2f89009031a03cc2a2414d829a2ba43708ac4829b1b7c3718ac681e70004254886e81ab05440c081c880d7017c0a680650162000443782290d52119c38181890d721ca406a806b0902069a035c44d03b221fc035800f104d0356000886f0e06019423380b1089a0764254882701aa151c11281b71b1a03cc73941b7820e03c46ca418980be1aa435c87290311062e08080f1199d053602f80650162000443782290d521ae43948189095205340a8801901b6121a0c4c05f093e)))) (q (q (q (ReplayFast.packedGroup 6 0x960fe8217044d0016012837b06860d1c0028033941e29941028b1a800b00141a381a70066088c012837b068e069c0198005015e0c0a019c447004a03642a08005035e0d0c303900900e21ffc2e285ef035a061411a88ed04b60744019842905961fec40b85930e8500ce22384a7048e0b74019839484b707042c984a704b6107414c82478326091c19e4299888e0b74019839a84b7111c171874305ba109477141ada012171403884470c3a3bb410884a90e6a21da0d3c0d9004a15041bd8347034e10040d681b1030e078e3818210835b0d1c00280d9004a0dec0d3840107b606ac2a0832316fa289c5418461035a3ba43b485991fde20d42088355170216fc38187b9059d069e012837b000a06bc12d40d9800a0d1c06c81e316cd0366012837b000a03640d385ad1455069e10281a684b707440e781fb826605a2057c0d9040a16645524025868e000c0bd83e4800b00140af800302ba0d1c01281b11702182403485a316cd0096002802502be0d1c12d4025800a057c00185eb02ba05540d783430646073c05781b12016153c27b887d030a061c29f854105323c8434b80250c3e07ec0af84b10f9e13d20fdc36f05ba113c13c81ab15e2235432040af800a057c1a18347015d06b63e78b88815f000c2f58fef0a82044c34b8b6703562b4c58d8b7515063e641f880c71b1d001600285eb0bee0aea002c00501c607ec15d4005815e17d42f58004815f03041e3800580060d942ad81af06860d1c0e881c907f61a5c3a681ad0f76348c6e18005071213740f74005854213b405780051acd0f1e30487ff0af606bc0e4854f04550eae0d8888e8733170c7bf421182de40220d7c1af02363fbc036811b022a043c0d7861d0c120844709436b840a0c0a108c5c104fa142c2e1816f04221d0a0d7c1af05770d1c1f240a38532028c04684e90d61086621e82790bca1c5c1d784f112ae0a5404b883f04320aea1adc1b30e2e0efc13c89ad02b605ec04783af09e20a54403843b0575026e03381170222026c46b4303944e0ae451d424384020dac121835b060608240a3820b040201645138b211701090e1ad83030412051c10582010732090c3c081e6848708041ad820b06060e641218adf06e1090e0b0820106b6082c18183990412051c21f856d048617c41b1424384f23c3c121808f105a0efc0d981ef043e097c1d784f10bca0a5419286668733289c1068b810be220b21adc3030416080413c8399144e08345c08161089208bc5be808f0e8a082c1048147041a0804513837b15fe17c45c4842f100e20f43fa83ab0a5615041ad84fe87574024106439984021d241b5438f8c5a0f1a1b5c1e706cf05841b1c5af04bd0c0e1048147041608041b1859b06050d8e0b081e7144e0164319430384be2df456f8a3684f30c0c13c81fd04c208840a3426184c20d8c2a0836686c709841b1819b17310d9e13c81fd0b6a2e2a1b1c2790b5e07f213cc26104f206ac5d489a304c209e43da81aa84f309e454942e58362077c15c427986060814107814704f20ae45cd4279860611bc4d182610be2181c30c83ab06060d8c5ab83dd08de268c130820f028e0dec585845b03ae1b8413c82e515c10d8e1308303041e051c23789a306f6116c2ec8b9915c217844f08740860709845b6830304c22db45498203163e051a181cadf1461069e0d38a8a8573169415c818d13310ae618182ff06060d8c2f5836710ae05e43d1816115b62a645568fef1526296c0d5808f0a560ae21b3c30313e10d8e1b185a507310d8e2288199040a0632181c5a5031b05cc0c681730be23fbc2a087d886032ea400b81fc82e7180c0eb81e7069e0efc239871708620be476d8dcd02e61754130825f07e6138c17642f9877e11bc3a681ab047a094e2cc825e847b0efc239843108b6075c0bc87a302ba2b6c13083af0d6e13c46e4808f100e103c41e841106ce1e5a112c6090ffd06ce1df8472828f2464112830304a60c044778225060606cc0eb836312de180c1b5823d12ea0e3c2f685eb12c225a40a3854d0a4e0f2c49a87c90882159c0f8892b127a253c7df82f8847b08f4181438f86d62b24112436b86061d241124363844a0c0c3038537044a0c0c3a481b3044a17ac181830111de1e144ba89690bda258429389350882051c0f8892b0812253a181c30111de06cc1b280a91f550c06112820b12b20804129cadf120108f60158224836706ac0d9823d12b106ce11281ab08de06cc7d58ba911dd08f611287b511de18243a485af0a4a25a20d9c20b1231062628286011685042608481b28253087c1a08253060207bc278823d1eee06241a2834106460d3c1d881ab08e6192c130836304d208741a280010bf621bc7e08151060604a21b1c47307be087411485fb04be3f04197c13f055908f67bb834506820d3c11e83af1b9a087211ec23d031200fc23f8f77069e0cbc1a28341043a05846e689ad157a056c38088bd20321fac38d90530dd20682180c42d04a508ee0ed823b060209c2129c253043d0cbe1b18c3e83130d140c442b78bd2202211ec345047a06262408188847b0d0411e824884a70d14112423d868a089421a834506820c8c129821d047a13c4047847302c2192c15b8dcd1fb50ade21d83af071e0adc2f0899e84a710d41a2834108ca0c8c10e81d9135a25ac78881fd06fa) (ReplayFast.packedGroup 6 0x13401c83db000e09a40d582e5041a017c4de832b05fd017e0038269035606cc370843706ae08fc3df87c702c900b610f86bb0072001c134802d0dee1cc405381ab07fe07bc02f8255048e098a053c365000600e4003826903de100417a8f7509e100b6053800704d2087c01c83bf0e9a07bc12a81b307fe06ac3708481009a1cdc39c8425005a1bbc0648e4b1cba0a0c1278dee814f087c01c83db000e09a417f80f50c160bb41b880c7014e2cbc10683ff035503d639f8467043e0134003826903de017c12a82471c9902fe10680a705fd0136003857e8083213c1f2403981f202fc10f812901ea0bf401c81470082083417f846d000608140f381d902b611244d681c7014201341da4129808203e401c8147000604544d683e481eb010407c8039028e07bc1f2800500060efc00b89ad075e1adc497819d028102fe00382690082083422b8039028e03e400182ff03ae02fc0f38449002e0d6a05fc04107c5029e10282b8808303e401c81470006001c1a280410f5620941b8815f04a5010617f81d7000e09a407c81290072051c0f7825500060f9c233800509e20a5422e843f068a06cc21d8717077e0c8c627875506aa1c040f38219053e0104305867104be0e3c36f864f1cae20d47ac87b90f8e394c38580f4808303e401c8147000610fc002800704d204a40f78255064606cc38b82ff09e210ec14a83e70eaa0d541324039808204ec01f80f9025211cc0b88279171a13c4003826903de0f9c12a82e108f21c5c07082ff043a075c05f80010072056c4d6886f07262094053887d113e07346c2417181f2010409d812908e6038438b82ff043a075c6e68038808300fc0708747008103e60b880f901c205d609d80418082096a07cc14701f205c41f240f981f206ac0b8820d0332077c3658371031a0bfa07cc171041a06cc2188717000e09a422b835707ba062c0f380ab09e203e441a883b10821f0c3ad8291091e087c23682ff03ae414414982a302ea1b7437283710992097a055c1b3000e09a405587a3089a07cc197825e8317077c1f24171800e09a42338a5f150211cc0f3843d02e2051c1138ef703560d5c77486e110761f0c11f417188ce2a04070821c82cb267417f40f98366201c3ab826102f2097a020cb07031500e60d58437000e09a4114806b04be05942784007808206ac01c81471fb6087403584f10866096c0b88463150204a414a822904be1b8c17f8461017e0b84191800110de075c06d82c9076619fc1aa86bb181e001a020c039028e3f6c0b88041043900e617f81b30072079c0b8823908c6089c27880f9043e1184100834f04e206ac0018483082e0b2413d837104f2166412f82af0b460912138c03903ce08041a7823902e2118c1138359087e18f4132c37104a6057c1cb403982e208e4231822701f20efc4748a81075e1adc0f7800300720d9c1a74239877e08343a682ff041608140c682388487080412188e903cd096e12d8146849710b40a34171849608341fe834f07f211ac17f8fdb028e02940d98003043e08040f388e91e3e0eb40b887a306c5092e125814704ca08841a742658496051c23783fb04b702a40c5424b85fe0efc237824b042e0d3c3a683a706e20be40d8424b85fe0fec105834e84730e9c1b8417183de13c41d883250e2104f6033813c82871b8c51c40a5868a03e4232891f014a0b4456f87490e061d4c18686090a1e122420c861b07860f1435b81fd062e050c52782990402377c0b88a0282871d4c3a4814302223f5a0c7c6e1090904260d6806d0212049207cc0f908ca0d1478f850f049503e60528703068a1cc407c83c307fa11f418d827101a6079c474818f0cde07f207cc34508ca02943988553047206cc1688a8109061e2c20c8319079a03e4125c34f04b6079a07cc3b10356079c13280f904bd08e616881ab04720d1423283db090610641258489014a0fc43818731060e154c18c8599079a0bc4290823707ad08e616883ba814b2d0c1df80a508e5050e1638339047215bc13582b0814b050c05283fd04e30d3c12dc20105fd050e5a180a50e320f6c16881e70356059c47482490dc210dc1d884f1075e1adc13c8f8d1c72179441e86b910121edc4318411130502961a2846915021224052874903cd02961a289bb088a1224052874908e502960a18345014a26ec20c851f017a11a420b83d302da10ac244878b05a21d2417f86e11dd220d441d878f0f86096c206823e84b707fc2ff8f66847f07bc1d885aa82870b440d540a5868a12241a2846915020b444dd841708820f441e983150492096c052874904e21bd40f7834d069e0a8411f83ef1b4e050c0f342a186c2080417b4271878209c446b811c84b71d2412d429984f22adc3568af084b707bc1a282d108d226ec20b83d1062a110422283af0d6e0f4c12d905b03c1096e12483af125a0a8414c854300da096a150ce691d1a0a0c70642998532033c13f8e6a8533061c12dc3f503f9092e234879c848f00141a5409588660acc0f6409381260254505423985d23932119c565049508b6223814907720b52113c0051df106b60368541024d043657182cd149d00160d68003088e00141a3810d03fa088e106821784160bfa0d7c4251f4103ce29f80f2835b0dec0028347044a00920d3c5c1045903662358238804b07f40128233144d)) (q (ReplayFast.packedGroup 6 0x16943ec8599007a0dcc0fe84990d06135419d401b80061f642c0801b03e6135c0f38cd8803716040f787d90b4a07f429d800909da16642c0801b1b9e135c2678cd91bee00d4011818b0fe61d9c02e80ef164a35ca00dc7d90b4a07f42c0801b1c021c4c6fa83c50321006e33b853b0da2195c00d87a509ca2d2c82c82ee83e716040f7c5870e5e373a0ceccd90b4a1f642cc85811bf61c2c38787151c0638046fa90ad1bc2158401b803d03fa269c0f184991bed037684d8560807b07bc6e786831bf616043878e050e2a38043988df51e7e42b46ff839f07f6378433681ab0ede00f42b08dfd04ba191406e8819033907be34185811bf61c3c38a8e011eaa37d20f3c1e710b637da0f3cf691b9e00d433c81990622008c2698f5900123804081817d0fe61d9c02e41e38046192412881fd0ebe13b478a817a83bf245c08f41d7963e000a0eac5f10002100c43741cd955a081451f41c3887a10ec50541ab800601040d1c5050b723f5a0b7c041000621d40018041163e010400187490ed6000a0abc16f080502863048002808302840ab804113e2083c51341118222277a020c041028d055e0508041028e086c0ad40138026086c0ab417982ae083c4f4411191e6083c4fc40af839a2812020c0a1008206c403681d48083010400181c30802068c0f1404180ce01b400181c3008201c446b80af00da06ca057c609022e04447fa850b057a212c3a1404180da000c05080410c121bc40d5836b0fb205e45bc404180da000c34b87cf008202840e2811b022e0c0c0e68a87015e07563ec8b80815f0814057877b071208b20e6cf9b040a126a0e3c44705b506ce2858210809b170c02641ab8fb205e454e40418006089402040e7844a000a020c0a10082051c06bc20f02b50106001863900063bac050814701ce070c0e280410fb221ba020c6970936035c02081ab02f227b20d5c21b02f229fa073c00301ce21bc31c87d881cf000c2f680e7201104f653e821b13d502860018213038a17c4762841719be045c05081a70279048e0028122833b12dc346418f896e0e8a0c6c4b72155062e25b849282f712dc7cb41798b5a09020bac4c70481031e79c80c682e71aac1fb40cb8c16032a0b8c0e1042505b631d8214829f182c0a7416781ea112a0b2ce13025a0412020c5eb0c0e1a2c2a789210d0601042bc40c383ea030a0b0c34b000a0d420adca2704062a0a0abca7b0406287a0a5cef7087e057c1ff841d072d05160ab85d281cb1adc14c80e4812317b4001408f811e02420a0c1d116c207f209fc8cf095904de09b813900a30724028413b8b9e17342c7858b07b104a628684eb01120472091c235118504866b684b082130efc3a5867c820b12e4270824081f3090434b84b881eb17bc00140a3808a142c7098d7f0c0e03d4223807300ea048c3ff80710032026c47680a30b9a0b6c1b6872303a503d683f862d049d031e7fd9095062d03162da8240805700ac00140bf92a2000a055c7490005029e56f8002812b1f3c001409381263ad43858ec281271c3c3848eb6812323dc0498a10811f0c2c12b4065812628b40488b0880bf12bc007801108e1014639281fc809b172430c404386f60192020ced10cc604142b584e5094100fe07f8481106100e60b481c8805b063c0d5401d809609dc03140178a820422005c46d091a0e0414b8005062e052c18e84470146014400583ea800f38d41478ce68007007400184730366092a001c017000e09a417f801d00060d3c1f0814504be3f6c100814703ce23a422185f71d8a09e409f8822803b08340018217069d005e001834f044606ac00b814700060d3c12182fe802f3f6c001c003028e00fc01c801707fe12040d581ef003a11cc370802d00d608a412484f107621ae4021402d8006087200ec0170006092a00bc00302ea051a001c00704d200740d58357000606cc00b81e7087a0754016804d0e2e010417f846d08be0c64149905105f5010610f801d035606cc00b81e71dd220d43e3818b003a06ac016800704d207bc1d086f70df22b741b8401d80720ffc1f2801783660efc01c83db008206ac1ff817b02c2005c4d681ef041a13c412f83af011e0484198801c808300b402681b30e2e0efc003826906ca0d5c21b80030082097c11487a303ee05e456d820d05fe13c420a8419075e023c22b81d70632031410f404180720f6c02f80ab0081017e02f821f00720f6c055820d000e09a422e81b30bc20ad4278405f83be00b41df8199103e0bfc020820d0e9a05cc4178370808306cc37285e1086e001c134835706ca0efc01c83db11d20ec41d78808805b06cc01c83db000e09a4016804103560d5c053820d00be079c474822902ce09e412f84f107620cfa02fc039014e08340d9804103561b8421b800704d20d5c001802d00be0bfc22f81d70d9211b40268717077e0f6c2f480bf0ada159c20c84f107620c5c15b841301a60ebc15282a9012a0dd409f825f0db612c205fc1b3008206ac21b800704d20d5c001802d00be0bfc176860508be075c236860b009a1c5c01c83db0e621da4774825f106a409c3c7905102da07fc149879e814f11bc1f283bf08de1d3402081ab005a0bfc0d9803907b6001c134881f047a13c412f88c1055a1fc4130404180be00e41ff804080bf00e41b8805f07fe02fa02fc371005a) (ReplayFast.packedGroup 6 0xc2f8800f00060d247f7400f811a000c2ec80e3000617c40ec81d7093e041408c8113205208bc0b08417082a10641908ff50f5e003c303813b13210236001810f022a046c033822f02a20e6400c84190119050602081fd0282019c08d8115021e000c00281a70732050c46b827705e5050e1fd8359011a128c20f8419072e06fc1e7414183fa01041fd81cf030e3fec1fd8003039e061c0a08541045505061fd8003039e060c0a0827702fe075c30e816108d20e0414e85131ea501060a7800300820c0404b41018f5e1b043a1409783ae100203fc161080211b47b3806989523da40e484c100a90106191814f07b6000c08080410a8240242ea85ef02c601a40e682d308ae140a034c1010082000c2a090090bde058c00285d50c0e01a40eb8b890e2e070c38f8835107a20fc3fa875904f2289c57f809704f22df45138b751506157c0f6404180061f3c080814f03fa01fc02040f982862862020c00303ae402c02080f880ff075c00180050d6e044c08d81010c0e07f40b086970afe058c0ba84b300fe02bc0b5861508da05142a7849e828b09f420383210832109c14e81448203053c0fe818f012a1994002816f0d6e046c34b810102e905be0b7819101f3127c07c41918336000a0c7c00303fa00142a0806d02fa000c2a0806d1faa11520c5cfef000505f631684b5212a077a0bdc745000505d60ba8d170256347a0bac31103523a6a0b1c005020105460a88cde829f07f40a7816300da019c257417186ee2b3a0b5c6b705323ac20b1c1fd039e053c0a08133009e065a0adc00301c717c40714101820205660b183e8829f000c0fe81d702c2056c0ac85410236073c0c2814f096105660eb81610006402c059815900060e64087811500da128c43e81b282b7075c0fe816100060c04038815b021e045408d88d70732128a0adc07103ae05840018607039e05040c2827707020a740ad85410232128c2e6804d0afe09f4236832082b7075c0b080030282073c0c28277053a077403883811daa001430e857f08da1e9419081e506fa1adc39881d320ae056c45a892f154204040b1c2050845056e35b829903c105660e781fb0281041e06280e88203075c00280fd95fe10bc13c40f18c76065414d40e983fa000c2f68ad9000607f47f68225028d01ce20a86bc80d72b3436f8ad480bb348c0958d1a808f27e41018a488063000c004817100690026070810101e200c402e8009008e01ac0d584da808f002408380fd01e204040238cb11a6606ac26f8fe71a5d011e0708003020203c4083803100120c8c0ad80e88013000c02e8047020e03f4080832301c2036c7828faf1e7639e42328ef7123e1e0c124815900e606ac24481cb032e081c35b8163001235646af827f0531058e30380e109be14d430a85d31ade163435c81d280e70c8c0e8807301fe072465984d9092e1dcc65a8cc10afa09ac0a6415980ba011c0708e79006203f40808eeb0d2e035c65e405d81c2000c018805d0646036c7d784651dee1f940b440738006038419180ff197a14ec06d8465123e3bdc19187830d6e092450e8cb305060a6202ec05d0062041c07e80f10202000c19180e100e605640adc003064606ac6a04159996203a6664853b0ea602ea039c0f102020384039806b8d2e035c665405d8062000c00880dd0f6a05a2018c0f10202000c19180e103b208a42218517062607542f88ba90002054403580b30e9600b4303805d0d72119424181ab0382333c3e283a50efe0c3c43682070a2233dc69480310d2e34640748d20827b34c40958d34826b22f40e941099f5e05a206ec7e500050006000886e81af126c0b582031409008e042802280df14447e74061827a083c1018a2080bb017457b833315850176194832d156d015e02b833706662bfa02bcab7066a2b4a01ac0d702b6086c4f840238a0e13aa00fc05719b2006c0d48175062237ec0048df70cf2400a00dc01f00ae33640dc801a803f015c66c8035006e373c6f0801f1bea125c6fd870b00dd007e02b8cd9006e378434380351b9e1c4c3868e011eba380a00dc003003e37ec030801b00ae19e426784d31bee002406e81fd0046084443790950249008e02b8cd900460184701870d1bea006c0e08da50aca040c0c78f6500b9037600f8dfb099e134c33c85ed205a0e6428d40cf8a76000a030c01f1bf6006c02b8cd9099e37dc0308e0102fa158c052c7ef100a063a030c01f0d9a37ea00fc0570d121c543858df51c0603743878e010e16380c38a8df505b2373c702801b00ae3364067801f099a37dc0118649031609446d2875f07163c543b784c302f637f42ad84ed09f61ae469e80030a8207a405487ad02d1007e3878e010e16380c38a8df50da21a2400d805719b204147dc86631b4a007c0308763100a063c2ad80a4819f1c2c701870f1c021b4402b8cd903fa078c6fb84cd0cc61264052c0030f4a1bb2037cf691c05015e06784d1019e135c6fd870f1c0238143858e030e2a37d400d8df705b2373c0c58da507161dbc0d58045070a015c037810908ee10147fb86b9014a18bc0ac81a502c607f449181348317067c11940ef840e000a067d07f0cf21a0c6fd870b1c0500f6250862d20fd006e2c087d90b4a006c6fd819d0e161c547018df5007a06ac0fe853b0582033a01ec581003637ec3858e03033a))) (q (q (ReplayFast.packedGroup 6 0x6a40a28013016616040cc80a90556006c0318037003e010c0178563014a063201bc06d00a900b60a8818301ea1a5c0d4814509ae19e40b580130166011c19186911eb2190c035802d0036018c14c81bd1a4a398401b8dc4805b0c8c00b812f0059011e0c180f50d2e135c267867902d6004c0598053000a05841a9800502223ea410d804680a73d640cc806b1a0a39fc7398e6f0206014a02ac057050209ac67a4037806e016a01ec0650dc6023a009c18301ea0244076818302d601547a48145020a07140df81e1214a070c0a88105007a060c04880b300c2004c744406182a2041401e81468027004c298806080ab01540a2816b03060244375405580aa06ac0e58183012203d4076859303a501560c1809101ea05ac0e481d1030e01540c9865f0b2601a40a2816b0dd63b8c455869e80d3060c04880f50d6e197c0b5851903260514200848108820eda02ac183012203d40768104803707040a884a9030603d42e281e10352054c1c387350036015447686b6807706b40408124803707040a881a7095209dc03c83fb0afe054c1ff818301ea17140f081a9038a02c439a807f00aa01a447680870106049407f857312da340c73e8e49003639c46c5826f007500c626981448043003c1bf8161012a02bc03d80af00d639dc7598ddb1cba3484018802080d701ac0a582a70dbe0814550407b9c661c2471a40078ac22ae403e8709000d017e0a8803d030a073c08f800f0c22049c0db402982a200f40868ff5005212c406a868306d205f420a869e805304c40a8803d001e001425886350182017c0c0858b0132025c05f81210052047405c802303ba07b2014c07b005202240f64121800a15d4068807b141207b204cc585009e04840cf840103a5025e00288b080bf013404b81ce8097061408f81410c21010602681750382001442788e307fe3bb41c181530716059c334806d1d8e048c213816d000a12ac022891700820e42008c141009a047c0e7804b027a05d40cc8005095e12b41c6862d0d8600440e68917008202840804011895a18b43618635095e0044002838d02d212540ec812902de017c095872d01310506026811f039e00140ae815f026a12bc1c689170372100209ec49f0cca057c09ac0bf024f02ac200404b809a00140928127020a012c0408237093d04360b5849f0209026614c8005091501b60ac80fc80cf2184102819b0662282a026c0a1007b06ac0368067000a06ec01e81350132045c79e902920fe15d4026862d018218842508149021a2b4c5618ab7027a0c9c323413580da35fc002814101ea058c0d5839d0d0604d20cdc205050e27da0a5ca51040a281a01ec06d007a058c0d58697036641fc2858134807b01b400281ab0d2e06cc0dd80670132045c01e84af20fe142c02686370c5a03040a48135036600140cd814b0ddd026e04a86b68007026c001404d809a000a0f6c9a9000507560ea800282af055c00141e99c52000a0d1c1a30005079e56c800283cb084c00141e385ce000a059c0b30005005e00b800283c3084400141df8f0a000a0e6c3010005069e0d38002835b06b400141898312000a0e1cfd7000506ee3ff800281e703cc00141b98d7e000a0dbcd27000506ce3eb80028353172c00141a58a4a000a0cfcb43000506765aa8002833717e400141959242000a04fc09f0005063e2e3800283074024001417f8f6a000a0bec22f000505e6186800280b30164001416f86f6000a0b5d00b0005058e378800282b7141400141518c0e000a0a7c74b0005051630e80028287186400141418c2e000a09dc615000504ae3098002825317c4001411f839606ac0e4411b835204ac67e40c181821fea08cc6a10251043e2588045800a01141ae40a9821e007c0548bc0821f0f24145827281db1fec81640a984da0a14675405799c609d46f540439c8a09bc67e4013802605e2016c057028d003e0018187021e061c0e481cf07f60ff400780a90c4e184408c400f8c4e181c3ff802d093e003a016c187021d003e0c386970c0e1ffc002800f039e07241fd83fd20520464308804b0086092408e80ed03761adc0ba8299005a01f208ccff5076504560d483111d3d044e4a280b70dbe224a087c1ab07a9003e31380030c7a003c35c40a38146007c696872105120ea46a940a3851e09d41408d3b1a560ea46a1409b8e9216f202fc05f0c6e12b203ac53f000501c62a08002809b41fc3168e13022e0114002824d049e01d40518071009a026a085c005024d038e01a81468083105431240058082056c00240c5800615040624005800a034e0eb82308083031400240399e061ada00acad30416293a007c745074d0016001822503ae000c0fe80410282003c00285410236044c0b0801520521b043d7822b1de900560c381c908d240a431381690c220d7c27784b0800b003c001800501a6045405c801501c6061c805803881c7034c00780050172020c48b810b01c611a481b8ffb0641038e0eb816081a7075c0b080030732003c0eb800501a6047c0d581b701c5034e069800f000a043c1848105023212941d9817c823314841c040e388d2047c251823b11ad034e007808d01a6001448b81150006187434b90570816061c1d987310421034e0eb808d02c21a5c036811f01a20c2406983b30816196400c8521094902361a48002801f) (ReplayFast.packedGroup 6 0x4c00a80cb1ff60eac0d8800a802b0004003818b0122004c20080168027003c00281ad009a001c0928003020a0024012803b017223c40c985190039002600381908007000c0048007002e00040f0801b02ed002600380170002000c0c3801b0801000e0268007000a2c9409240018386006400a80090026013400081ab0156056c01581e702fe000c4cb877d0122110402680bb0d6e092401081a103f2007a010c03707d10066009804d028d005600981ab0059004e0558009002612241fe846702f2062420c80c6802700640028013090205140218544802700240028001002a05140ce84cd0032004c019819f07fe002479280a1034a1842009c3fd07fe002400981c1009e3da425a8197027207a46b68092803300540048ffb03a2073c099804f1ed2065c23183d1082e07c200ac0090902073c02784b51ed20744099814f1ff6065c009860f09ea074a009c19f002a004c0e180070d2e033c00c83fd039e0f343fc800900021e2c162802101da1dd401c80bb125e02ac013818f029a35a200ac0091029004e0e1867720050026011869700460024269816a8013075c0118041014e002424080308013008c023804107fe0ff402480ef002a202c0ef815100120534009815b08ce05e406480730849004e0098fcf053200fa004c023008e01041ff83fd00921dd440580ef03be011415580bd00263f3c4a2803d0146002465b40498cf6125c0f59052808b202c022807302f1011604e82ab0226030a020c0a70046011c0e781d1030205fc0b4403f804e35a201cc1730846080c1f440238346008c02581c28047010c01c83ff07b6077c0a880e100a60114020814502c6008c01f86b9016a39e407d404183be00e41ff804107fa00240298045009239dc68084f501d61b9c6c440498082029c02840458dba010c029855700720ff41ff804103be011423e847700aa012405b405582a206540aa85710382022c3e2404581c2075405f804480a700e41ff81df0902029c05f8053008b02dc101804480a7077c01c83ff090202fc35c8145014e038402080531a4203dc0758d6500de365a029c039014e0104240814500a3133406b404180820414025c007028d01060258041039200e40ef83fd00860ffc09a8727020a001c2bf80a700a2120423d847503c6055c4c7842900a6015416182bf01e219a418f40558176092403e80e480a7001c8384051820a001c020803907fa029c02581c903be0ffc09a8727021203ea025c03907fa0ffc09a8105000e077c05b89450093080c053804581f21b8418240418b26067a01cc1cf03a204cc06e80ab014e25da019c0510356072a00bc005002e003a014c5af154100960038129015a060c012402783f21a6a012c8972129008e059800080431dcc7ac83ff00a500660d7815a802b40b43fd8d6d013d004e00981b901b5004e009844103ae11941f68341052e012400a8d490eed005614b834108ca22646a482ea8027004c1bc87828027110406d8005000e1a4c3b8810b0112021c16d801301821a42009c0cd01e5003e00780e7000e064424f4011800e062a007c697000e0044082400d828a001e006800700e2043a006c08d00e20034170810700ea03043168059000e01c40028199009a0e34255811d0052073406f84a1010e05d402d81c700ce025407e400d80ea023402c800700e200140108199071a12ac01481cd006601d431a8007000a013408e889100e20e34255800d0052054431680d104ee01442c581ed017e12740074011809a041a003c071000e0544096800702560042003c00700e21a5c09d80118026045c038800f822a0172003c007004618d43178075000a045c08c8085002601c450484ad009e0af40288efb02ea005400881fd001e050400c401180b20254008401580e2045c0029029039e0a3407480590029008606280e8800f0234003401180ea01540b78230800f004407480070026045c03a807102ea050c02c802502f6008200cc04100be00a2008c0070032045c03a8071028604dc0138039008a12b411587af0c5a18d406c8010808b01c4009811700ea162c0078051039e0104200403980e2004c08b8075026e173c01c854f0b1601440e7804108ee017c1334039822e01d409b80710ab212bc11582290022096448b40278aa2155409f400780e201d40038142803300142e980270d56174c0a1842703b6106c0ec842103ba045c03a8071000a006405c82d70156013c08080cb004a238c025402182de0152009c07100ea001416f862f004618b43158f45093e12c43328151017e153c0f681d90836109c16b8916801701f40b840078d2e004c010800b000e01dc08240138042002c2a2801302c900860608007000a0e72005c007032223e2003c12b0d561a5c01c80570332151400280c1004e046481484b1095a07b402780450a9e162402f81cf036a1bac0e683ff000e245c005802080b7046c73683111a01015e2a2803902561aac00280c10232009c0f684ad0b1212c42c588a500a224940b7809a8073151408b804d0072034c0fe403982de00e202ac3e9041603f2029ced51179011e26f81c2808702440f3403792da080c211402f814e0792016c0ab0911007e6ad87151acd006e33c83bd0c7a1a5c254867920a61a5c26b84cf0cf202cc01686911eb2190c00d800501c5006e0a8818301ea)) (q (ReplayFast.packedGroup 2 0xa4000c00f001a03a400080068007000c074400f814e000c0074007806a001a007cfed000d003610480068017088400340098436001a001c003005d001e0a38003801a02ac00180e9046204a40084005800203a2001c04d000e0014092800f035a000c0828009004a00ec0d38001012a062c048819311e2) (ReplayFast.packedGroup 1 0x2001454180070006000400489f0800b0014003c00701ba00040058a82800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28138 : (runProg 6 (evenMask 217) (s28138,get4 s28138 0) p28138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h56 h60 h64 h66 h79 h80 h84 h99 h103 h108 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s28138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z778 16),(R Z5081 u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6126,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2386 45),Z7509,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4158 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1001,(R Z5263 u79 79),Z1001,Z1001⟩,⟨Z1650,Z6546,Z1650,Z1650⟩,⟨(R u113 Z2614 113),Z7680,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4764 u56 56) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1179,Z5462,Z1179,Z1179⟩,⟨Z1948,Z6823,Z1948,Z1948⟩,(R u127 Z3043 127)⟩,⟨⟨Z542,Z4914,Z542,Z542⟩,⟨Z1344,(R (R Z5739 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2189,(R Z7094 u64 64),Z2189,Z2189⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 Z794 16),(R Z5140 u103 103),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1491 93),Z6222,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R Z7530 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z275,(R Z4286 u84 84),Z275,Z275⟩,⟨Z1095,(R (R (R Z5294 u56 56) u79 79) u120 120),Z1095,Z1095⟩,⟨(R (R Z1761 u66 66) u97 97),Z6683,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2713 113),Z7760,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z402,(R Z4788 u84 84),Z402,Z402⟩,⟨Z1200,(R (R Z5555 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1974,Z6871,Z1974,Z1974⟩,Z3183⟩,⟨⟨(R u16 Z570 16),(R Z4941 u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1362,(R (R Z5812 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u44 Z2249 44),Z7174,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z904,(R (R Z5193 u79 79) u84 84),Z904,Z904⟩,⟨(R u93 Z1528 93),Z6378,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7565 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z309,Z4430,Z309,Z309⟩,⟨Z1124,(R Z5335 u84 84),Z1124,Z1124⟩,⟨(R u44 Z1833 44),Z6728,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2810 u56 56),(R Z7848 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z466,Z4827,Z466,Z466⟩,⟨Z1229,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1229,Z1229⟩,⟨Z2074,Z6951,Z2074,Z2074⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z594,Z5007,Z594,Z594⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z7280,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3564⟩⟩,⟨⟨⟨Z165,Z4050,Z165,Z165⟩,⟨Z979,(R Z5228 u79 79),Z979,Z979⟩,⟨(R u29 Z1567 29),Z6450,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),Z7624,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,(R Z4735 u84 84),Z353,Z353⟩,⟨Z1148,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1148,Z1148⟩,⟨(R Z1870 u108 108),Z6800,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u60 Z2959 60)⟩,⟨⟨Z504,(R (R Z4872 u56 56) u120 120),Z504,Z504⟩,⟨(R u93 Z1293 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2147 44),Z7012,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3353⟩,⟨⟨(R u16 Z682 16),(R Z5058 u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1416,Z6038,Z1416,Z1416⟩,⟨(R u45 Z2335 45),Z7489,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u16 Z782 16),Z5097,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6150,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7514,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4182,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1005,(R Z5272 u79 79),Z1005,Z1005⟩,⟨(R Z1657 u80 80),Z6562,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2628,Z7706,Z2628,Z2628⟩⟩,⟨⟨Z380,(R Z4771 u79 79),Z380,Z380⟩,⟨Z1184,Z5474,Z1184,Z1184⟩,⟨Z1956,Z6829,Z1956,Z1956⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z554,(R (R Z4921 u79 79) u84 84),Z554,Z554⟩,⟨Z1348,(R (R Z5748 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u99 Z2229 99),Z7112,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u16 Z798 16),Z5152,(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6274,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2497 49),Z7543,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z282,(R Z4306 u84 84),Z282,Z282⟩,⟨Z1105,(R (R (R Z5303 u56 56) u79 79) u120 120),Z1105,Z1105⟩,⟨(R u99 Z1800 99),(R Z6698 u64 64),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2726 113),Z7808,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,(R Z4794 u84 84),Z406,Z406⟩,⟨Z1204,(R Z5564 u103 103),Z1204,Z1204⟩,⟨Z1987,Z6878,Z1987,Z1987⟩,(R Z3206 u125 125)⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4948 u56 56) u84 84) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1377,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1377,Z1377⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7207,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3982 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z930 u66 66) u84 84),(R (R Z5197 u79 79) u84 84),(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u93 Z1532 93),Z6394,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z7573,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z321,Z4462,Z321,Z321⟩,⟨Z1133,(R Z5353 u84 84),Z1133,Z1133⟩,⟨Z1837,Z6740,Z1837,Z1837⟩,(R u127 Z2831 127)⟩,⟨⟨Z481,(R (R Z4834 u56 56) u120 120),Z481,Z481⟩,⟨(R Z1248 u84 84),(R (R Z5643 u56 56) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6957,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5017 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1401,Z5982,Z1401,Z1401⟩,⟨(R u109 Z2319 109),(R Z7286 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3574⟩⟩,⟨⟨⟨Z174,Z4070,Z174,Z174⟩,⟨Z988,(R Z5235 u79 79),Z988,Z988⟩,⟨(R u93 Z1590 93),Z6474,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2574,Z7638,Z2574,Z2574⟩⟩,⟨⟨Z357,Z4742,Z357,Z357⟩,⟨Z1156,(R Z5401 u84 84),Z1156,Z1156⟩,⟨(R u109 Z1917 109),(R Z6805 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2990⟩,⟨⟨(R Z510 u66 66),(R (R Z4885 u56 56) u120 120),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1321,Z5715,Z1321,Z1321⟩,⟨Z2161,Z7028,Z2161,Z2161⟩,Z3372⟩,⟨⟨(R u16 Z686 16),(R Z5064 u79 79),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u60 Z1423 60),Z6058,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2339 45),Z7495,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 Z786 16),Z5118,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1477 29),Z6162,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7519,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z261,(R Z4210 u79 79),Z261,Z261⟩,⟨Z1009,(R Z5280 u79 79),Z1009,Z1009⟩,⟨Z1723,Z6614,Z1723,Z1723⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7721,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z386,(R Z4775 u79 79),Z386,Z386⟩,⟨Z1191,(R (R Z5495 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1963,Z6836,Z1963,Z1963⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z561 u79 79),(R Z4926 u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1353,(R (R Z5779 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u99 Z2233 99),(R Z7127 u64 64),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3463⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5161 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),Z6350,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),Z7553,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z293,Z4334,Z293,Z293⟩,⟨Z1114,(R Z5316 u84 84),Z1114,Z1114⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6713,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R Z2781 u120 120),(R Z7836 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4802,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1212,(R (R Z5594 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2034,Z6891,Z2034,Z2034⟩,(R u127 Z3242 127)⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4962 u56 56) u120 120),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1383,Z5845,Z1383,Z1383⟩,⟨(R u60 (R u44 Z2259 44) 60),Z7212,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3527⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3994,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z934 u66 66),(R (R Z5206 u79 79) u84 84),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u93 Z1536 93),Z6410,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2531 49),Z7580,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z329,(R (R Z4606 u56 56) u120 120),Z329,Z329⟩,⟨Z1138,(R Z5368 u84 84),Z1138,Z1138⟩,⟨(R u99 Z1848 99),(R Z6747 u64 64),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u113 Z2921 113)⟩,⟨⟨Z486,Z4849,Z486,Z486⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5659 u56 56) u120 120),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z2115 109),Z6974,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3319⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5036,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1408,Z6006,Z1408,Z1408⟩,⟨(R u109 Z2326 109),Z7309,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3585⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4106 u56 56) u120 120),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z993,(R (R (R Z5243 u56 56) u79 79) u120 120),Z993,Z993⟩,⟨(R u16 Z1623 16),Z6494,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2588 49),Z7662,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4751 u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1167,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1167,Z1167⟩,⟨Z1930,Z6810,Z1930,Z1930⟩,(R Z2995 u124 124)⟩,⟨⟨Z519,(R (R Z4894 u56 56) u120 120),Z519,Z519⟩,⟨Z1328,(R Z5726 u103 103),Z1328,Z1328⟩,⟨Z2180,Z7082,Z2180,Z2180⟩,Z3378⟩,⟨⟨Z715,(R (R (R Z5069 u56 56) u79 79) u120 120),Z715,Z715⟩,⟨(R u60 Z1428 60),Z6082,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2359 109),Z7499,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u16 Z790 16),Z5125,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1486 93),Z6182,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7525,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z268,(R Z4258 u84 84),Z268,Z268⟩,⟨(R u93 Z1076 93),(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1749,Z6674,Z1749,Z1749⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7742,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z395,(R (R (R Z4780 u56 56) u79 79) u120 120),Z395,Z395⟩,⟨Z1196,Z5535,Z1196,Z1196⟩,⟨Z1969,Z6845,Z1969,Z1969⟩,Z3158⟩,⟨⟨Z565,(R (R (R Z4933 u56 56) u79 79) u120 120),Z565,Z565⟩,⟨Z1357,(R (R Z5798 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z7162 u64 64),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5176,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),Z6362,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),Z7558,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z298 u66 66),Z4362,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1119,(R Z5329 u84 84),Z1119,Z1119⟩,⟨(R u44 Z1829 44),Z6720,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2786 u120 120),Z7844,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4818 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1222,(R (R Z5604 u56 56) u120 120),Z1222,Z1222⟩,⟨(R Z2056 u56 56),(R Z6900 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4998 u56 56) u120 120),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1390,(R (R Z5864 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u45 Z2299 45),Z7232,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3536⟩⟩,⟨⟨⟨Z161,Z4014,Z161,Z161⟩,⟨Z958,(R Z5217 u79 79),Z958,Z958⟩,⟨(R u29 Z1555 29),Z6434,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),Z7607,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4702,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1144,(R Z5377 u84 84),Z1144,Z1144⟩,⟨Z1856,Z6794,Z1856,Z1856⟩,(R u113 Z2939 113)⟩,⟨⟨Z492,(R (R Z4855 u56 56) u120 120),Z492,Z492⟩,⟨(R u93 Z1281 93),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u97 97),Z6984,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3337⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5043 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1412,Z6022,Z1412,Z1412⟩,⟨(R u45 Z2331 45),Z7315,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3595⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,⟨Z997,(R Z5258 u79 79),Z997,Z997⟩,⟨Z1641,Z6518,Z1641,Z1641⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7676,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z365,Z4757,Z365,Z365⟩,⟨Z1172,Z5434,Z1172,Z1172⟩,⟨Z1940,(R Z6817 u64 64),Z1940,Z1940⟩,(R u60 Z3009 60)⟩,⟨⟨Z534,Z4906,Z534,Z534⟩,⟨Z1335,Z5732,Z1335,Z1335⟩,⟨(R Z2184 u108 108),Z7089,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3385⟩,⟨⟨(R Z721 u80 80),(R Z5077 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1440,(R Z6098 u64 64),Z1440,Z1440⟩,⟨(R u109 Z2363 109),Z7504,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z779 16),(R Z5082 u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1462 u124 124),Z6130,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2395 45),Z7510,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z226 65),Z4162,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1002,(R (R (R Z5264 u56 56) u79 79) u120 120),Z1002,Z1002⟩,⟨(R Z1653 u80 80),Z6550,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7685,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4768 u79 79) u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1180,Z5464,Z1180,Z1180⟩,⟨Z1949,Z6824,Z1949,Z1949⟩,(R u127 Z3044 127)⟩,⟨⟨Z546,Z4916,Z546,Z546⟩,⟨Z1345,Z5741,Z1345,Z1345⟩,⟨(R u44 Z2193 44),Z7095,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 Z795 16),Z5141,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1493 93),Z6246,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),Z7540,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z276,(R Z4290 u84 84),Z276,Z276⟩,⟨Z1096,(R Z5296 u79 79),Z1096,Z1096⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6686 u64 64),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2714 113),Z7761,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4790 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1201,(R Z5559 u103 103),Z1201,Z1201⟩,⟨Z1975,(R Z6873 u64 64),Z1975,Z1975⟩,Z3195⟩,⟨⟨(R u16 Z571 16),(R Z4943 u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1368,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1368,Z1368⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7202,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z906,(R (R Z5194 u79 79) u84 84),Z906,Z906⟩,⟨(R u93 Z1529 93),Z6382,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,Z7567,Z2522,Z2522⟩⟩,⟨⟨Z310,Z4442,Z310,Z310⟩,⟨Z1125,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1125,Z1125⟩,⟨Z1834,Z6734,Z1834,Z1834⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z7852 u64 64),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z471,Z4829,Z471,Z471⟩,⟨Z1230,Z5633,Z1230,Z1230⟩,⟨(R (R Z2077 u103 103) u120 120),Z6953,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z599,(R (R Z5008 u56 56) u120 120),Z599,Z599⟩,⟨Z1395,Z5966,Z1395,Z1395⟩,⟨(R u109 Z2315 109),(R Z7282 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3566⟩⟩,⟨⟨⟨Z166,(R Z4054 u79 79),Z166,Z166⟩,⟨(R Z984 u84 84),(R Z5230 u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1580 93),Z6454,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2556 113),Z7625,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z4736,Z354,Z354⟩,⟨Z1151,(R (R (R (R Z5393 u56 56) u84 84) u103 103) u120 120),Z1151,Z1151⟩,⟨(R u45 Z1873 45),Z6801,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z506 u66 66),(R (R (R Z4879 u56 56) u103 103) u120 120),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1304,Z5711,Z1304,Z1304⟩,⟨(R u44 Z2150 44),Z7022,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3355⟩,⟨⟨(R u16 Z683 16),(R Z5059 u79 79),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u60 Z1417 60),Z6046,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2336 45),Z7490,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u16 Z783 16),(R (R Z5098 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1470 29),Z6154,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7516,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4190 u79 79) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1006,(R (R (R Z5273 u56 56) u79 79) u120 120),Z1006,Z1006⟩,⟨(R Z1658 u80 80),(R Z6566 u64 64),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u60 Z2648 60),Z7709,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z382,(R Z4772 u79 79),Z382,Z382⟩,⟨Z1186,(R (R Z5477 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1957,Z6831,Z1957,Z1957⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z558,(R Z4922 u79 79),Z558,Z558⟩,⟨Z1349,(R (R Z5757 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u99 Z2230 99),Z7113,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u16 Z799 16),(R (R Z5153 u56 56) u120 120),(R u16 Z799 16),(R u16 Z799 16)⟩,⟨Z1500,Z6278,Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z7544,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z287,Z4314,Z287,Z287⟩,⟨Z1107,(R Z5305 u79 79),Z1107,Z1107⟩,⟨(R u99 Z1811 99),Z6702,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2734,Z7810,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4795 u56 56) u84 84) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1206,(R (R Z5577 u56 56) u120 120),Z1206,Z1206⟩,⟨Z2030,Z6887,Z2030,Z2030⟩,(R Z3207 u125 125)⟩,⟨⟨(R u44 Z575 44),Z4955,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1380,Z5838,Z1380,Z1380⟩,⟨(R u44 Z2255 44),Z7209,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3503⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z3983 u79 79),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z931 u84 84),(R (R Z5201 u79 79) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1533 93),(R Z6398 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z7575,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z322,Z4534,Z322,Z322⟩,⟨Z1134,(R Z5364 u84 84),Z1134,Z1134⟩,⟨(R u44 Z1838 44),Z6742,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z482,Z4836,Z482,Z482⟩,⟨(R (R Z1249 u84 84) u120 120),Z5645,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z6958 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3306⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5022,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1404,Z5986,Z1404,Z1404⟩,⟨(R u109 Z2321 109),(R Z7291 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3575⟩⟩,⟨⟨⟨Z176,Z4078,Z176,Z176⟩,⟨Z990,(R Z5236 u79 79),Z990,Z990⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6478,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2575,Z7641,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z358 16),Z4744,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1158,(R Z5403 u84 84),Z1158,Z1158⟩,⟨(R (R Z1920 u97 97) u103 103),Z6806,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2991⟩,⟨⟨(R Z511 u66 66),Z4887,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1322,(R Z5717 u103 103),Z1322,Z1322⟩,⟨Z2170,Z7029,Z2170,Z2170⟩,Z3373⟩,⟨⟨Z688,(R (R Z5065 u79 79) u103 103),Z688,Z688⟩,⟨Z1424,Z6062,Z1424,Z1424⟩,⟨(R u109 Z2356 109),Z7496,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u16 Z787 16),Z5120,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1483 29),(R Z6166 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2469,Z7520,Z2469,Z2469⟩⟩,⟨⟨Z262,(R Z4234 u79 79),Z262,Z262⟩,⟨Z1042,(R (R (R Z5281 u56 56) u79 79) u120 120),Z1042,Z1042⟩,⟨Z1734,Z6654,Z1734,Z1734⟩,⟨(R (R Z2677 u84 84) u120 120),Z7724,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z389,(R (R Z4776 u79 79) u103 103),Z389,Z389⟩,⟨Z1192,(R (R Z5499 u56 56) u120 120),Z1192,Z1192⟩,⟨Z1966,Z6840,Z1966,Z1966⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z562,(R Z4927 u79 79),Z562,Z562⟩,⟨Z1354,(R (R Z5784 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u99 Z2235 99),Z7147,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5167 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),Z6351,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z7554,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4338 u103 103),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1116,(R Z5318 u84 84),Z1116,Z1116⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6717,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2782 u120 120),Z7840,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4808,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1213,(R Z5600 u103 103),Z1213,Z1213⟩,⟨Z2041,Z6893,Z2041,Z2041⟩,(R u127 Z3243 127)⟩,⟨⟨Z579,(R (R Z4975 u56 56) u120 120),Z579,Z579⟩,⟨Z1384,(R (R Z5848 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u60 (R u44 Z2261 44) 60),Z7213,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,⟨Z936,(R Z5208 u79 79),Z936,Z936⟩,⟨Z1552,Z6418,Z1552,Z1552⟩,⟨(R u49 Z2532 49),Z7582,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z332,(R (R (R Z4634 u56 56) u103 103) u120 120),Z332,Z332⟩,⟨Z1140,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1140,Z1140⟩,⟨(R u99 Z1850 99),Z6748,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u113 Z2927 113)⟩,⟨⟨Z488,Z4850,Z488,Z488⟩,⟨(R (R Z1253 u84 84) u120 120),Z5661,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2116 109),Z6976,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3320⟩,⟨⟨Z618,Z5037,Z618,Z618⟩,⟨Z1409,Z6010,Z1409,Z1409⟩,⟨(R (R u109 Z2328 109) u125 125),Z7310,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4114,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z994,(R Z5245 u79 79),Z994,Z994⟩,⟨(R Z1628 u64 64),Z6502,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2590 49),Z7664,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4752 u84 84),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1169,Z5420,Z1169,Z1169⟩,⟨Z1936,Z6812,Z1936,Z1936⟩,(R Z2996 u124 124)⟩,⟨⟨Z524,Z4896,Z524,Z524⟩,⟨Z1329,(R Z5727 u103 103),Z1329,Z1329⟩,⟨Z2181,Z7083,Z2181,Z2181⟩,Z3380⟩,⟨⟨(R Z718 u80 80),(R Z5071 u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1431 60),Z6086,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2360 109),(R Z7500 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3794,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u16 Z791 16),(R (R Z5134 u56 56) u120 120),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1487 93),Z6186,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2485 u80 80),Z7526,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z269,(R Z4262 u84 84),Z269,Z269⟩,⟨(R u93 Z1077 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1750,Z6678,Z1750,Z1750⟩,⟨Z2681,Z7754,Z2681,Z2681⟩⟩,⟨⟨Z398,(R Z4782 u79 79),Z398,Z398⟩,⟨Z1197,(R (R Z5538 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1971,(R Z6847 u64 64),Z1971,Z1971⟩,(R Z3180 u64 64)⟩,⟨⟨Z567,(R Z4935 u79 79),Z567,Z567⟩,⟨Z1358,(R (R Z5803 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u44 Z2246 44),Z7164,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5179 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z6369,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z7559,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z299 u66 66),Z4386,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1120,(R Z5330 u84 84),Z1120,Z1120⟩,⟨Z1830,Z6723,Z1830,Z1830⟩,⟨Z2787,(R Z7845 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),Z4819,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1224 u56 56),Z5606,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2067,Z6946,Z2067,Z2067⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z5002,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1391,Z5915,Z1391,Z1391⟩,⟨(R u45 Z2301 45),Z7235,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3540⟩⟩,⟨⟨⟨Z162,Z4030,Z162,Z162⟩,⟨Z959,(R (R (R Z5218 u56 56) u79 79) u120 120),Z959,Z959⟩,⟨(R u29 Z1556 29),Z6438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),Z7618,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4714 u56 56) u120 120),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1145,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1145,Z1145⟩,⟨Z1857,Z6795,Z1857,Z1857⟩,(R Z2942 u125 125)⟩,⟨⟨Z497,Z4857,Z497,Z497⟩,⟨(R u93 Z1286 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R Z6991 u64 64),Z2136,Z2136⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5047 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1413,(R Z6026 u64 64),Z1413,Z1413⟩,⟨(R u45 Z2332 45),Z7385,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4134,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z998,(R Z5259 u79 79),Z998,Z998⟩,⟨Z1643,Z6522,Z1643,Z1643⟩,⟨(R u113 Z2605 113),(R Z7677 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z366,Z4758,Z366,Z366⟩,⟨Z1173,(R (R Z5439 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1943,Z6818,Z1943,Z1943⟩,(R u127 Z3037 127)⟩,⟨⟨Z536,Z4910,Z536,Z536⟩,⟨Z1336,Z5733,Z1336,Z1336⟩,⟨(R Z2185 u108 108),Z7091,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3390⟩,⟨⟨Z722,(R Z5078 u84 84),Z722,Z722⟩,⟨Z1442,Z6114,Z1442,Z1442⟩,⟨(R u109 Z2364 109),Z7506,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z780 16),(R (R (R Z5084 u56 56) u84 84) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6138,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2397 45),(R Z7511 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z227 65),Z4170,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1003,(R Z5266 u79 79),Z1003,Z1003⟩,⟨(R Z1655 u80 80),Z6554,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2616 113),(R Z7686 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z372,(R Z4769 u79 79),Z372,Z372⟩,⟨Z1181,(R (R Z5469 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1950,Z6826,Z1950,Z1950⟩,Z3045⟩,⟨⟨Z547,(R (R Z4917 u56 56) u120 120),Z547,Z547⟩,⟨Z1346,(R (R Z5743 u56 56) u120 120),Z1346,Z1346⟩,⟨(R u44 Z2196 44),Z7096,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u16 Z796 16),Z5143,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1494 93),Z6250,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2493 49),Z7541,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z277,(R Z4294 u84 84),Z277,Z277⟩,⟨Z1099,(R (R (R Z5299 u56 56) u79 79) u120 120),Z1099,Z1099⟩,⟨(R (R Z1763 u66 66) u97 97),Z6690,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2719 113),Z7803,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4791 u84 84) u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1202,(R Z5561 u103 103),Z1202,Z1202⟩,⟨Z1976,Z6875,Z1976,Z1976⟩,Z3196⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4944 u84 84) u103 103),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1369,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1369,Z1369⟩,⟨(R u60 (R u44 Z2252 44) 60),Z7203,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3978,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z907,(R (R Z5195 u79 79) u84 84),Z907,Z907⟩,⟨(R u93 Z1530 93),Z6386,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),Z7568,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z314,Z4450,Z314,Z314⟩,⟨Z1131,(R Z5345 u84 84),Z1131,Z1131⟩,⟨(R u44 Z1835 44),Z6735,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R Z2812 u56 56) u63 63)⟩,⟨⟨Z475,Z4831,Z475,Z475⟩,⟨Z1235,(R (R Z5634 u56 56) u120 120),Z1235,Z1235⟩,⟨(R (R Z2079 u103 103) u120 120),Z6954,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u127 Z3293 127)⟩,⟨⟨Z605,Z5010,Z605,Z605⟩,⟨Z1396,Z5974,Z1396,Z1396⟩,⟨(R u109 Z2317 109),Z7284,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3569⟩⟩,⟨⟨⟨Z167,(R Z4058 u84 84),Z167,Z167⟩,⟨(R Z985 u84 84),(R (R (R Z5231 u56 56) u79 79) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1581 93),Z6462,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),(R Z7626 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4740,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1154,(R Z5398 u84 84),Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z6803,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2965⟩,⟨⟨(R Z507 u66 66),(R Z4881 u103 103),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1307,Z5712,Z1307,Z1307⟩,⟨(R u44 Z2151 44),Z7024,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3357⟩,⟨⟨(R u16 Z684 16),(R Z5062 u79 79),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u60 Z1420 60),Z6050,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2337 45),Z7491,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z784 16),Z5104,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1473 29),Z6158,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,Z7517,Z2435,Z2435⟩⟩,⟨⟨Z244,(R (R Z4191 u79 79) u84 84),Z244,Z244⟩,⟨Z1007,(R Z5278 u79 79),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2651 u56 56),Z7718,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z383,(R Z4773 u79 79),Z383,Z383⟩,⟨Z1187,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1187,Z1187⟩,⟨Z1960,Z6833,Z1960,Z1960⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R Z559 u79 79),(R Z4924 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1350,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1350,Z1350⟩,⟨Z2231,Z7115,Z2231,Z2231⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u16 Z802 16),Z5158,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u29 Z1501 29),Z6282,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R Z7545 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z288,Z4318,Z288,Z288⟩,⟨Z1108,(R (R (R Z5308 u56 56) u79 79) u120 120),Z1108,Z1108⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z6706 u64 64),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2754,Z7834,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z415 1),Z4799,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1207,Z5579,Z1207,Z1207⟩,⟨Z2031,Z6889,Z2031,Z2031⟩,(R Z3208 u125 125)⟩,⟨⟨(R u16 Z576 16),Z4957,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1381,(R (R Z5839 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u60 (R u44 Z2256 44) 60),Z7210,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3986 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z932 u66 66) u84 84),(R (R Z5203 u79 79) u84 84),(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u93 Z1534 93),Z6402,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),(R Z7577 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z323,(R (R Z4538 u56 56) u120 120),Z323,Z323⟩,⟨Z1135,(R Z5366 u84 84),Z1135,Z1135⟩,⟨(R u99 Z1845 99),Z6743,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u49 Z2895 49)⟩,⟨⟨Z483,Z4844,Z483,Z483⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5648 u56 56) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u45 Z2084 45),Z6959,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z615 u108 108),(R (R Z5025 u56 56) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1406,Z5990,Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z7307,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3577⟩⟩,⟨⟨⟨Z185,Z4094,Z185,Z185⟩,⟨Z991,(R Z5240 u79 79),Z991,Z991⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6482,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2576 49),Z7646,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z4746,Z359,Z359⟩,⟨Z1160,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1160,Z1160⟩,⟨Z1924,Z6807,Z1924,Z1924⟩,(R Z2993 u124 124)⟩,⟨⟨Z512,Z4889,Z512,Z512⟩,⟨Z1323,(R (R Z5721 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2171,Z7039,Z2171,Z2171⟩,Z3375⟩,⟨⟨Z696,(R Z5066 u79 79),Z696,Z696⟩,⟨(R u60 Z1426 60),Z6070,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2357 109),Z7497,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 Z788 16),Z5122,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1484 93),Z6170,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2475,(R Z7521 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z263,(R (R (R Z4238 u56 56) u79 79) u120 120),Z263,Z263⟩,⟨(R u29 Z1044 29),(R (R Z5286 u79 79) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,Z6658,Z1735,Z1735⟩,⟨(R (R Z2678 u84 84) u124 124),Z7725,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z391,(R Z4777 u79 79),Z391,Z391⟩,⟨Z1193,Z5501,Z1193,Z1193⟩,⟨Z1967,Z6842,Z1967,Z1967⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R Z563 u79 79),(R Z4930 u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1355,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z7149,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z6354,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),Z7555,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z295 u66 66),Z4350,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1117,(R (R Z5319 u84 84) u103 103),Z1117,Z1117⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6718,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R Z2783 u120 120),(R Z7841 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4809 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1215,Z5601,Z1215,Z1215⟩,⟨Z2052,Z6895,Z2052,Z2052⟩,(R u127 Z3244 127)⟩,⟨⟨(R u44 Z580 44),Z4980,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1385,(R (R Z5853 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z7214 u64 64),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3530⟩⟩,⟨⟨⟨Z147,Z4006,Z147,Z147⟩,⟨Z941,(R Z5211 u79 79),Z941,Z941⟩,⟨Z1553,Z6426,Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z7583,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z347 u79 79),Z4666,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1142,(R Z5371 u84 84),Z1142,Z1142⟩,⟨(R u99 Z1851 99),Z6753,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u113 Z2933 113)⟩,⟨⟨Z489,Z4852,Z489,Z489⟩,⟨Z1254,(R (R Z5668 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6977,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3323⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5038 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,Z6014,Z1410,Z1410⟩,⟨Z2329,Z7312,Z2329,Z2329⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4122 u79 79),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z995,(R Z5251 u79 79),Z995,Z995⟩,⟨Z1637,Z6510,Z1637,Z1637⟩,⟨(R u113 Z2602 113),Z7673,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z363,Z4754,Z363,Z363⟩,⟨Z1170,Z5421,Z1170,Z1170⟩,⟨Z1937,Z6813,Z1937,Z1937⟩,(R Z2998 u124 124)⟩,⟨⟨Z531,(R (R Z4899 u56 56) u120 120),Z531,Z531⟩,⟨Z1330,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1330,Z1330⟩,⟨Z2182,Z7085,Z2182,Z2182⟩,Z3382⟩,⟨⟨(R Z719 u80 80),(R Z5073 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1433 60),Z6090,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2361 109),Z7501,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u16 Z792 16),Z5138,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1489 93),Z6210,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7528,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z270,(R Z4266 u84 84),Z270,Z270⟩,⟨(R u93 Z1082 93),(R Z5292 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u97 97),Z6681,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2682 49),Z7756,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4784 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1198,Z5540,Z1198,Z1198⟩,⟨Z1972,Z6857,Z1972,Z1972⟩,(R Z3181 u64 64)⟩,⟨⟨Z568,(R Z4937 u84 84),Z568,Z568⟩,⟨Z1359,(R (R Z5807 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u44 Z2247 44),Z7165,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z883,(R (R Z5183 u56 56) u120 120),Z883,Z883⟩,⟨(R u29 Z1510 29),Z6370,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2517 113),Z7562,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,(R Z4390 u103 103),Z300,Z300⟩,⟨Z1121,(R (R Z5332 u84 84) u103 103),Z1121,Z1121⟩,⟨Z1831,Z6725,Z1831,Z1831⟩,⟨(R (R Z2808 u56 56) u63 63),Z7846,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z455,(R (R Z4822 u56 56) u120 120),Z455,Z455⟩,⟨(R Z1226 u56 56),(R (R Z5613 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2069,Z6947,Z2069,Z2069⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u44 Z585 44),Z5005,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1392,Z5935,Z1392,Z1392⟩,⟨(R u45 Z2312 45),Z7243,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3547⟩⟩,⟨⟨⟨Z163,(R (R Z4034 u56 56) u120 120),Z163,Z163⟩,⟨Z960,(R Z5224 u79 79),Z960,Z960⟩,⟨(R u29 Z1564 29),Z6442,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),Z7620,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4733,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1146,(R (R Z5382 u84 84) u103 103),Z1146,Z1146⟩,⟨Z1860,Z6796,Z1860,Z1860⟩,Z2946⟩,⟨⟨Z498,Z4863,Z498,Z498⟩,⟨(R u93 Z1287 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2138 44),Z7010,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5052 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1414,Z6030,Z1414,Z1414⟩,⟨(R u45 Z2333 45),Z7390,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4138,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z999,(R (R Z5260 u79 79) u103 103),Z999,Z999⟩,⟨Z1645,(R Z6530 u64 64),Z1645,Z1645⟩,⟨(R u113 Z2612 113),Z7678,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z367 16),Z4759,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1175,(R (R Z5450 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1945,Z6819,Z1945,Z1945⟩,(R u127 Z3038 127)⟩,⟨⟨Z537,Z4911,Z537,Z537⟩,⟨Z1341,(R (R Z5734 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z7092,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3413⟩,⟨⟨(R u16 Z729 16),(R Z5079 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1445,Z6118,Z1445,Z1445⟩,⟨(R u109 Z2365 109),Z7507,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z781 16),(R Z5086 u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6146,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2409 109),Z7512,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4174 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1004,(R (R Z5269 u79 79) u103 103),Z1004,Z1004⟩,⟨(R Z1656 u80 80),Z6558,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7687 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4770 u79 79),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1182,Z5471,Z1182,Z1182⟩,⟨Z1954,(R Z6828 u64 64),Z1954,Z1954⟩,(R Z3049 u124 124)⟩,⟨⟨Z548,Z4919,Z548,Z548⟩,⟨Z1347,Z5745,Z1347,Z1347⟩,⟨(R u44 Z2199 44),Z7108,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u16 Z797 16),(R (R Z5144 u56 56) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1496 93),Z6270,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2495 49),Z7542,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z281,(R (R (R Z4298 u56 56) u84 84) u120 120),Z281,Z281⟩,⟨Z1102,(R Z5301 u79 79),Z1102,Z1102⟩,⟨(R u99 Z1799 99),Z6694,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2720 113),Z7805,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4792 u84 84),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1203,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1203,Z1203⟩,⟨Z1986,Z6876,Z1986,Z1986⟩,Z3197⟩,⟨⟨Z573,(R Z4945 u84 84),Z573,Z573⟩,⟨Z1374,(R Z5830 u103 103),Z1374,Z1374⟩,⟨(R u44 Z2253 44),Z7204,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3981 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,(R (R Z5196 u79 79) u84 84),Z927,Z927⟩,⟨(R u93 Z1531 93),Z6390,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z7572,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z320,(R (R Z4454 u56 56) u120 120),Z320,Z320⟩,⟨Z1132,(R Z5350 u84 84),Z1132,Z1132⟩,⟨(R u44 Z1836 44),Z6736,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u127 Z2828 127)⟩,⟨⟨Z478,Z4833,Z478,Z478⟩,⟨Z1241,(R (R Z5639 u56 56) u120 120),Z1241,Z1241⟩,⟨(R (R Z2080 u103 103) u120 120),Z6956,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z612 u80 80),Z5016,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1400,Z5978,Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z7285,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3572⟩⟩,⟨⟨⟨Z172,Z4062,Z172,Z172⟩,⟨(R Z986 u84 84),(R Z5233 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6470,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2558 113),Z7637,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z4741,Z356,Z356⟩,⟨Z1155,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z6804,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2979⟩,⟨⟨(R Z509 u66 66),Z4884,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1315,(R (R Z5713 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2156,(R Z7026 u64 64),Z2156,Z2156⟩,Z3359⟩,⟨⟨(R u16 Z685 16),(R Z5063 u79 79),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u60 Z1422 60),Z6054,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2338 45),Z7493,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z785 16),(R (R Z5111 u56 56) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1474 29),Z6159,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7518,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨Z247,(R Z4202 u79 79),Z247,Z247⟩,⟨Z1008,(R Z5279 u79 79),Z1008,Z1008⟩,⟨Z1712,Z6610,Z1712,Z1712⟩,⟨(R (R Z2675 u120 120) u124 124),Z7720,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z385,(R Z4774 u79 79),Z385,Z385⟩,⟨Z1190,(R (R Z5490 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1962,Z6834,Z1962,Z1962⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R Z560 u79 79),(R Z4925 u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1352,(R (R Z5770 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u99 Z2232 99),Z7122,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u16 Z803 16),Z5160,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u29 Z1502 29),(R Z6290 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),Z7552,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z289,Z4330,Z289,Z289⟩,⟨Z1111,(R Z5313 u84 84),Z1111,Z1111⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R Z6710 u64 64),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨Z2778,Z7835,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z420 1),Z4800,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1209,(R (R Z5582 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2032,Z6890,Z2032,Z2032⟩,(R Z3209 u125 125)⟩,⟨⟨(R u16 Z577 16),Z4961,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1382,(R (R Z5843 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u60 (R u44 Z2258 44) 60),Z7211,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3506⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3990,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z933 u66 66) u84 84),(R (R (R (R Z5204 u56 56) u79 79) u84 84) u120 120),(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨(R u93 Z1535 93),Z6406,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),Z7578,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z325,(R Z4590 u103 103),Z325,Z325⟩,⟨Z1137,(R Z5367 u84 84),Z1137,Z1137⟩,⟨(R u99 Z1847 99),Z6745,(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2916⟩,⟨⟨Z485,(R (R Z4845 u56 56) u120 120),Z485,Z485⟩,⟨(R Z1251 u120 120),(R Z5655 u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2110 109),Z6963,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3317⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z5032 u56 56) u103 103) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1407,Z5998,Z1407,Z1407⟩,⟨(R u109 Z2324 109),Z7308,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3582⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4102,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z992,(R Z5242 u79 79),Z992,Z992⟩,⟨Z1606,Z6486,Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z7649,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,(R (R Z4747 u56 56) u120 120),Z360,Z360⟩,⟨Z1165,(R Z5410 u84 84),Z1165,Z1165⟩,⟨Z1928,Z6808,Z1928,Z1928⟩,(R Z2994 u124 124)⟩,⟨⟨Z513,(R (R Z4890 u56 56) u120 120),Z513,Z513⟩,⟨Z1327,Z5723,Z1327,Z1327⟩,⟨Z2179,Z7054,Z2179,Z2179⟩,Z3376⟩,⟨⟨Z714,(R Z5068 u79 79),Z714,Z714⟩,⟨Z1427,Z6078,Z1427,Z1427⟩,⟨(R u109 Z2358 109),Z7498,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3767,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u16 Z789 16),(R (R Z5123 u56 56) u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1485 93),Z6178,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7523,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z267,(R Z4254 u84 84),Z267,Z267⟩,⟨(R u93 Z1070 93),(R (R Z5287 u79 79) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1736,Z6662,Z1736,Z1736⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7730,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z392,(R Z4779 u79 79),Z392,Z392⟩,⟨Z1195,(R (R Z5517 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1968,Z6843,Z1968,Z1968⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z564 u79 79),(R Z4932 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1356,Z5797,Z1356,Z1356⟩,⟨(R u44 Z2243 44),Z7160,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5174 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),Z6358,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),(R Z7556 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z4354 u56 56) u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1118,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1118,Z1118⟩,⟨Z1818,Z6719,Z1818,Z1818⟩,⟨(R Z2784 u120 120),(R Z7842 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4815,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1218,Z5603,Z1218,Z1218⟩,⟨(R Z2055 u56 56),Z6896,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u16 Z582 16),(R (R Z4987 u56 56) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1388,(R (R Z5858 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u44 Z2264 44),Z7224,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3531⟩⟩,⟨⟨⟨Z153,Z4013,Z153,Z153⟩,⟨Z957,(R Z5216 u79 79),Z957,Z957⟩,⟨(R u29 Z1554 29),Z6430,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),Z7585,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4694 u56 56) u120 120),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1143,(R Z5375 u84 84),Z1143,Z1143⟩,⟨(R u99 Z1854 99),Z6793,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u113 Z2934 113)⟩,⟨⟨Z491,Z4854,Z491,Z491⟩,⟨(R u29 Z1255 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6979,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3328⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5042,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1411,Z6018,Z1411,Z1411⟩,⟨(R u45 Z2330 45),Z7314,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),(R Z4126 u84 84),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,⟨Z996,(R (R (R Z5254 u56 56) u79 79) u120 120),Z996,Z996⟩,⟨Z1639,Z6514,Z1639,Z1639⟩,⟨(R u113 Z2603 113),Z7675,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z364 16),Z4755,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1171,(R (R Z5427 u56 56) u120 120),Z1171,Z1171⟩,⟨Z1939,Z6815,Z1939,Z1939⟩,Z2999⟩,⟨⟨Z533,(R Z4904 u79 79),Z533,Z533⟩,⟨Z1333,(R Z5730 u103 103),Z1333,Z1333⟩,⟨(R Z2183 u108 108),Z7087,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3384⟩,⟨⟨(R Z720 u80 80),(R Z5074 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1434,Z6094,Z1434,Z1434⟩,⟨(R u109 Z2362 109),Z7502,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u16 Z793 16),Z5139,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1490 93),Z6214,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7529,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z273,(R Z4278 u84 84),Z273,Z273⟩,⟨Z1091,(R Z5293 u79 79),Z1091,Z1091⟩,⟨(R (R Z1760 u66 66) u97 97),Z6682,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2708 113),(R Z7758 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4785 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1199,(R (R Z5547 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1973,Z6869,Z1973,Z1973⟩,(R Z3182 u64 64)⟩,⟨⟨(R u44 Z569 44),(R Z4938 u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1360,Z5809,Z1360,Z1360⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z7166 u64 64),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z894,(R (R Z5188 u56 56) u120 120),Z894,Z894⟩,⟨(R u93 Z1527 93),Z6371,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),(R Z7563 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z308,(R (R Z4406 u56 56) u120 120),Z308,Z308⟩,⟨Z1122,(R Z5334 u84 84),Z1122,Z1122⟩,⟨(R u44 Z1832 44),Z6726,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7847 u64 64),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z459,Z4824,Z459,Z459⟩,⟨(R Z1227 u56 56),(R (R Z5621 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2071,Z6948,Z2071,Z2071⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z593,Z5006,Z593,Z593⟩,⟨Z1393,Z5954,Z1393,Z1393⟩,⟨(R u109 Z2313 109),Z7278,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3563⟩⟩,⟨⟨⟨Z164,Z4042,Z164,Z164⟩,⟨Z962,(R (R Z5227 u79 79) u103 103),Z962,Z962⟩,⟨(R u29 Z1565 29),(R Z6446 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R Z7622 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4734 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1147,(R Z5385 u84 84),Z1147,Z1147⟩,⟨Z1863,Z6798,Z1863,Z1863⟩,(R u60 Z2958 60)⟩,⟨⟨Z501,(R (R Z4864 u56 56) u120 120),Z501,Z501⟩,⟨(R u93 Z1292 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,Z7011,Z2145,Z2145⟩,Z3352⟩,⟨⟨Z671,(R (R Z5057 u79 79) u84 84),Z671,Z671⟩,⟨Z1415,Z6034,Z1415,Z1415⟩,⟨(R u45 Z2334 45),(R Z7391 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4146,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1000,(R Z5261 u79 79),Z1000,Z1000⟩,⟨Z1647,Z6538,Z1647,Z1647⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7679,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u16 Z368 16),Z4763,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1177,(R (R Z5460 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1947,Z6821,Z1947,Z1947⟩,(R u127 Z3042 127)⟩,⟨⟨Z541,Z4912,Z541,Z541⟩,⟨Z1343,Z5736,Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z7093,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3417⟩,⟨⟨Z750,(R (R Z5080 u84 84) u103 103),Z750,Z750⟩,⟨Z1451,Z6122,Z1451,Z1451⟩,⟨Z2382,Z7508,Z2382,Z2382⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28138 ok28138)
