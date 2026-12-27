import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s40221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139544861982818492) (lf 8707745990788493377558) (lf 57349)) (node (lf 6375596055) (lf 878297596391964716) (lf 6375596055) (lf 6375596055)) (node (lf 105565532881048) (lf 963865983540641822) (lf 105565532881048) (lf 105565532881048)) (node (lf 53332287348821) (lf 972868789379727398) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1122313) (lf 3309863) (lf 1044936279760240678) (lf 1122313)) (node (lf 31338833158153) (lf 783705503086919696) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 1135019264605519912) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 6789068426640514777096) (lf 15101321431) (lf 15101321431))) (node (node (lf 95667176464522) (lf 3359063) (lf 8707755023276515573828) (lf 95667176464522)) (node (lf 8781505959783715651726) (lf 7084360455804573614104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 1008905279020580916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6912794663) (lf 1108013060809736200) (lf 6912794663) (lf 6912794663))) (node (node (lf 810731505810817156) (lf 1134990677303123992) (lf 140753999036534) (lf 810731505810817156)) (node (lf 134702591025301) (lf 116560312827956) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 882790748511567884) (lf 14295916691) (lf 14295916691)) (node (lf 202317522141232) (lf 1153035863346249742) (lf 202317522141232) (lf 202317522141232)))) (node (node (node (lf 1204363) (lf 141304157438144) (lf 6789149506826970382372) (lf 1204363)) (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 105557948629022) (lf 1466539) (lf 1466539)) (node (lf 5973286937) (lf 882806692436803640) (lf 5973286937) (lf 5973286937))) (node (node (lf 83572548509830) (lf 3522869) (lf 1108013062823002150) (lf 83572548509830)) (node (lf 26941055082509) (lf 7084324422609508073488) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377182341) (lf 7527136367765052981292) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976714764496) (lf 1044925282630533128) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3288473613) (lf 3473761) (lf 1099005865581510724) (lf 3288473613)) (node (lf 3288703017) (lf 12080021534) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629957) (lf 1008911876090298432) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908964) (lf 6789194529629104635916) (lf 1908964) (lf 1908964))) (node (node (lf 100615582834823) (lf 12214362166) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 117660629778496) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530389) (lf 936833944174329870) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329169461) (lf 7231862348601457147924) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 9463472261) (lf 3178765) (lf 8707691955289546227748) (lf 9463472261)) (node (lf 99517413499013) (lf 5235081283) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091053) (lf 1135023662652096542) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608356753915930) (lf 936857584546742342) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9887797121270329483268) (lf 3473729) (lf 8707836077074692112432) (lf 9887797121270329483268)) (node (lf 130304812916909) (lf 9298113855443775946768) (lf 130304812916909) (lf 130304812916909)) (node (lf 126458200121538) (lf 7084360467899201519662) (lf 126458200121538) (lf 126458200121538)) (node (lf 1990887) (lf 8707655911099364409352) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559497) (lf 3252619) (lf 1099005865715728454) (lf 114910844559497)) (node (lf 105564995944592) (lf 13690830888) (lf 105564995944592) (lf 105564995944592)) (node (lf 100949364581849158054887438) (lf 1008922871206674504) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 68726792429613) (lf 1062977064804384780) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3825410071) (lf 14228676692) (lf 3825410071) (lf 3825410071)) (node (lf 135801968320663) (lf 15033172046) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834291348) (lf 1062934734143586324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 1044943975133790228) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 1062977066414997540) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 9297843639466133225488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568176) (lf 864790088797028392) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6241820749) (lf 17181769883) (lf 6241820749) (lf 6241820749))) (node (node (lf 25840603766799) (lf 3457353) (lf 1044943977549709368) (lf 25840603766799)) (node (lf 91276186993368266130636814) (lf 83565568311320) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 99135164195684672269221896) (lf 1008901980485697582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 1044943974328483848) (lf 16443580645) (lf 16443580645))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 1153051260938453072) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 138550008840236) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 747682759421771784) (lf 6510223437) (lf 6510223437)) (node (lf 7449960527) (lf 6494001589552452780046) (lf 7449960527) (lf 7449960527))) (node (node (lf 101715094462601) (lf 98966985670686) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543157) (lf 117653515862046) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415303) (lf 747687708499165220) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862694456) (lf 1044925283570057238) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 155655) (lf 17248936159) (lf 8781541974282720559126) (lf 155655)) (node (lf 6509813785) (lf 918828892922937388) (lf 6509813785) (lf 6509813785)) (node (lf 516147) (lf 918833285130780702) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 1107976778201088038) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 40134926082057) (lf 3457321) (lf 1153022670817132582) (lf 40134926082057)) (node (lf 10920724719606218129416) (lf 954842291477135376) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1630403) (lf 1008923970718318632) (lf 1630403) (lf 1630403)) (node (lf 6510321753) (lf 1044916486537379848) (lf 6510321753) (lf 6510321753))) (node (node (lf 9346855575561) (lf 3490135) (lf 7969930296323065118788) (lf 9346855575561)) (node (lf 26941189365801) (lf 8264961083723387158552) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724082885) (lf 864791188845625398) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 1153055654153191432) (lf 15638257831) (lf 15638257831))) (node (node (lf 954862087049461892) (lf 1597470) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6936804533563976614036) (lf 105565330604086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 127553751842828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 1071984264193359886) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597587) (lf 3260675) (lf 8707610890496253411364) (lf 1597587)) (node (lf 1351843) (lf 100066497462326) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 1008911876090232862) (lf 1548349) (lf 1548349)) (node (lf 123709622493337) (lf 1062950677531951160) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 11476770955) (lf 3473719) (lf 7231952435987167510576) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 7084333429808762830864) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1026937276495052932) (lf 918828887084433452) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1153045214430691536) (lf 7231871349203642138632) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 5435957257) (lf 3228003) (lf 1153055658179723332) (lf 5435957257)) (node (lf 35737416572945) (lf 13690830878) (lf 35737416572945) (lf 35737416572945)) (node (lf 8117504253868195217548) (lf 7896125303430559924288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 8707655913298387664908) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145159) (lf 13087801408) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104703966975552176150) (lf 639048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510599237781) (lf 1071941932995690510) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461525) (lf 1044926382947483668) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 1044942876695887908) (lf 10000375941)) (node (lf 810742502000967812) (lf 1135019269370642508) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592287) (lf 864785690750451752) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 140750776918086) (lf 1810587) (lf 1810587))) (node (node (lf 95117487743109) (lf 3195205) (lf 1071984266475061296) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 94568200896536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575395639430) (lf 8264961095818015064110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 7305739390291907379208) (lf 1925315) (lf 1925315))) (node (node (lf 936845489248256140) (lf 3449251) (lf 1153055658313941062) (lf 936845489248256140)) (node (lf 7717969971) (lf 15033172008) (lf 7717969971) (lf 7717969971)) (node (lf 44535523156041) (lf 8265096220299510841420) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 6051198666989325418510) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677893641) (lf 15033172003) (lf 1677893641) (lf 1677893641)) (node (lf 9076626847213796245654) (lf 138552693194836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 738675561106538518) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 8707800032884510294036) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 140753058955300) (lf 4765048839)) (node (lf 1035927981531652258) (lf 95667175669776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115557171377) (lf 864791188308672552) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305037) (lf 1099008059705819244) (lf 15101305037) (lf 15101305037))) (node (node (lf 43432789794827) (lf 3457357) (lf 1044953873154506808) (lf 43432789794827)) (node (lf 91277957943850287122137102) (lf 83568118448152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302231115) (lf 819754093462863924) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 1153030365385375752) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801122323) (lf 13087408144) (lf 1108013066178445400) (lf 46732801122323)) (node (lf 93091568025198314593337364) (lf 11677532206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223377) (lf 891797947497889800) (lf 6510223377) (lf 6510223377)) (node (lf 7449731119) (lf 1044931880103051278) (lf 7449731119) (lf 7449731119))) (node (node (lf 119307280490633) (lf 123156241842206) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953443865) (lf 819749693805658142) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 882795697320525860) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 1044926383081701398) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 140753999085758) (lf 9076770944255903072278) (lf 1138821)) (node (lf 4362280977) (lf 963877534184423468) (lf 4362280977) (lf 4362280977)) (node (lf 94905178124558540946620442) (lf 1008905279020367902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106505241) (lf 891809493645049904) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 79791760605869320014209030) (lf 3359023) (lf 1044943976341749798) (lf 79791760605869320014209030)) (node (lf 7181033515) (lf 810727101253877776) (lf 7181033515) (lf 7181033515)) (node (lf 46734412161093) (lf 783720898397323308) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179345) (lf 7305586267904576503816) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1140973577) (lf 3440987) (lf 1153035866970128452) (lf 1140973577)) (node (lf 35737416622121) (lf 7822338305145354944536) (lf 35737416622121) (lf 35737416622121)) (node (lf 112713566560397) (lf 8265006136212335362102) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 6051207673089068548108) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830836387863) (lf 11543273516) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 116560447045686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 1107970729880502284) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 1153052356020912142) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 7305703376888051138596) (lf 1409359877)) (node (lf 1351717) (lf 105557948629027) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 954875276826345502) (lf 4094074925) (lf 4094074925)) (node (lf 123159866687640) (lf 891820488761327684) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 13624500363) (lf 3391803) (lf 7305793455477668479024) (lf 13624500363)) (node (lf 90673421238059478307602444) (lf 7822230214356251344912) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 56630151028807) (lf 7896125292435443646508) (lf 56630151028807) (lf 56630151028807)) (node (lf 843811) (lf 8707610875103090622472) (lf 843811) (lf 843811))) (node (node (lf 97316511015053) (lf 3309935) (lf 9002947965552190685254) (lf 97316511015053)) (node (lf 106114751783085) (lf 15033171998) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898083468) (lf 7896161332227578953792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 1044942875085275148) (lf 15772246187) (lf 15772246187))) (node (node (lf 963870386017198214) (lf 13691543628) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091751) (lf 16912449608) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 747682760227078164) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980628) (lf 7674674278363839266836) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13221666949) (lf 3260687) (lf 8781541981979301953572) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 6346364587667236257808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 1135001672419213352) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 1098992668690514000) (lf 1728715) (lf 1728715))) (node (node (lf 774698310208405636) (lf 3342661) (lf 1153051258790969392) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 105563317338136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852103) (lf 7822284274044454305838) (lf 48933703852103) (lf 48933703852103)) (node (lf 8929278100447367282850) (lf 8707691939896383438856) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1543675923) (lf 3187075) (lf 9002983999846767853648) (lf 1543675923)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 1135030259721961550) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307497500845) (lf 6493992582353198022670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 48929945329673) (lf 16912769148) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558581) (lf 94560953106462) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 882790749182656534) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805189939383) (lf 1099005862360285204) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 7674638259462424887334) (lf 13355786375)) (node (lf 26940786663461) (lf 9664266256) (lf 26940786663461) (lf 26940786663461)) (node (lf 869299194305118384) (lf 105558351282216) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16980353229) (lf 8707493781512778776584) (lf 16980353229) (lf 16980353229))) (node (node (lf 81604190059559036492267526) (lf 3440975) (lf 1099005864776204344) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 810731499300388888) (lf 105015240155303) (lf 105015240155303)) (node (lf 1053954476615417994) (lf 864790089736650804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15369543845) (lf 1153035862943596552) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182981059645284720644) (lf 107212047974416) (lf 1153056759033544792) (lf 10182981059645284720644)) (node (lf 134702591025331) (lf 117659421818926) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027423888) (lf 1071941932593037320) (lf 14027423888) (lf 14027423888)) (node (lf 131407344877742) (lf 8781478919489890746382) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 972861642219094152) (lf 95668450738216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719541) (lf 954857684640038942) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1071946881670430756) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050138345532) (lf 9076590800270807924758) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1138823) (lf 17249050849) (lf 1099005862494502934) (lf 1138823)) (node (lf 1297071879068254224) (lf 864786796906020910) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1548443) (lf 100060793061406) (lf 1548443) (lf 1548443)) (node (lf 48933972287513) (lf 1062946279485440048) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 684626317392527492) (lf 3506479) (lf 9002983976757023670310) (lf 684626317392527492)) (node (lf 11745452171) (lf 79170072018960) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 8264952087519248678956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474265) (lf 8781325793804024987656) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5435957263) (lf 3318163) (lf 9076770969544670511172) (lf 5435957263)) (node (lf 4362477615) (lf 8265105198911463276568) (lf 4362477615) (lf 4362477615)) (node (lf 114912724033677) (lf 8265105215404137693238) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638249700) (lf 7305649320498383061004) (lf 15638249700) (lf 15638249700))) (node (node (lf 84023517438318590189256710) (lf 13087653934) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424767508519) (lf 12885491776) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762089264516544363790356) (lf 792718756098211854) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566549) (lf 7674521155976508391444) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 1153018272636338212) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 1135012670153392192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559213) (lf 123151745400862) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 127556503167044) (lf 761931) (lf 761931))) (node (node (lf 9887652990688889487364) (lf 3350935) (lf 1044943977012838448) (lf 9887652990688889487364)) (node (lf 130303739125925) (lf 864770298527350800) (lf 130303739125925) (lf 130303739125925)) (node (lf 98531217785703672605851654) (lf 9298113870836938735660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 7305703361494888349704) (lf 1990885) (lf 1990885))) (node (node (lf 114910844559503) (lf 3457393) (lf 9002983994349209714758) (lf 114910844559503)) (node (lf 105564995961004) (lf 12080021544) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232104501263) (lf 112155421147208) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 1044949472155140108) (lf 7315693613) (lf 7315693613))) (node (node (lf 13745439023113) (lf 639043) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 123158993305676) (lf 135802102669463) (lf 135802102669463)) (node (lf 8117540287063797563540) (lf 891797948303196180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298262528114529304756) (lf 9002839851673342902292) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 8707836070477622345764) (lf 1006706695)) (node (lf 56628003282983) (lf 7084234350616960499728) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564855) (lf 95662746484776) (lf 1564855) (lf 1564855)) (node (lf 1810525) (lf 129757942603884) (lf 1810525) (lf 1810525))) (node (node (lf 918828891447050372) (lf 3342663) (lf 7969876246530466807864) (lf 918828891447050372)) (node (lf 26941189316623) (lf 116558433779736) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120437257) (lf 7896125293534955274286) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 8707745983091911983112) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 3416479) (lf 1099005866386817104) (lf 14161191059)) (node (lf 1482805) (lf 11543363628) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 698136016694919176) (lf 5436465169) (lf 5436465169)) (node (lf 1067481769849749676) (lf 7969732108252646506510) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48932092846089) (lf 94568939094046) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543159) (lf 4832165918) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415315) (lf 127553751924758) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986683961) (lf 6789140491931134230550) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 8781442903887011250214) (lf 11208417415)) (node (lf 26940786663433) (lf 117657408552976) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231119024) (lf 112155286896680) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510338079) (lf 1044913188002447368) (lf 6510338079) (lf 6510338079))) (node (node (lf 96216999387275) (lf 3178833) (lf 1153051259327840312) (lf 96216999387275)) (node (lf 131403384938639) (lf 7527046284777389129752) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 9298023803242437673012) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927751) (lf 1153040260990173192) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516071190661) (lf 10939990040) (lf 140753327947884) (lf 99516071190661)) (node (lf 103916265447573) (lf 105565196386356) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 738675560435449868) (lf 1728595) (lf 1728595)) (node (lf 7315529777) (lf 7969885230639977381902) (lf 7315529777) (lf 7315529777))) (node (node (lf 253979) (lf 10939383848) (lf 253979) (lf 253979)) (node (lf 105565532897460) (lf 864786790262095902) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076770979996205891734) (lf 828753601303609382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609204256988) (lf 1153022669743390742) (lf 1153060609204256988) (lf 1153060609204256988)))))) (node (node (node (node (node (lf 90117) (lf 17249001711) (lf 1153029266813255702) (lf 90117)) (node (lf 86441664369572064459407374) (lf 810742501865848876) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516157) (lf 1008901980485435422) (lf 516157) (lf 516157)) (node (lf 48934106603593) (lf 127554490163238) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 40134925950981) (lf 3326247) (lf 8707691956389057855526) (lf 40134925950981)) (node (lf 31339370061833) (lf 819734300642754576) (lf 31339370061833) (lf 31339370061833)) (node (lf 614467) (lf 123151745400872) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 7305577260705321746440) (lf 1843423) (lf 1843423))) (node (node (lf 95667176464518) (lf 3408215) (lf 9002902928456405270596) (lf 95667176464518)) (node (lf 8781505959783715618958) (lf 810731501045317656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 8265096207105371308084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040927463) (lf 140753058725896) (lf 16040927463) (lf 16040927463))) (node (node (lf 954846693886673028) (lf 286750) (lf 1153052362329145452) (lf 954846693886673028)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 891797947766325260) (lf 16309215443) (lf 16309215443)) (node (lf 202317387923504) (lf 1044953870335934478) (lf 202317387923504) (lf 202317387923504)))) (node (node (node (lf 1335435) (lf 3162371) (lf 7305658340891777351716) (lf 1335435)) (node (lf 319523) (lf 98966985883700) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 918839882200645662) (lf 1466523) (lf 1466523)) (node (lf 123709622509781) (lf 891813891691561016) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 83572548509828) (lf 3359031) (lf 140753058971686) (lf 83572548509828)) (node (lf 59926672416805) (lf 7527046280379342618640) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026937276964839618) (lf 864785691690139692) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1153045214564942040) (lf 8707601867903835865096) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 5435957261) (lf 3490145) (lf 1108013064836268100) (lf 5435957261)) (node (lf 35737416605713) (lf 12214255646) (lf 35737416605713) (lf 35737416605713)) (node (lf 121509793800333) (lf 1135012667535720512) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 7305703363693911605260) (lf 1925227) (lf 1925227))) (node (node (lf 118207768879239) (lf 12885426211) (lf 118207768879239) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 123158187999296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 972862741193359374) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 7305649324896429572116) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 9002839860469435924516) (lf 10000343173)) (node (lf 125906229502117) (lf 112155421147203) (lf 125906229502117) (lf 125906229502117)) (node (lf 1135012671898681516) (lf 1008923970718318622) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827037) (lf 127556637646918) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743115) (lf 3506497) (lf 8781623053369664536624) (lf 95117487743115)) (node (lf 130304007577741) (lf 9298167898639304491024) (lf 130304007577741) (lf 130304007577741)) (node (lf 117661100425350) (lf 8264952088618760306734) (lf 117661100425350) (lf 117661100425350)) (node (lf 1892547) (lf 9002803816279254106120) (lf 1892547) (lf 1892547))) (node (node (lf 792713258540826760) (lf 3375481) (lf 1108013064970485830) (lf 792713258540826760)) (node (lf 1466419) (lf 639016) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1008923970718318664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 1099005861823414284) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5972893719) (lf 14362632278) (lf 5972893719) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 16912449614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1071941933398343700) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 8707754996888236507156) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 1071984265669754916) (lf 2617368583)) (node (lf 100617059360903) (lf 9663922192) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691389105) (lf 954862082686615592) (lf 106115691389105) (lf 106115691389105)) (node (lf 8389369941) (lf 17181769851) (lf 8389369941) (lf 8389369941))) (node (node (lf 43432789811215) (lf 3375437) (lf 9002902921859335503928) (lf 43432789811215)) (node (lf 91277957943850287122169894) (lf 774702701744472088) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12101424440460528091144) (lf 8265105211006091182126) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638241477) (lf 8707754990291166740488) (lf 15638241477) (lf 15638241477))) (node (node (lf 1220629) (lf 3383707) (lf 1062977069904658520) (lf 1220629)) (node (lf 64324987297813) (lf 98967723868206) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 792718755695558664) (lf 5436448785) (lf 5436448785)) (node (lf 7449960495) (lf 6789149494732342476814) (lf 7449960495) (lf 7449960495))) (node (node (lf 119307280507017) (lf 105564055535646) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638497305) (lf 123151745089566) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441649815) (lf 747687706351681572) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716105588792) (lf 9002749780780306956310) (lf 206716105588792) (lf 206716105588792))))) (node (node (node (node (lf 155659) (lf 17248936127) (lf 1044949472826228758) (lf 155659)) (node (lf 4362330129) (lf 918841537910636588) (lf 4362330129) (lf 4362330129)) (node (lf 516139) (lf 98961281417246) (lf 516139) (lf 516139)) (node (lf 6510288983) (lf 140748629434406) (lf 6510288983) (lf 6510288983))) (node (node (lf 79790579942186610048679940) (lf 3375405) (lf 7305793449980110340134) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 1134986279256309776) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 1135030259721961512) (lf 1663171) (lf 1663171)) (node (lf 6510321745) (lf 8707529810309797806088) (lf 6510321745) (lf 6510321745))) (node (node (lf 1140973581) (lf 3539287) (lf 1044949475913236548) (lf 1140973581)) (node (lf 35737416622125) (lf 864774696573861912) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323595) (lf 7527136373262611120182) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577847527) (lf 6051171644292049518604) (lf 16577847527) (lf 16577847527))) (node (node (lf 954862087250813060) (lf 1335336) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424759972) (lf 12214403126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1062934733606715404) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1099005861957632014) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 9002758795676143108132) (lf 7158066364012550996100)) (node (lf 1368227) (lf 954863187500105782) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 5235081246) (lf 4362575925) (lf 4362575925)) (node (lf 123159866687700) (lf 1071957876786708536) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 13624254603) (lf 3506487) (lf 1044936280431329328) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 783705505234534416) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172895966150788) (lf 1135001672419442732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 7674593206973476683784) (lf 843877) (lf 843877))) (node (node (lf 44533509398537) (lf 3309923) (lf 1153056757691367492) (lf 44533509398537)) (node (lf 4362477609) (lf 639006) (lf 4362477609) (lf 4362477609)) (node (lf 8707800064226900869260) (lf 954868679756595264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 7674674273965792755724) (lf 15906726059) (lf 15906726059))) (node (node (lf 819738705199775878) (lf 1335368) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93696104730989123407757334) (lf 14227767368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 140747891392526) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461493) (lf 1044931880505704468) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 1026919682631049378) (lf 83572547584016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309039) (lf 94562832187432) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 127557308735568) (lf 1827027) (lf 1827027))) (node (node (lf 112709673787525) (lf 3227973) (lf 1099005864239333424) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 95667712540696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453701) (lf 864786790799114286) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 7674674271766769500168) (lf 1925283) (lf 1925283))) (node (node (lf 936845489248256136) (lf 3473785) (lf 1153056757825585222) (lf 936845489248256136)) (node (lf 12282405043) (lf 16912449576) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 8265105227498765598796) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 6051207674188580175886) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410069) (lf 15033720928) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 123159664394326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 747682760361295894) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 1044953870738587668) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9597689991) (lf 3178785) (lf 1153051257985663012) (lf 9597689991)) (node (lf 1035923583015338118) (lf 98965710602256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 141300197728441) (lf 1008906378532012072) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980386013) (lf 1099009161364930670) (lf 16980386013) (lf 16980386013))) (node (node (lf 25840603750407) (lf 3490125) (lf 8707836081472738623544) (lf 25840603750407)) (node (lf 97318524510375) (lf 963853888912605208) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 8264961099116549947444) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 1044949471886704648) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801155093) (lf 878296495001272336) (lf 140753059381336) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 112161863598126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553310987325458780586000) (lf 936833943771676680) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503516619794991923246) (lf 9002803819577788989454) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 119309428007061) (lf 138546787147806) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543145) (lf 864785690750451742) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 891802896575283236) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088513050675347548) (lf 1153012774138593302) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204357) (lf 140753998954686) (lf 1153040261929697302) (lf 1204357)) (node (lf 6509764625) (lf 1008900880973791267) (lf 6509764625) (lf 6509764625)) (node (lf 1564861) (lf 1135006070465789982) (lf 1564861) (lf 1564861)) (node (lf 5973401625) (lf 936845489918836784) (lf 5973401625) (lf 5973401625))) (node (node (lf 79791760605869320014209028) (lf 3408175) (lf 1044949473899970598) (lf 79791760605869320014209028)) (node (lf 11745468587) (lf 819734300642836496) (lf 11745468587) (lf 11745468587)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490649) (lf 7674521149379438624776) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 26939175854089) (lf 3473755) (lf 1044953873959813188) (lf 26939175854089)) (node (lf 26941189333009) (lf 9298077831044803428376) (lf 26941189333009) (lf 26941189333009)) (node (lf 130305886871693) (lf 1008906378532159542) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 1044917586317459468) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447000599) (lf 13087637548) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 117659958689846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610133) (lf 698140415144149006) (lf 64327403610133) (lf 64327403610133)) (node (lf 1108019665060905138) (lf 1153055654555844622) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 7969786163542802956324) (lf 2483101701)) (node (lf 29140078370853) (lf 918839888039215168) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107765) (lf 1008918473160097822) (lf 8389107765) (lf 8389107765)) (node (lf 123159866671256) (lf 936856485035114564) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 7969876242132420296752) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 8264952072126085890064) (lf 97318390292645) (lf 97318390292645)) (node (lf 43435608825863) (lf 8265060173910305767468) (lf 43435608825863) (lf 43435608825863)) (node (lf 106994141370981130044981282) (lf 9002758780282980319240) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114908697059469) (lf 3375473) (lf 1153035867104346182) (lf 114908697059469)) (node (lf 97318524526737) (lf 16912449566) (lf 97318524526737) (lf 97318524526737)) (node (lf 61028331806791) (lf 8265096213702441074752) (lf 61028331806791) (lf 61028331806791)) (node (lf 1071986469458493610) (lf 7969885229540465754124) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 963870385950048390) (lf 13690830915) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505339063) (lf 13690847308) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 792718756500865044) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980596) (lf 7969822183543728963604) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13221798021) (lf 3293455) (lf 9002902910864219226148) (lf 13221798021)) (node (lf 1368103) (lf 6420151563962208682000) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 864786790262095912) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 127557845606488) (lf 1728667) (lf 1728667))) (node (node (lf 918813498284261508) (lf 3162439) (lf 1153052358302613552) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 10201137176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 8265006131814288850990) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 8781478916191355863048) (lf 1876069) (lf 1876069))) (node (node (lf 5570224147) (lf 3219847) (lf 1153040265822011472) (lf 5570224147)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 5436465225) (lf 8265105231896812109908) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 6789140487533087719438) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825410057) (lf 16912449603) (lf 3825410057) (lf 3825410057)) (node (lf 31339772813353) (lf 95660598951966) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151126) (lf 891797948437413910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 1108013061615042580) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 7969786164642314584102) (lf 10134610055)) (node (lf 31338833174565) (lf 112159850332176) (lf 31338833174565) (lf 31338833174565)) (node (lf 9445602264933595545776) (lf 954868679756480552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1135030266232471756) (lf 6051171642093026263048) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 81605370651179753903570950) (lf 3457359) (lf 1108013064030961720) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 819738698689347608) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 7822284277342989189172) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 1044953869933281288) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516071190675) (lf 107212048023568) (lf 1071986469256413292) (lf 99516071190675)) (node (lf 99517816152213) (lf 123156980039726) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734800) (lf 698136016963354636) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449976913) (lf 7969876223440722624526) (lf 7449976913) (lf 7449976913))) (node (node (lf 972878684850667668) (lf 98966985670696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974297) (lf 963864884028997662) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061571270) (lf 1107975678689460260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852565098911132447113276) (lf 7674674279463350894614) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204359) (lf 17249050817) (lf 1108013061749260310) (lf 1204359)) (node (lf 1297089471254298640) (lf 95668450951214) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1564851) (lf 963870381587218462) (lf 1564851) (lf 1564851)) (node (lf 5973385241) (lf 1071953478740197424) (lf 5973385241) (lf 5973385241))) (node (node (lf 684626317392527492) (lf 3522863) (lf 1153040263003439142) (lf 684626317392527492)) (node (lf 15772016811) (lf 1008885487810969616) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 9297969755648862617644) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345474257) (lf 1153003977105915912) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1140957193) (lf 3375457) (lf 1153040265016705092) (lf 1140957193)) (node (lf 3288719377) (lf 327710) (lf 3288719377) (lf 3288719377)) (node (lf 130306960662733) (lf 9298167919530025418806) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638249700) (lf 7969732107153134878732) (lf 15638249700) (lf 15638249700))) (node (node (lf 84023517546404981246148614) (lf 12080930868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 112163071557696) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632852) (lf 828747553117241358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566517) (lf 7969669061156398088212) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630618117) (lf 3211529) (lf 7231952429390097743908) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 112155286896707) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 138546787237918) (lf 16980123837) (lf 16980123837)) (node (lf 778315) (lf 1062957274601717828) (lf 778315) (lf 778315))) (node (node (lf 9887797105876965343236) (lf 3375425) (lf 8707755012281399296048) (lf 9887797105876965343236)) (node (lf 130303739125901) (lf 8265006115321614434320) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217821732469624815622) (lf 8265105209906579554348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 7674638242969750470664) (lf 1876163) (lf 1876163))) (node (node (lf 97316510998665) (lf 3482023) (lf 1153040265150922822) (lf 97316510998665)) (node (lf 97318457409680) (lf 12214255656) (lf 97318457409680) (lf 97318457409680)) (node (lf 61028197523471) (lf 954875276826345544) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389501005) (lf 8707800028486463782924) (lf 8389501005) (lf 8389501005))) (node (node (lf 31337759301653) (lf 1597518) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 138552156323916) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 936833944576983060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041811574325428) (lf 1153022669609173012) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1543577607) (lf 3162391) (lf 8781623046772594769956) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 684626313432203280) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564847) (lf 1008901980485435432) (lf 1564847) (lf 1564847)) (node (lf 6510321749) (lf 130857454231662) (lf 6510321749) (lf 6510321749))) (node (node (lf 918828891648401540) (lf 3375433) (lf 1044942878038065208) (lf 918828891648401540)) (node (lf 61026184060967) (lf 117657945423896) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166948361) (lf 8265060175009817395246) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 9002893888271801679880) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3441021) (lf 1108013065641574480) (lf 12013723795)) (node (lf 29140480991253) (lf 116559775957036) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 698139315229851656) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135037413930401964) (lf 1044925283033186318) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 84122774184073) (lf 94562496643102) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655849) (lf 112155286634526) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 1062934734277804054) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852466233) (lf 7231862349700968775702) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 9002803832771928522790) (lf 13355901063)) (node (lf 31338833174537) (lf 123154966773776) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620096901296) (lf 5235081256) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6376054863) (lf 8707502788712033533960) (lf 6376054863) (lf 6376054863))) (node (node (lf 96216999387271) (lf 3391829) (lf 9076897063737167347768) (lf 96216999387271)) (node (lf 7010555477762724118670) (lf 9297933715856727310360) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 98961281581108) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 1062977064535949320) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235077) (lf 10201096216) (lf 140753462165614) (lf 117108257235077)) (node (lf 134702859493557) (lf 12080185396) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167571) (lf 747682759690207244) (lf 5839167571) (lf 5839167571)) (node (lf 202317522370640) (lf 1044943974731137038) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1269907) (lf 138549404860456) (lf 1269907) (lf 1269907)) (node (lf 864792845495992472) (lf 918829986595848222) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061472918) (lf 882796796832153638) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609204256956) (lf 7674728322658879438870) (lf 1153060609204256956) (lf 1153060609204256956)))))) (node (node (node (node (node (lf 155653) (lf 17249001695) (lf 7969885235038023893014) (lf 155653)) (node (lf 2080579601) (lf 864785697394393132) (lf 2080579601) (lf 2080579601)) (node (lf 499763) (lf 819754091852234782) (lf 499763) (lf 499763)) (node (lf 5973401685) (lf 1062940781927301158) (lf 5973401685) (lf 5973401685))) (node (node (lf 40133852274697) (lf 3375401) (lf 9002839861568947552294) (lf 40133852274697)) (node (lf 10920724719606218145828) (lf 864770297587548176) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 680003) (lf 138546787237928) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 7674512142180183867400) (lf 1827031) (lf 1827031))) (node (node (lf 95667109314694) (lf 3424599) (lf 9076689904751377694788) (lf 95667109314694)) (node (lf 8781505959233624260750) (lf 7822230218754297856024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 8265105214304626065460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577798375) (lf 8781713103371979554824) (lf 16577798375) (lf 16577798375))) (node (node (lf 954862087250813074) (lf 1335326) (lf 1153055660864077932) (lf 954862087250813074)) (node (lf 134702859460757) (lf 123157382692916) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 936833944040112140) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1153040261392826382) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597579) (lf 3195139) (lf 7969741127546529169444) (lf 1597579)) (node (lf 352291) (lf 954870335466537012) (lf 352291) (lf 352291)) (node (lf 1400987) (lf 105558351282206) (lf 1400987) (lf 1400987)) (node (lf 119311441764505) (lf 936849887965347896) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1006739467) (lf 3408183) (lf 1153051258119880742) (lf 1006739467)) (node (lf 59926672416781) (lf 8264916043329066860560) (lf 59926672416781) (lf 59926672416781)) (node (lf 954875284410613892) (lf 7896071249239915102252) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1153045214564942032) (lf 9002749773083725561864) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 44533509398541) (lf 3514795) (lf 140753059217476) (lf 44533509398541)) (node (lf 4362477613) (lf 12885426206) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 918839882334961728) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 7969786150348663422988) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782161559) (lf 12886237248) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 138551351017536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 127553751859214) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576181) (lf 7969732111551181389844) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 7305793448880598712356) (lf 11074084997)) (node (lf 125905692565637) (lf 112163272900684) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592311) (lf 1135030259721961502) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 1062958374113345606) (lf 1810643) (lf 1810643))) (node (node (lf 112709673787531) (lf 3522881) (lf 9002983982254581809200) (lf 112709673787531)) (node (lf 130303739076749) (lf 10200793112) (lf 130303739076749) (lf 130303739076749)) (node (lf 126457193447558) (lf 7527091332868290822190) (lf 126457193447558) (lf 126457193447558)) (node (lf 1892515) (lf 1153018270757289992) (lf 1892515) (lf 1892515))) (node (node (lf 936828446616682632) (lf 3408249) (lf 140753059233862) (lf 936828446616682632)) (node (lf 3691421747) (lf 14227767336) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929432590) (lf 1135030259721961544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824868412175078228012) (lf 140753058758668) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 31337759301641) (lf 14362001475) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 117661971955796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 1098959680723705876) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 8781541973183208931348) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 1099005863434027044) (lf 4764852231)) (node (lf 127005875364007) (lf 9664004112) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197744825) (lf 1008905279020367912) (lf 141300197744825) (lf 141300197744825)) (node (lf 8389369933) (lf 1071986464089030764) (lf 8389369933) (lf 8389369933))) (node (node (lf 43433863553039) (lf 3391821) (lf 7969930289725995352120) (lf 43433863553039)) (node (lf 91277957880799342247591950) (lf 783709901133430808) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12101460473106039095304) (lf 9298167915131978907694) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15638241445) (lf 9002902895471056437256) (lf 15638241445) (lf 15638241445))) (node (node (lf 29138736029715) (lf 10939924496) (lf 1071984269159415896) (lf 29138736029715)) (node (lf 93089501971846011145191444) (lf 100067235512366) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 828747552714588168) (lf 6510223433) (lf 6510223433)) (node (lf 7449927759) (lf 1044926382544830478) (lf 7449927759) (lf 7449927759))) (node (node (lf 119309428007063) (lf 112155286593566) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825639465) (lf 138546786926622) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415255) (lf 792723704772952100) (lf 135804250415255) (lf 135804250415255)) (node (lf 206715971371064) (lf 9076536757075279380502) (lf 206715971371064) (lf 206715971371064))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577847487) (lf 1044953870872805398) (lf 77978150488493595035746308)) (node (lf 6509813777) (lf 94568939372588) (lf 6509813777) (lf 6509813777)) (node (lf 417835) (lf 954862082686615582) (lf 417835) (lf 417835)) (node (lf 53332287348761) (lf 828759098861748272) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760533807327459983364) (lf 3391789) (lf 1044942876830105638) (lf 79791760533807327459983364)) (node (lf 3154485291) (lf 774698303698042896) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 7084333445201925619756) (lf 1728707) (lf 1728707)) (node (lf 6510288977) (lf 1153002877594271752) (lf 6510288977) (lf 6510288977))) (node (node (lf 26939175854093) (lf 3359067) (lf 8707800059272789360708) (lf 26939175854093)) (node (lf 26941189365777) (lf 83568118792216) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724082829) (lf 864791189248278582) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911047) (lf 1044913188270882828) (lf 16040911047) (lf 16040911047))) (node (node (lf 1237015) (lf 1597480) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 112162400469046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 1071941932861472780) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 140753058775054) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 3326211) (lf 1153012775078117412) (lf 1089541)) (node (lf 1400995) (lf 963870386754863158) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 116553870278686) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905638552) (lf 1098979474550980664) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 11476787339) (lf 3522871) (lf 8707691961886615994416) (lf 11476787339)) (node (lf 90673421184014633310388236) (lf 7822203192758487072784) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1630279) (lf 918828887218683948) (lf 1630279) (lf 1630279)) (node (lf 827459) (lf 7969741112153366380552) (lf 827459) (lf 827459))) (node (node (lf 5436219409) (lf 3244397) (lf 1044949476047454278) (lf 5436219409)) (node (lf 3288670225) (lf 14227767326) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132620) (lf 963875879145553984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 8707691942095406694412) (lf 16040943819) (lf 16040943819))) (node (node (lf 963853893275631750) (lf 589891) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107957927) (lf 14362001480) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307415701) (lf 698140415546802196) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664330421) (lf 8707655917696434176020) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 1044943976207532068) (lf 13221601413)) (node (lf 1026915284114751620) (lf 684626310210977808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309023) (lf 918828887084204072) (lf 4228309023) (lf 4228309023)) (node (lf 1827019) (lf 1062963871671484496) (lf 1827019) (lf 1827019))) (node (node (lf 112711552868493) (lf 3260741) (lf 1108013063494090800) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 98966247473176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166964805) (lf 7527136368864564609070) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 7969822176946659196936) (lf 1990851) (lf 1990851))) (node (node (lf 936845489248239752) (lf 3506553) (lf 1044953874765119568) (lf 936845489248239752)) (node (lf 12148170899) (lf 95669054717996) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 9298167931624653324364) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590605) (lf 1044917586451677198) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5972893717) (lf 15033172035) (lf 5972893717) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 138552827412566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 792718756635082774) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 1062977065341255700) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134560903) (lf 3211553) (lf 6789194543922755797030) (lf 10134560903)) (node (lf 1035927981061849222) (lf 100065222246416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197728433) (lf 105557948629032) (lf 141300197728433) (lf 141300197728433)) (node (lf 14832804045) (lf 6789032397843495747592) (lf 14832804045) (lf 14832804045))) (node (node (lf 43432789794823) (lf 3359055) (lf 1062977067757174840) (lf 43432789794823)) (node (lf 97318524510351) (lf 1008889885857398808) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 864790089333997620) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 8707800026287440527368) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182981059645284720658) (lf 783715955024183312) (lf 9003074076237361938520) (lf 10182981059645284720658)) (node (lf 101716973740197) (lf 11677581358) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 127553751810056) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040943791) (lf 1153018271159943182) (lf 16040943791) (lf 16040943791))) (node (node (lf 119309428007049) (lf 94568939094056) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543129) (lf 918828887084204062) (lf 4362543129) (lf 4362543129)) (node (lf 135804653068487) (lf 127554355945508) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020088513050675347516) (lf 7231916392896497319958) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1335429) (lf 140753462083774) (lf 1062977065475473430) (lf 1335429)) (node (lf 6510092313) (lf 1135001675037114412) (lf 6510092313) (lf 6510092313)) (node (lf 1548467) (lf 864791188308672542) (lf 1548467) (lf 1548467)) (node (lf 6510288981) (lf 972874286937866288) (lf 6510288981) (lf 6510288981))) (node (node (lf 84122371432583) (lf 3440943) (lf 1153035864956862502) (lf 84122371432583)) (node (lf 11611234443) (lf 864770297587630096) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490641) (lf 7969669054559328321544) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 44531361898505) (lf 3490139) (lf 8707836088069808390212) (lf 44531361898505)) (node (lf 3288719401) (lf 1008889885857792024) (lf 3288719401) (lf 3288719401)) (node (lf 121510062301381) (lf 8265060179407863906358) (lf 121510062301381) (lf 121510062301381)) (node (lf 15503777959) (lf 6789140486433576091660) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832447049751) (lf 11678277678) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 738675560569667598) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 6051207677487115059220) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1044931881579446308) (lf 4630585349)) (node (lf 55528357437477) (lf 918841539252813888) (lf 55528357437477) (lf 55528357437477)) (node (lf 8389107757) (lf 1135019264605519902) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 127556502716443) (lf 778333) (lf 778333))) (node (node (lf 1155085) (lf 3473723) (lf 1044942877501194288) (lf 1155085)) (node (lf 130304007577771) (lf 9297969740255699828752) (lf 130304007577771) (lf 130304007577771)) (node (lf 56630687899719) (lf 1008900880974069804) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 1153012773199069192) (lf 1892581) (lf 1892581))) (node (node (lf 97316511015049) (lf 3408241) (lf 1044953874094030918) (lf 97316511015049)) (node (lf 106114751783057) (lf 11543085096) (lf 106114751783057) (lf 106114751783057)) (node (lf 44535523106831) (lf 9298113881832055013440) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 1044943974596919308) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 116561923440716) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 828747553519894548) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513849524) (lf 1044936278552281108) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 7231862348606289805445) (lf 3178773) (lf 1044949473765752868) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 6641512492847125954576) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581247) (lf 95662343831592) (lf 1581247) (lf 1581247)) (node (lf 1663131) (lf 1062968269717995608) (lf 1663131) (lf 1663131))) (node (node (lf 7527046280383705464964) (lf 3211591) (lf 7305793459875714990136) (lf 7527046280383705464964)) (node (lf 1433647) (lf 112160387203096) (lf 1433647) (lf 1433647)) (node (lf 48933166964745) (lf 1008901980485648430) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 1153022668803866632) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 3375485) (lf 1062977069367787600) (lf 10134659219)) (node (lf 16308920467) (lf 11543314476) (lf 16308920467) (lf 16308920467)) (node (lf 44535523123217) (lf 9298167936022699835476) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135037413930598604) (lf 7231862345302922264590) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5972893705) (lf 16913031292) (lf 5972893705) (lf 5972893705)) (node (lf 3825655861) (lf 100059182333982) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 936833944711200790) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913369) (lf 140753058824212) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 1044931881713664038) (lf 11208351879)) (node (lf 22542605918217) (lf 9664315408) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151800) (lf 963875879145439272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510338135) (lf 6124958618387998687240) (lf 6510338135) (lf 6510338135))) (node (node (lf 81605370723237347941498886) (lf 3490127) (lf 140753059119160) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 864774695634141208) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 7896071253637961613364) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 8707836055084459556872) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235091) (lf 1008895936393117712) (lf 1099008067020685420) (lf 117108257235091)) (node (lf 134702322573477) (lf 138550143057966) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034097808) (lf 698139315498287116) (lf 15034097808) (lf 15034097808)) (node (lf 7449976881) (lf 1044942875219492878) (lf 7449976881) (lf 7449976881))) (node (node (lf 972878684850667656) (lf 105564055535656) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 1008900880973791262) (lf 106115288719513) (lf 106115288719513)) (node (lf 8191327264458147414166) (lf 140748495216676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719085) (lf 1044936278686498838) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1335431) (lf 17248821441) (lf 140753058840598) (lf 1335431)) (node (lf 10625756967207314849808) (lf 95668451000366) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1564843) (lf 1008906378532012062) (lf 1564843) (lf 1564843)) (node (lf 6510288969) (lf 1098975076504469552) (lf 6510288969) (lf 6510288969))) (node (node (lf 79174032212100) (lf 3391797) (lf 1062977066549215270) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 1134986279256391696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111747289221) (lf 8264961094718503436332) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345441489) (lf 7305649318299359805448) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 26939175837705) (lf 3408225) (lf 1062977068562481220) (lf 26939175837705)) (node (lf 35737416605737) (lf 11543085086) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510062301325) (lf 918839882200711232) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638249700) (lf 1044925282898968588) (lf 15638249700) (lf 15638249700))) (node (node (lf 100615582834835) (lf 12080144436) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258023) (lf 12885540928) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307530437) (lf 882790748645785614) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852433461) (lf 1044917586854330388) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 7305739405685070168100) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 112163272884296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 963886874261880862) (lf 12685058221) (lf 12685058221)) (node (lf 1007699) (lf 1071964473856475204) (lf 1007699) (lf 1007699))) (node (node (lf 81000834017446539126980612) (lf 3408193) (lf 1044949474571059248) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 8265060158517142978576) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821735768159698950) (lf 9298122878036193493036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876131) (lf 7969786148149640167432) (lf 1876131) (lf 1876131))) (node (node (lf 114908697043081) (lf 3506545) (lf 1062977068696698950) (lf 114908697043081)) (node (lf 864788446912544912) (lf 12885426216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100949364644900102929465414) (lf 963882476215304264) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389500973) (lf 1044953870201716748) (lf 8389500973) (lf 8389500973))) (node (node (lf 48929945346069) (lf 14228414548) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 14227767374) (lf 135801968418983) (lf 135801968418983)) (node (lf 9002984002601856041108) (lf 972862741596012564) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 7674728321559367811092) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 3211543) (lf 9002983975657512042532) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 7822104113566684741648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 1135002771930857512) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 134155989114996) (lf 6510321741) (lf 6510321741))) (node (node (lf 1171471) (lf 3408201) (lf 7674737348549831868472) (lf 1171471)) (node (lf 61026184060943) (lf 123155503644696) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933703852041) (lf 9298077843139431333934) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 9076680864566774104072) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 3473789) (lf 140753059315792) (lf 14161207443)) (node (lf 64324987412517) (lf 117659287601196) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 698140414741495816) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413527748780) (lf 8781388847497343172622) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 101715094462613) (lf 107213926793246) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655833) (lf 5234819102) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881991) (lf 1071941933532561430) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716105818200) (lf 7305649325995941199894) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 1153018272770555942) (lf 13356032135)) (node (lf 31339370061861) (lf 138548129792016) (lf 31339370061861) (lf 31339370061861)) (node (lf 1597507) (lf 123151745351720) (lf 1597507) (lf 1597507)) (node (lf 6376054815) (lf 9002650693891923230728) (lf 6376054815) (lf 6376054815))) (node (node (lf 783705509597364358) (lf 3424597) (lf 7969885260326791331908) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 783709903281045528) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 8265060178308352278580) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798663) (lf 1071984263790706696) (lf 7986798663) (lf 7986798663))) (node (node (lf 117110136316053) (lf 13087473688) (lf 1108019664321953908) (lf 117110136316053)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 792718755963994124) (lf 14430150867) (lf 14430150867)) (node (lf 202317522370608) (lf 1044949472289357838) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1269899) (lf 138551552344104) (lf 1269899) (lf 1269899)) (node (lf 101717040857240) (lf 95662746484766) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798001593970114710) (lf 891803996086911014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204125884) (lf 7969876227838769135638) (lf 1153060609204125884) (lf 1153060609204125884)))))) (node (node (node (node (node (lf 90119) (lf 17249001663) (lf 1044943975268007958) (lf 90119)) (node (lf 4362330137) (lf 107213927022636) (lf 4362330137) (lf 4362330137)) (node (lf 499755) (lf 864790088797028382) (lf 499755) (lf 499755)) (node (lf 48934106603545) (lf 1071947981182058534) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 40134926016521) (lf 3424553) (lf 9076626837863919976486) (lf 40134926016521)) (node (lf 10920724719606218145800) (lf 79170071937040) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1614019) (lf 1135023662652096552) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 7969660047360073564168) (lf 1843297) (lf 1843297))) (node (node (lf 1187857) (lf 3473751) (lf 1153030369411907652) (lf 1187857)) (node (lf 1450033) (lf 7084369463003828371480) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 9298167918430513791028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257863) (lf 1153051256106614792) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230218758660702340) (lf 548894) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 138550545711156) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 972862741059141644) (lf 16309182611) (lf 16309182611)) (node (lf 7852679251) (lf 1062977064938602510) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1044926384021225508) (lf 1335443)) (node (lf 417827) (lf 864791194952532022) (lf 417827) (lf 417827)) (node (lf 855787295240175770) (lf 954868679756480542) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709622509721) (lf 127555698122808) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9597722763) (lf 3424567) (lf 1153052357631524902) (lf 9597722763)) (node (lf 59926403915789) (lf 9297933711458680799248) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026932878448541828) (lf 8265006130714777223212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1153045214564909264) (lf 1153011673687425032) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 3288473609) (lf 3539297) (lf 1153051260133146692) (lf 3288473609)) (node (lf 3288702993) (lf 589854) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132676) (lf 7822338327135587500096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 1044931879968833548) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145171) (lf 12885450816) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 13690830920) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007239381) (lf 1062934733740933134) (lf 134705007239381) (lf 134705007239381)) (node (lf 134706483601589) (lf 1044925283435839508) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221568645) (lf 3260685) (lf 7969876235535350530084) (lf 13221568645)) (node (lf 125906229436549) (lf 1135019267223158860) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 783720896249823272) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 1071965573368102982) (lf 1810635) (lf 1810635))) (node (node (lf 112711552835723) (lf 3547567) (lf 1062977067220303920) (lf 112711552835723)) (node (lf 130304812884109) (lf 10200875032) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035945575395639430) (lf 819750794927980590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 7231952413996934955016) (lf 1990891) (lf 1990891))) (node (node (lf 7674638247921714299016) (lf 3424633) (lf 1153051260267364422) (lf 7674638247921714299016)) (node (lf 3691405331) (lf 14362001448) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 1008918473160114252) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 1153051256375050252) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 48929945346057) (lf 14362894422) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 123159530176596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 1098959681194197012) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 1044949472692011028) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 1108013062688784420) (lf 2617434119)) (node (lf 819750800901554310) (lf 94567664025616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 141300197744817) (lf 1135006070465789992) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305045) (lf 1099008061853302892) (lf 15101305045) (lf 15101305045))) (node (node (lf 25840603750411) (lf 3440973) (lf 1044949475107930168) (lf 25840603750411)) (node (lf 91277957943850287122169870) (lf 918817891967811608) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 7084369478396991160372) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 9076689871766028861448) (lf 16443613413) (lf 16443613413))) (node (node (lf 46730922074131) (lf 9664225296) (lf 1099005866923688024) (lf 46730922074131)) (node (lf 93091568025198314593337380) (lf 105564793733166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 882790748243132424) (lf 5436416017) (lf 5436416017)) (node (lf 7449927727) (lf 1153012773601722382) (lf 7449927727) (lf 7449927727))) (node (node (lf 101715094446217) (lf 10939383838) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 783720896249823262) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 828752501791981604) (lf 135804116164807) (lf 135804116164807)) (node (lf 1024123) (lf 6789149499130388987926) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1106053) (lf 140753999085790) (lf 8781623039076013375510) (lf 1106053)) (node (lf 6510092319) (lf 107213927071788) (lf 6510092319) (lf 6510092319)) (node (lf 1007659) (lf 963869282075574302) (lf 1007659) (lf 1007659)) (node (lf 5973401673) (lf 882802294390292528) (lf 5973401673) (lf 5973401673))) (node (node (lf 79791760605864921497911300) (lf 3457325) (lf 1153029267886997542) (lf 79791760605864921497911300)) (node (lf 3154468875) (lf 783705503087001616) (lf 3154468875) (lf 3154468875)) (node (lf 1613893) (lf 7527055302971760164908) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 6789077433839769534472) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361898509) (lf 3391835) (lf 9002947964452679057476) (lf 44531361898509)) (node (lf 3288719405) (lf 918817892102406168) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871749) (lf 7822284278442500816950) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 8707502790911056789516) (lf 16040911015) (lf 16040911015))) (node (node (lf 30238650343447) (lf 11544059948) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 12214452278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 1098963530625744908) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 1153051256509267982) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 872488965) (lf 3416479) (lf 6789194542823244169252) (lf 872488965)) (node (lf 1466531) (lf 1008906383028650038) (lf 1466531) (lf 1466531)) (node (lf 8389140541) (lf 123151745351710) (lf 8389140541) (lf 8389140541)) (node (lf 119311374647448) (lf 140749837393976) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 13624270987) (lf 3359035) (lf 9002839867066505691184) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 810727102998806544) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 47834058006599) (lf 7822338316140471222316) (lf 47834058006599) (lf 47834058006599)) (node (lf 827427) (lf 1044926382142177288) (lf 827427) (lf 827427))) (node (node (lf 79724190736521) (lf 3285391) (lf 8707800060372300988486) (lf 79724190736521)) (node (lf 4362477585) (lf 14362001438) (lf 4362477585) (lf 4362477585)) (node (lf 8707854107422429315212) (lf 1008911876090347584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 7969876222341210996748) (lf 16040943787) (lf 16040943787))) (node (node (lf 963870386017198226) (lf 1597512) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802102669491) (lf 15033172040) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771093) (lf 738675560972320788) (lf 134704738771093) (lf 134704738771093)) (node (lf 134705544077493) (lf 7305739396888977145876) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 8707755005684329529380) (lf 11074183301)) (node (lf 1026919682161262724) (lf 684626310882066448) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228243487) (lf 1008900880973791272) (lf 4228243487) (lf 4228243487)) (node (lf 1826971) (lf 1071971070926241872) (lf 1826971) (lf 1826971))) (node (node (lf 112711552835717) (lf 3293509) (lf 140753059053616) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 100065759117336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 864786791201767470) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 1044936277746974728) (lf 1990819) (lf 1990819))) (node (node (lf 1204243) (lf 3539321) (lf 8707836094666878156880) (lf 1204243)) (node (lf 16308936883) (lf 98967589650476) (lf 16308936883) (lf 16308936883)) (node (lf 44535523155985) (lf 1008923970718318670) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590573) (lf 6125057700878335901710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759285257) (lf 15033983072) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 828747553654112278) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 1071984264596013076) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208302727) (lf 3277089) (lf 7231916401692590342182) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 105562780467216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197695665) (lf 918839882200645672) (lf 141300197695665) (lf 141300197695665)) (node (lf 16980353237) (lf 1044912088490803208) (lf 16980353237) (lf 16980353237))) (node (node (lf 43433863667727) (lf 3408207) (lf 1071984267011932216) (lf 43433863667727)) (node (lf 131403519221931) (lf 1134990677302820888) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772246155) (lf 7527136372163099492404) (lf 15772246155) (lf 15772246155)) (node (lf 16443547813) (lf 9002947931467330224136) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840614172431630340) (lf 864780748316999696) (lf 1153051261475323992) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 116559910174766) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034097868) (lf 1062934733338279944) (lf 15034097868) (lf 15034097868)) (node (lf 16040911023) (lf 1044936278149627918) (lf 16040911023) (lf 16040911023))) (node (node (lf 828746454143238280) (lf 107213926793256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825541145) (lf 94563234840606) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 1062939682415673380) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675216444) (lf 1044931880639922198) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1597573) (lf 135255903944894) (lf 1071984264730230806) (lf 1597573)) (node (lf 6510092305) (lf 1135014320024813612) (lf 6510092305) (lf 6510092305)) (node (lf 1548459) (lf 918834384642424862) (lf 1548459) (lf 1548459)) (node (lf 5973385289) (lf 127555161251888) (lf 5973385289) (lf 5973385289))) (node (node (lf 84122371432581) (lf 3457327) (lf 1044953871946547238) (lf 84122371432581)) (node (lf 15772000427) (lf 918813493921382416) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961617) (lf 1044917586049024008) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3288473615) (lf 3539291) (lf 9002983993249698086980) (lf 3288473615)) (node (lf 35737416622097) (lf 7896161310237346398232) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306155323589) (lf 1008906378532208694) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638249700) (lf 7231862344203410636812) (lf 15638249700) (lf 15638249700))) (node (node (lf 84022336846697872777953286) (lf 11677491246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 138550679928886) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 747682759824424974) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679253) (lf 6789077440436839301140) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 9002803831672416895012) (lf 1409392645)) (node (lf 29140078338053) (lf 105564055650368) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559221) (lf 117653516173342) (lf 12953559221) (lf 12953559221)) (node (lf 761939) (lf 127556503429188) (lf 761939) (lf 761939))) (node (node (lf 42334217707533) (lf 3522875) (lf 7969885249331675054128) (lf 42334217707533)) (node (lf 95119232770189) (lf 7084369458605781860368) (lf 95119232770189) (lf 95119232770189)) (node (lf 47833655336967) (lf 8265096202707324796972) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925349) (lf 7231916385199915925512) (lf 1925349) (lf 1925349))) (node (node (lf 114908697059465) (lf 3441009) (lf 8707836089169320017990) (lf 114908697059465)) (node (lf 106114751766673) (lf 11677319208) (lf 106114751766673) (lf 106114751766673)) (node (lf 61028331806735) (lf 8265105220901695832128) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742765) (lf 8707754992490189996044) (lf 7315742765) (lf 7315742765))) (node (node (lf 1677910037) (lf 1335374) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669479) (lf 117661435084876) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 882790749048438804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 8707691946493453205524) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1105927) (lf 3195157) (lf 1044953871812329508) (lf 1105927)) (node (lf 25841275035655) (lf 6715299469142098378768) (lf 25841275035655) (lf 25841275035655)) (node (lf 12819292335) (lf 918829986595848232) (lf 12819292335) (lf 12819292335)) (node (lf 999920077649821850) (lf 140751984877656) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 918828891648401546) (lf 3227975) (lf 7674728341350577111096) (lf 918828891648401546)) (node (lf 26941189349415) (lf 10201186328) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933703852101) (lf 7822338317239982850094) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 1044942874816839688) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3391869) (lf 1071984268622544976) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 112161729380396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223439) (lf 698134917183275016) (lf 6510223439) (lf 6510223439)) (node (lf 1135037413930598572) (lf 7305649321597894688782) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5973155865) (lf 10939072542) (lf 5973155865) (lf 5973155865)) (node (lf 35737953558569) (lf 105557411561502) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441748167) (lf 972862741730230294) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913337) (lf 1153051256911921172) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 8707655927592038826022) (lf 13355835527)) (node (lf 31339370061863) (lf 116557896908816) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620231151792) (lf 1008911876090232872) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510338127) (lf 6493893499862860808200) (lf 6510338127) (lf 6510338127))) (node (node (lf 81605370723245044590043142) (lf 3539279) (lf 9003074058645175894072) (lf 81605370723245044590043142)) (node (lf 131403519221903) (lf 7084324427007554584600) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162629) (lf 8265006135112823734324) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986864231) (lf 8781623031379431981064) (lf 7986864231) (lf 7986864231))) (node (node (lf 117110136283283) (lf 1135014318145765392) (lf 1108015266275442796) (lf 117110136283283)) (node (lf 134702322573461) (lf 100067638165556) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734800) (lf 698140415009931276) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449747505) (lf 1153029266276384782) (lf 7449747505) (lf 7449747505))) (node (node (lf 972878684850651272) (lf 112163272884264) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288703129) (lf 1135001672419213342) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061571222) (lf 792724804284579878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719037) (lf 8781478923887937257494) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1597575) (lf 141304224555201) (lf 1153051257046138902) (lf 1597575)) (node (lf 1297089473536000016) (lf 954870335063883822) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 1564827) (lf 1135007169977434142) (lf 1564827) (lf 1564827)) (node (lf 6510288921) (lf 1107982275759226928) (lf 6510288921) (lf 6510288921))) (node (node (lf 83572078723204) (lf 3424565) (lf 1099005863568244774) (lf 83572078723204)) (node (lf 1417261) (lf 6420241635954756255760) (lf 1417261) (lf 1417261)) (node (lf 125907840311429) (lf 864785691287486508) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005191888) (lf 7969732104954111623176) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 44531361882121) (lf 3440993) (lf 1071984267817238596) (lf 44531361882121)) (node (lf 26941055115281) (lf 11677319198) (lf 26941055115281) (lf 26941055115281)) (node (lf 130306155323533) (lf 105558351347776) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908966) (lf 1044926382410612748) (lf 1908966) (lf 1908966))) (node (node (lf 118207768879251) (lf 12215148598) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633258007) (lf 116561118134336) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771155) (lf 891797947900542990) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329300565) (lf 1153003977911222292) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 1044936279626022948) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 5235081251) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 1008922871206674462) (lf 16980091061) (lf 16980091061)) (node (lf 1007691) (lf 140750642700356) (lf 1007691) (lf 1007691))) (node (node (lf 9887797121270329483274) (lf 3440961) (lf 1044953872617635888) (lf 9887797121270329483274)) (node (lf 130304007577765) (lf 9298077826646756917264) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023044231) (lf 9298167914032467279916) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925351) (lf 1044931879700398088) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559501) (lf 3539313) (lf 1071984267951456326) (lf 114910844559501)) (node (lf 105564995960976) (lf 589864) (lf 105564995960976) (lf 105564995960976)) (node (lf 100948774286038799349235726) (lf 117653516173384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315497005) (lf 8707836057283482812428) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910025) (lf 14227767363) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 14362001486) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 127553751908372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896983) (lf 1044942875622146068) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4764803079) (lf 3277079) (lf 1153040262869221412) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 8264825971336519286800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362543153) (lf 819754091852234792) (lf 4362543153) (lf 4362543153)) (node (lf 8389402717) (lf 135255500742774) (lf 8389402717) (lf 8389402717))) (node (node (lf 43431850270731) (lf 3424585) (lf 7969885253729721565240) (lf 43431850270731)) (node (lf 61026049777679) (lf 138548666662936) (lf 61026049777679) (lf 61026049777679)) (node (lf 12101460473106039095364) (lf 963865983540903982) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906709733) (lf 1153029265873731592) (lf 15906709733) (lf 15906709733))) (node (node (lf 14161436819) (lf 3506557) (lf 9003074071839315427408) (lf 14161436819)) (node (lf 31339638464533) (lf 123156845821996) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 738675560167014408) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 9002749776382260445198) (lf 1957999) (lf 1957999))) (node (node (lf 119307280507029) (lf 95668450738206) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953542185) (lf 116553870016542) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610110881943) (lf 140747555692566) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716105818168) (lf 7969732112650693017622) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 7305658333200028598407) (lf 3260711) (lf 7231952430489609371686) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 774698303697960976) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 1008918473160097832) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 5534689829625983565832) (lf 6375989279) (lf 6375989279))) (node (node (lf 79174434898054) (lf 3473749) (lf 1044943978355015748) (lf 79174434898054)) (node (lf 8781442908838841073806) (lf 6715425574329711493144) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 9298077846437966217268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798631) (lf 1099005861554978824) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136283269) (lf 774702703288090648) (lf 140753864818804) (lf 117110136283269)) (node (lf 134702591025317) (lf 12080234548) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 828747552983023628) (lf 16309199059) (lf 16309199059)) (node (lf 1657385143260282928) (lf 8707800029585975410702) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 2080563215) (lf 783720904101576748) (lf 2080563215) (lf 2080563215)) (node (lf 105565532897432) (lf 954858784151683102) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777753) (lf 936839992360697894) (lf 1777753) (lf 1777753)) (node (lf 1153060608667254972) (lf 1044942875756363798) (lf 1153060608667254972) (lf 1153060608667254972)))))))
set_option maxRecDepth 524288 in
private def p40221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217a1c9c07709890e3e1c98415071d4c2633386810d4147fe03e91fea60f178426053058dc61c5a981c42f085610b464d41b188b2204a0d7c1b1003606ba980c229009609223ddc3ef07d62c023dac15503011d763dd86b90f691d6e3ae86b70eb54bfe209881910294bf63348530a5f71f9c33280b724ea1d0c15792f992ba223e49d888e9a6b1e6c3ce8d34a5ef0a3417352f58de20942979c5a50cad4bc62ac91ad864e46b21d9c7890dda1eca1d7c3b3075e109a977c6830d414bb622b83c2a5d705540d652e98dd247b2973d159229a1f6c873423b844200e4153823aa5cb1e243db52e3903a1a9a283c4530a0d4b8624386670cd212aa933c43908aa11da354d26725c11a9e35486430d4d22de20888c7116d229e4a488a6a5c32b7496fc20516614996932821704262b42108d2df0422082c56252df95a2081459252dd814e034a96dc1fd01a54b662bf8792a5af029c07f52d5845a0a5401552d390061e4a955c05f25554b461cc825ea59f114c23852cd803a1b42965c7010973120425c52c98696109a963c39108014b16094811b1e714b0e08c8e78a4c7078c93152c18fae1f5487452bf80a2060a95ec22b0e1e1b4295dc05d00be424295cc223037e0e84045825f256f040c41c52b582ba176c2c452b3814201ac0a44ab5a5662ad43cc8ab0a5671e6c3ce8ac0a563023c439c87312a620ea957c59d0cad4ab64048656a557120425c808f11a7234c4a88838a553006c01080fea54f165c952c95b11fb252447e51978fce465a951c487008e12a2950c05109514a7e5a1855716914a76257912ca3ef08848fb823ea537111c230494792b61f84418c831128d255e21787ec905f255c41789450fc94a6618a825520e94a5e2ff87e4892b11fc24a529592a2234a949c6490caa14a2948c00701794a3e569928d8aa62b5a945c22104754a265cc8b27040e2b4a3f6c7e70fd94a1e036809a9f2f07240df81d31f2d1fae3f387ea9b5b36fc0e481b71ada01b46ec4d5b9b5a35740db8d5a9b5b07240df8daca50b1f9c21987eca5071c0c38b52818c2a187c56c527f8ee20a4c213527d8f16195a056c293015a03f293dc7ad0ff9036e0aa818281af035c00880daa4f31a143e78812a4ef1ea43d186d0a4eb10d43a187f0a4e7248c49288c2a4e31154341881d10261c2c21d866b0ffe1c9c0c5526d8d0649b2283c29306620c02281c5030c72141a937c6650e76465a936c81d24d7115440a5269920a218a933c213041a2b12932cadd04222e8a23dc6710ffd062e3fe87ff0f121b9c3684185830a004c0c5447984520114377837f049d028e23d841308f10286051800f0141498e03680a0a4c301442524827801a209c412525f8e5a13c2264c07b0991497619891e0899312242f887110991496e22d8816a4b31b8c25152578dca1c6a92ac22b24a948ce2449232a4ab0ed4136525388b220422d8c5a30b62195a928c22b0e1209aa927c353084d4936336852ca497122438384c6a493425c3ec90a0a48f0d2c1e2515ba1ce45343ec915aa48b00840d644c38912130a921c4870452014c01552418afa195a91fc6e90a4212aa91ec2930591215e4a988569b5336a432b523b8de2014c25348cf9232233a91cc95310e548de3c487d28987178c26152358e0e48aa919c5e3098d48c60ab8426816707f4059522f85e20bac213522d8912130a915c489098948a638692278e2a0bf290fc489243d489629f886590662192911c53f244323b44aa521f8e2a131290ec71304d909be115826ea43705540d5521982ea05ec01552178d8e1eca90ac66d0b71484e24484c8a4231224907c71509914836115871504dd482e39a82aaa413232c422c9411089481e21d8476a40b1b543c148ed92c623b2901c8cd10b324bc42c492d928224b2900c7890f6122863348528906b20d445048c992a623228ffc71504d9240648d88f392c62402419c83311e547f6155891d111b256444651fba3262472484c925121124164188904a3f3242449288aaa3ef233c48c8876a3eb10e48eb51f383fa03fa8f8c79b08661fba8f7c233206947b63938756a3d7227c4a4895aa3d30a4c17e51e78e0a1c5a8f2c6e10f661c8636087168e3f1c7c35a8720a3c7255c39e882f126a1e0a49cc8331271478621c8470a3bf0fdc8c651dd879a476e2108304a3b308b41178426a3af0a4c16751d589da195a8e9c4410ea620028e8c1f106de07d28e7c06b013a004407f51cd80e603fa41bc83711460e9a8e5c445235147268d78460a38f1ef43af8816995710bc2168caa913b256444e51c58916123432b40cf819e090416851c386da46d28e0d1950f0546fe2178449064a46f639e91b0a3771cf415751b9869646d28dbc42f176146d6149843d084d46ce1dc8816a3631f9c1f0879b08c21fb48d7d193117946b63f384350e7a1dfc4998935106e20bc47689570fe218d48c751ab841629c28d4c345074d469e0be81f6a34b1c0c8d1c6e10e2d468637684a890f321c4081c95110f1040608080190205467e2b6881d14e22c9c1058b98918b20d4462489b906a226a44bc93b112d4676173919b926622464b18890a33315f42dd51978efe1fc48cac935232725644ab519180d603fa430c96310c1219e4928866a31f18e42a1518d886e11c28c5c43d0595462618c87690f01461e39984250cad) (ReplayFast.packedGroup 6 0x5249ae9391a7221344819877920b14e469d190309f4b46ec82386e3020e04ec94193411f4a408c7ab8fa31e32414403180a5006e0b7c29b93c29f4b4f142688f5d1eb240947d28f1b20b6029401b9390a78703d405d884310994e9e40e80a2a7471de48275337814a00dc05d821f10de211a98ec5351eb54c6653892fb8232048c7854f5d8a6a14cc7ae51bba376415a441c8d91106097296fd03504ee409a95cc2f524eb1c3c135527186c22dea823d2712096132c823527189ae1344822526fa0ae1a348dd8baea3e31a1c31851cb90b200328ddc4d12099258e8e293a292b3016c95c4825821a20924a0c0631281254e3f3926e92a310d497d4949886a46ea49dc487278524be03593a69257017499b4929890e4c72492c4812631248e10992de92331f9c93a4917a4e249b23f9c7e70fe508fe110823e8473088411c423d844208f2249c47f0925126623f8498922b0f448e5420383f2080a130c22304c1096e111825a8977120425d425d84460972463c7e723e11fbe3f387ee897b120425e47f18fce1fc2456c8c7115921a64638868916b249445a48f5924a248a475c92511e922e649288ea907f22e441f482b923220aa429c91910a5212648c884891d324ec47448e192762382444c93b1111237e4a488de913f252444f48879292221a459c959116520a64ac882891cb2564472490d92c62432451c963114521be497886e9087254c421482392a2208a359c92b0d65244e49486b28c83245c320491192221902487c9130c8124364868640916b245432048b3921e1902208c8b3082122c645a8410905322c4208400d90520032411c823001920ae415800ca64b1fd43739324a79b1b1c3ab53cb8e0201a429a84b8a7931c34260537980ca4de2984c62326114cfe034933ea6671354999439389120e4a97ac22925e908ee36b823aa56b123495a52cb80d24b2a97fc68325fd497e245925ea4c3121c930525d88a64972261c07b098548fe243923ea4b3121c92c525580f24952919c07b24654f1e384925682c307ec0b0429d845a0a72135c22b04d509a6115826889e3122c278425184520942127c229049d092e114824a849b08a412642678456099a252c487094912ae24384aa86af08bc1ab4589891a1622124c2290491129e24384a68947121c251521d80f2487299ec079267949e622c9278a41b01f4906523b890e48ea8e9c67123a54f1603280691e9d4f0e28c84a6a7830ff421b83fea77f00ac361826aa77b15f42f9437786ee109a169c06f04560bcc13542cd859a105c16953bb80e24ee6386922a879712242f083caa76f1c9c3aa535d8dd24d729dac33f236a0d028dcc45723714ece14f80b8a76301bc13648839172220a9d7c4ed0a594eb61d68426a757011c98b53a98e161c9c36853a7826a026a90ec22b078248729d2c22b076e1c4c134426d845609b2983c711260d23ee4ac88faa74749f432b815d0b114bce0ac86568b6716cc979449788fe125a907c48900fa483a12fc22304bd4e863859348a73f042404753458dce4d128ffc22b23fd4c9e1119326a73b16b40f5862ea3ff0ed48ff539b80ee484a136c71304d94e663948656a72f4adc04553598bda4d629b1c07b26c516862d08656a72b19b42dd53938e0e1316244807109894e4605d82df108203d4425c95110954c3602f81b902a24c329b2c1e526c94c361d085cd261a4cfa9c7c1e9271b010c04f538b8dc64a829c4c6830d49002e0058196a54316b495048af92c622bc208538782a206f49c2c591007a05ba412c151006e20929c1c6bf0e314e0621e8390a66f088c13c9336a6ff0bb408053518e0a4d429bec6df01254dee1b0859502dd4de637c853b09714dde3638770a62b08ac8ff482d83b6027a2e0c043013116f62de86450b81209638080690446120405282d9262a20b44158825117224644a988d91102213425d8261032a03c2254c48709514dd625c937381ea213c46b53718d6e1dc29b7c6510c9a17ca9a8d3510fa54db638291a2a6d7105c17d536988a20f0c20a8470a6cf1c24982485b92a2216a9aec48726b94d962f283b9035d0dbe1bc836f084d4b4611192d0833705440cd53638e0e48ca9b0c5810cad4d7e36186c500554d760268525094d4d6e29185110cad4d662f38656a6af1a1440a533380be4cca82ac71f20a94d563838718a6a71c1c98253518d721c629a7c04903054d36383934b8dbe1c62968c6ff25a1024e39387588123116c213400181220004049426d876e09b29a4c7270ee14a8624392a08bf717ec3aa53478dbe4d029a2c7890fea1ec29a1c2230dfe0e8412f53418e121c6299fc2230e02097a99ec70924a94cee115826ca673121c37184a8a66f0b6412e533585aa0412999c4810dfa171c25d533185ea4942997c1ed01414cb6007801f0dda16ac254532b8b5a060a994c7d30e1649b22efc5df0bb6195a993c2db04b94c963ab85fb8d8e1ec22fcc5f90c9617ea991c07d243d4c86312931f8afa17da98ec7890dda1b4298dc6ed0b564a8a8d0c48723414c6637e85cd097520f648c883ca62f078c263c06d013d0f2e3888071098d0f261e4841b0795066603081ff03314c5603080a500194c4e22a91de9283088c16c825d01e221f4427c941109d4c46009800f03554c3e00781ac89831224260530d83364c2e43f885f925e)) (q (ReplayFast.packedGroup 6 0x41442b54b0d81e601bc9088197001a3e9482a8fe1161a413267dc17702c12c3629a856b8ad62c3247cc6d9092d03ce38f80f28ad734fc0c88c2a81e73d6c82a8fa5032e4fbc0798fe1001a0284083904d03fe409c29a80612796235c42780f705b240d2079d3ef20aa4f648139055001a065c9f780a1020e33ec09d856b161a01849e588d7109e23e407980a51e3923e60cb81911a7d15ae0308f1903fe029458680f3036e070c4258fa3209623e402193c323e215aa67dcfa51fc11abe16c825c832f1abc38f819700de48440069055279e011c04f4ce988260f32558c047097b1b8c25341978e3e4fbc82a8fa5001a2ac40cb903f1fc24f6425e487d8c9a1a9225ec1ff0142041c8138ce900c24f3c98d8f0b1e3a4d7409d9035209a0b6407b9061109e1dd446b887d20c612f413085cd072a33ec8334f0b83fe01849e780a501e621444378631273a1a1c7d381b7043533ee38593c107fa4e743e9878f0721065e0508107279e011c04f801b204e3f84030839719f64b7c09d904d27c23c7429a81c1014a03cc428885f032e05449958fa699f73f840e081ff15c133a6380904c9563003482a8ce915623d6c7ac93ed09a23d5a674ccfb1833011c55cc06f013d2ac600690551f4a4fbc8dd80a119f61b8c5588f5502924d7455c84d120b21dd4941905a95734e8c82a4ab1a0aa3f7c0ff810700c246ec941813b20a24fac05280f3109e235c43e8ab109a2409482d870105be12f4130819315d12ac682581c315d1003635793ef001a3e9438f9055209a14d49fb8fe084b702ac069400d801a06d47d29055157233ec0f481ed27de4f3c9ee8f0b00c207fc674825b00de1c2499d91a3072a0e3c5588535208a3e8c8298151007a0d842ca819702de215c42e4ab197ba0f94605425b99f607b40f493ef19d23c2c9ee81ff00c24f3c0da8ab102763d2460c85351f46096c8114c19871e33a478593dd03fe4f3c60c87050e3a1ae43e99369184a2f741ef8c0a983333a478593dd03fe30627a9c5bf0c553d268d187030e0a414460cc3c9183133a681e84cb2075306660c83db17b92ac678593dd19f607fc08c93cf03da07a4674838f150e154429a90451f4640f482983610b2a2ac43148ab299d31b84543928320a1096e0a8839720624f7c0cb82d92616096a55ccfa520aa2ae47a5924b1eb63d5c2688f5903d207b498d93671e923d4c7af838f1e9e0d841cb8fa11eba33a27d0c6e325053d5681984d12061331e66f8195198d34f6037809c957300349ae905527de2ae40f48d3d02764e4269ed0551f4a3f7c0ff811927d12ae69f78fa520aa34f40f6931b1eaa2ae2674cce907921c149824f558dc63d540ff871d0e0641445954f559fb23f8c3eb871d0e0a3f9255ccd3d26363e9482a93ef03da4f9a557caaf07c22ae278bc35102c134f69f790550e3e46ea51fd2df207d003600686af8e3e3d6a006cfa5001a34f40f4905525f606d47aa93ef1e221abc78c853527ed1abe82a8fa5001a34f40f481b51eaa4bec9f78a3f08fe3c4403080a5007613e49fb85351f46054405d8841108a208c46586af092928fe97d8f1100c23c5c7d09045014a054401b81ff090214d4079884d147e209a788cf111fba3f6c052803b09f214d403280bb1082211494a88cb26313e5635584949eab4bec7aa8f5b27da4f727aad3ef1e1601847aa84cb0a6a3c5c7d080a5006e07fc079884d10a2210c43780bb0ab6086a7aac061208a3c6401d84f9014a07fc05d8841108e212c43780f30aa2086a785cfdd09963f6a69ec00d1f4a411c7a58f5924963d5c2e48f5b20aa33ec7aa8f0b09f234f47ac8f950d1a1b7c97e8d42a49701c49258f5aa7ab16e43288528a08f1c7c823531d8c9a1a82938c06f2571411e82a8fa5001a33ec9f793f299f7411c038924b27aa415a006c00d19f64c740f481ed26363d247a98f5f071e49c298eccfb001a3d6c3718f959eb23e947a593ed1eae172482a92831eba34fa67dc71f001a3e9482a93ef27ea07a40f6931b071e4c7429a8cfb1f2a4fde0ff8c2a9f2b3e547ec83611fc54c7698e903ca7eb3e9482a93ef001a4fce82685351a7e415c2e48fe0a0a314dc29a9050a7e316d48d053ef80e248b29f6c07124954fae78c84d11e354fa682a8553150d003638f800c9fbf3f7c2688fdc801b3e9482a93e900e201bc0068f5aa7d33d6c7d29055245a46ec0f481ed26364f9e81f838f1fc207fc82690651f4e14d41b08c0aa7cb13b405953e39bd6195a006d1bb03da40fc0f481b5209a12040328fe11e3a409c7d3839702a207fc05280370446065c42f800ca3bb115c8ee4c0587b60f9460253e183fe3f8298cc4950d5612e27d2d3191f4a004c9ebc06d03594c669eb8fa500824c6482a53d780da4f5c9258fa5008e004c82a904703c606b29efd023207a09dc81853dd9eae132c7aa53d79f4a004c03693d703594f6e2948ba6a7b314d482653d7a0aa3e94023804127ae4c6604b9318a7af01b491693cfa79e41329eac4d720913e9638f806d1f4a027c0f0903ea7a702ac288925ea7a31c3490953cf89964122441c88325954f0e27984f909f64114827926f8dd2129a7d2c06d245a4c5c04f81db1f4a1c7c937531d879e0e3c7d1927120a549be9169055209a49bc353931d18f60fac40e8d1e9f4b027482a91bb208e1b8c25384f31f4a) (q (ReplayFast.packedGroup 6 0x10ac22494d708c219ac46088bf127220c4a708ba92312151c97754e18bfe18a43f2879d1755537e2a69188a9bb4a245c583f316f5535e2158461117a464ca6b80cd17622e9ca6dc79b29b319943f754d78856118445f8831117a464c5d8879b0fde46c43f286590cca1cd42ff8ba70ada5282a64c70b0315531640c86a6a907524ca5494c929062e64220843d085211245d88b7b167e53145d586670c520cac8d8873b174e5356341856d0d41531659f858b29895326a4994a9251253245cc54d38b020582a68c27520e9533e13194cb81f60beaa64c3cf08922e2c1f98b3f16f610aca6594c905160a4c5b48ba9062203bc23088bb11221da417354cd918a253aa65cb3f0e3e0cac40c90cea9932dec2158bb1065646c439a873b059e03345d354c597622dec21583cf175652244b088c529730cac23054a99732083c5d754938872524ca5c833708aa51b4238847723be0f3c1fa881b17162ebca648bb116f652a43cd8433068a256c44f883106d20d9c3f28163046217fc30a82cb059253145d554c985162dec2268345176207e43f3865f086622bc4aa88c6a98f0e8c0ff82e0a98b4d74066943d0b79530e33f94c181de080aa5fc2c9297b1bac12754bb8c4e49b422a868310261c2c91b54b9a92652bc21c881d2862518c22a868308ea204c9d2871f17162cfc5b494b784aa428aa5ac369113e256c3f754b3865a1e0aa58d1c10fd552be5d7820d14e1518e21c833128c552b62be85f4a9571e743f054a98cbe231c5bd54a784aa0e92a52c6810c4e1a8aa51c4e90a85528698e852ca93f05f41c6549d874607fc174549b80ea00aaa4cc42706ae50ee35c943aa92f15c4353549587ca1e748784d3b8fda1fbc39d86631a75524ea3b8ad2a92310e4a36548f80d60412a46c95f291723d43475477836a0824a41948528ee4a22a44c663118d521e1c0875ca8ef51dc5d75485840a29c2a41c4392511520697c82aaa8ff0d1412a88b1112e0b8aa3ec43b28c951ee38884c0a8f310e4a3bc33728d9489633f8195095e4894101486590ca150aa3ad193118d51ce058873109e151c61c88421059551be20e82caa8db115440e8476a8d7198c3cc87eea6ef4ca43859376a8d3115423a546791fa165aa32c33528c7114c23b54618b3e195a2eac4af0ba9516e340945aa8bf18a4a2ec6670d45516e31186a290cb219410154598e1209a2a2bc89b11ed5156418895aa8a7011404f54518e221312a27c8b912bd5136377824aa8971e6c417544990621f92a23cf8303fe4032a22c4f10cad510e16482970ea951062dd85b7287f0144937543d8dce1ecca1dc6c70ea9463622883f1231950e60278248a86f1b9412554358496092435a800f04d550ce03d922ca86311441fa8474a7471b749d14a5394b6294c0778a4ca85f0114126542d80b2044c045542b8e020972958d3a3023a4ac2a14c15706ad09be03a826ea84f046c000542580920362a11c6831025508603b93b891f3165447c45a980ea16a2a0fc6c126ed125e01884db092d5076025824ca8371bc4029824ca7ff1bc49ff5419874e505e8fc85d2a7e7013c9f95415801e093aa09c0490311002e0ff800aa82309ac8dc933aa81f240c2e7540d809a1292a05c6f100a612aaa04c45123bd501e055925ea80b1b1c35b87b6a7bf0bcc9ef539f805e01649cf5403809e0e1c9b9540186fe093a9ffc053095117762ee85d70cad4ff62848656a5bb146496e53fb8b5a49829fcc6e312754fde0e4808aa7e301449f8493b809a24ea9fac505121f23a448753278df64c9a9f9c6e527d70df412753e980f648d29ecc6fb005e04249ec53e78df200bc08f853325551cce2758732a7c30d2c1e353df82720cea9eec70707254f6616f92b7811e4adc12e53cf8dca4d529e1c71504d5234e02c937911a60232943c1e3250d4f06022809ca74700e4150928aa73b1a742ba539191fa24429b9c6ef049d4da632185f6a6631ad49155319887a475a985c0cd0a554bf60be9198a5f7067c0b046ad8dca093210cc1ff014a0a8401c80610442054405c8841108e2124425882310de21dc07886ad04320c44945400b80c2212c42d800b01e14b7e32586a0a4eb078426344978b22125a925c06d0139482602282cca3e34cec135824f237209328ddc6f1049d45de21c847120c71074167505b80de010409d809ca0a70af41265051808a0922825c0712045411e01e847f02a2472c9c3503d8e3e45da81dc8cd10b205c2811c04701393f96021809c9fc701ac04e409980d602627efc041013914c645283a68a5714ac323853091071c0403482db0a66220a785c03d1e1509be17c870f04dd16a617c92748b4316a42d04f4b87ea11c215dc2bb0e563d2a7eec45108e53f6e032937905ba4dca7ecc34b07113e96389826a8b6b16d41c54fa386a64b627afc29b0da13d660ff85cd186d03de16a80f69eaf16d42554f558d7e1d527a5c0a9053929763028a5c81ef018407b4f498e064d2278ec6d5014a00ec15280bd24121252788c6df250503de0ff80f69e1716442494d3f88b2109a586c46f068115ae33587f8832f199c2dc40f38cd2149a006c00d01e601bc050809f008205245869055001a065c079806f1f4a3d2c9088f571eb64cc47ae856a961b03cc0378197001a3e9458680a1013e011c0208107242241540a48f112662) (ReplayFast.packedGroup 6 0x10c43ce8461117a2cfc446889d2a75327e1e788b1073a46f464f8ced1a4631b4981c79b086a1cf43f6895b12ba227c447953aa37b0e749818b27089256041ca88b12afe53745aa91bd1761560645883f8aaff0c941958c4aaafb1a0431386a0a35746ac5cc50afa15e5134817557b88aa2074aa855478cd6551aabcc6810d4555de3898268a9fb197c46354af8876115440d847692a30a34186895091632c9ca7e88b1295d55d6119871f2abb0f94aae9068aae31c7c11983e52abb47bc237903eaa9b0d0c21348b191620e745aa8455103a5544a5d8bb12a9a1cf45bd879b2aba4a12a5dc81d087619ac3fe94eb2ae252ea8cfc7f128d619643328bab174e18a48cf86a0aae702dc7a355718876207ca18488b9122222aab5c43b0ffd556e32285f6a9fb22c41ce94fd16a9554621b83f708e9542e03a8266a9fb556caa8956b28625194a8594fd08aa49b434188130d461c2c31387710d8e4ca2ab7c30f051a0954171556d851a03bc173550baab6554439e950b12ba24e4936946d0ebe0c1c3be550b886a1cf4a3587f10fda1e543cd8bab0c52542c5bd556b903a5542ab4c4c924220f12ab3d01503fe3e1aab2d51712b555860d283c6aab75544aad93a708da5582a2ec62928b9558e34186a2aac31c7c21b8b3f21ea0f945bd5543aa8654caaadc46908d61c7caaf8b3eaaa3556caa88b54aabf0c848675551886e2dec21d842917621cf4aa8879b2abb256c4ae889f111e2cfc1f2953aaab72d54aad87350e7a1cfc5d38bb1103611eaaadd55b2a9e2da418795592a9a2ec4aa895330ed22ea2aadd55b07ee0fd438f83cf174e2dec5c58b3f08620d14119955d176255443cd91eaaabb08cc190955f08de431caae91eeaabf45e4834955d8e9a092aaadd55b07ee2dec2188baf167e158432e832104661e0c49a888d23260aac463828d1762206ca328b68aab7553c5b4830f175e1584aac954d17624704aa8555988aa555e40d8474aaab206c3fe55538d0a49aa1b5c43104660f941b555518e7a1fc432f8baeaa9f114c19a8470aa9b10d45d8554b8dd60932432c44f0ed219fc27480ef10c95526077945785ce515c2a1552588a65492aa3c81f0ffd55161838476a90b19943f851ef864247ba569c78f285122c6593948511620e745698b55135e26ac22a8917103a49b43418bb10ebe204c21a873d0f7a551432c86690cce1fc43ad8bab12b6186c3cc8831230a1f843ae83cf086e11d2aa2c39d16aa2ec439e8435164e1a943518ba90a8e15b433f8ba70eb61994274891912a6255418388ed0146150c9b281ff203d550e3af926ca71320749c4554180f2099aa63c6eb049552165698209175d22c6a428ad2882311340fc84111162229c44b94c6aa7f219c44c553d84aa0b828f5d1eb06cd516e333945aaa770c8411982ab2a7310341b35537868a0f541b355358e3e42aaa99c95d2a6324e43be552f8cb61854347552d84961bbc3758800aa5708cc83455298c361f82a93c43b10365192a92c33523bd0abe146830f055d548e3a186650fe5548633289188a0b13a4282551f8af618142e9551d8d021a92a8dc6e70f6e1b1c3ac55198d06205a41ac835129d545e47e859aaa2b098c9765513812e0532a88c7270dce1d527a5c4511e95543e3cd94e6873b0e7459354b78e3e52daa86c8f51299541e0f98041249553e622a8470a9270f3c3f2439da9260e745cc54c98cd61104341881908b21ffc40988150e925322a0cc56d0cd21a828dbc0c929f134ee149833308b60c021cec39d29264a24a548d3b236e50645bd879b2a0d52e61ef94b8aa171964331866517562e9c0be856d25be16eaa0cd4a9236e1e54a0c8bab0f32541ea7b8bb0a833541421e94a902fa0e341a1834b283146de3ca862917561e743cc8b7b176210f433594ee9a77524ca548449073a34ec2ff95072a0a1c7c87a87e5129e23142308819236d53e6061802a9a770e741058a712a0a2ea469d94f9066604e45b4871f2a1303bc7b74d3b8892524ca5495051a760e74a83d505060e53e2a82c3eb167d5406326852ca9f32cfc38f832b215513d627a8596a9db14a4a41c6e9095151de45a895ea83350645c5439fa3921fba1ced4932952524c94494ed0416520c1e7947729f20d0c202834516f62cfc1ce86490cb2199c5d5839f29fb19ac5d8439f889a1e643f78961118a11841888b6908b646d21cecb3f079e0d145bd843d14e226b41a38227080a113419584611176230445f8861111220c4a808ba90cfe53f43ca87df073e0e741018285050e03b40748033104e540e41d808caa0317fc31387e30f8a2eb2a7fc6630fc251543f754fd8656118446089391a76151c2b68783174e1cd439d8801176153e6a769483079e5066105844d14e22cfca0c832b29f215b45d394f7176246dc33294fb8e7646be23091af0fe153e62268d3ba9ee2ec48db84610d0622f435091930cd2199c69d87991755506622685ff0c4e18a45d68bab0cfa06543e2857b283153de33594eaa9eb513c27f54f389d213faa78c9430fc553be40c87fca9db524c5cc54eb8d06206435154e9831a07c2a73c345296b10cca5a4863889a19f40ca87c504060e9c4538862a9cb1bb425354e38e1e09a2a2ec68328b9538603a8300a9af20643ff5483a9262e648d583cf2926520c1838333173252a49448b6929ba)))) (q (q (ReplayFast.packedGroup 6 0x495e38f8dbe992f355c02380450086560c6c48703234635d46bc8d810832192421186531b1e0e442df8c969e3b3c746c48f1d24ae48d46c152579e3a283427d92b71ae6362438192572b46133c9828d80ab4700b40898d8900be023c41d88c9247256946bc86d72b45569601681fb03fa490c0278d811aea23e48d18d8ea4af362413f92571af14ade01692b71b0a134cac055a3ab064a2c6bc558180be07f408282f91af609e43808a0ea56f560402f802d1c360b5417c8d7b04f21c0412e92b71102360441e8051011607246ba4f1d941a13ec016871f2b3e017c78e8da51c360b5417c8e0304f21c0412e8a0f10f6133c91c8e370476014c6f64f1d823a0a9401680a51e3a38dc0298ded04fe08ecad0c875108a02e278ec11d099e3c72acfd3b91c855676a108e42ab2b21dc41e9426ab1707f417c81049e3b13f478e51878846194c136959c941b13ec00a80170832109416786550c9e107c32484230ca6461c50682fd2b16565413f82830eea37c472d8e2b0dca1c2413686d12b3b55fc3c955958832109416784fb0eea565264bc59506c6325aacac6550c9236346b882a5008e14bc71e84fd16ad562e21284fb08320b3cac587752b295666acc8053008e357aacccd67008a37a2acac6550c9236346b882a5008e5652ac5c425083e283417e830109f600b4ac595990dae1dd472d8d8d0e124f74723805f2562133c9828e3cab17109420c82cf0caa07ec32481fd248614bc0fe81fb24861dd4ac5559b876a4c42ac5cd8d1c7a0a94ac555998eea37c2732c1fb036a073c0dc8de71b920ed40d54a0d89f6106421282cf1cca1dd45064daf80a236baacbc05b0372066aac4c1fd2b112836ac186550c9236346f895971ae2011c2978e3d09fa31341388a0cab2f09fc59a55958a5e38f4ac5c4fd189949460828da89ccb106421282cf0caa07ec32481fd248614bc3ba8e3d1b1a381e27e82a516ad283670392511cb5280616d8279188d27762f083c689f7106421282cf2b0a283420c8425059e07ec20f81fd09f6562c4ee82fd045600acac1899293bb560c0fd81fd1402277473282db1c0a4efe11593be93bb28040fe810503f607f4ac7822b0056121c4ee5583ab2a560c6c5558b89f6283420c8425059e19540fd841f0c9207f42978487005608ac17e8e1b2b1e2804aca958b1b15565615082a51bdd563eac782dd05b2381aac7c6550c9e19243298d9705b636a270dc1fd020913ee5068419084a0b3c32a81fb083e19240fe8e191afa386c6f284fb054e14bc243802b04560bf46fb8a0105be04146cc4a0d88321094167865503f619240fe8a0d1c3235f4ac784fb0a5e121c01586c50d7a1c6c70b44fb9bca0a9c0fd81fd09f613f4707848700561af4253558f883210941679584ab1735ec6b98d7905b20a8c500558583f607f4aca4a0dab16106421282cf03f607f450682a3054a56546bc52b780d21c04ac68d57006a133c507c1fd020a47cc16a8107256d2836ac58419084a0b3cac2865503f619240fe958f0a5e283427d84f7141e5634ac99595849a08a435d802a941f106421282cf13dd13ee0fd81fd1412282c01544f7941e13ec27b8d80941f361427e8e32941b10940fd841f03fa0bec50089dd005628344ec9595141127765078a0b13ba56560778d9d09fa35ca4f7c1fb03fa27b44f7802aab27564c138827f1ac1564e6f082791abd56466f682711c05563e20c8425059e07f40fd8487131e00aaac6c13723e5562e20c8425059e56140fd81fd1b163814ac5802b045237bc150827113d9562e20c8425059e56147028d8b03fa121c2448e3b1c8a00ec38080692b1a37bc15086dd04e24a2cac58870ab1b1aec126558b82061abc99ac25d266a369aac4c13701f956160fd81fd045600acac286bb0e1e1c6c72c55858c921954243852f2b0a0a8c50595891b121aec94155898d76121c27e9587a50638daac2c6bb090e56141528a0b09fa09346f45585849a35e2500c1fb03fa28044ff802aab070a8c6bc5581820e47ca93dc66f087e49ea8dec217237955fe1bf824aaac31ba437385b6aa0b229c45f54eb8e5a195aa6ec299060152ae243848b0a4d52a632e8504a8ef1e943d586d0920f1b0435a87b6906720cc48342b18ca219342fb42ad8562101c156528994de46f61068b249c5f442c77584cf225922c63f38e2e873b22c41ce9288a357198c3d087f3254a181a64fc72909e1181e2bd86070b350e764588b27073a52a2181c68510250bfe181841d05fd246632e948d123119061908782873b327c4588b27073a1902717d4770fe133b63e79560975303741014ba787c252aa320d1ab17322d54676844929ee18a45d58627175a15ec33e866b085a07e419286831032348c2b68ba9174e13a433091bd16f60f842308e2f118a19028dec43f0ffe1ff437387590f4a1afc3938815101e11643e9519f88b62052676cb9917622d54216868319da2e64224950512c223145cc8b55195710b41928460993f22c4593839d079e327c5d88b9916aa2cfc341844919560c7423088bd232633b6a358bab0c52199c351873d233d327e59388b1193e19ac1ac94dd29d6206431381e5175a1c7c0ca901c993f22c4593839d193e33b4691c66b0d0620643524ced99da46ac5aa856d0e7e2e9a676cb990cd653ac22483cf0c522d545bd8bab064a) (q (ReplayFast.packedGroup 6 0x210c5068da5141e041417c8e02a44f017c269802f03f607f427c8e37248637b413f92b10d561534955411d94021b6c9138e4b023a1ddc72d411d8db628049138d6d0256392c6c4811d0caa192498685291c6e13e42d4814714e54c369138d8903fa07ec50086db084a106492182c91bda0a846b6812b2842051c5335227800e1b7c08e87150e31387e8f385f69c3b1ddc6b84e0580ba4e5c993492b854232a208ed235095a280436d842503f610640fe8d891ada392c701811d04f21ddc72d892b1c6e490c1648ded05422a34ace81469257017413c811d005e13e426c808f107620e44648103092a1aac495825d1c0a3692500c6db1c3a1c7c6c48e5b1ada2804913921f1c0609e402e932710f648e4915816500a2013c71b8e1f1bd9489e500871f1ada1b6c6c4811d1c3a396c21281fb0832107c0fe8e0f0602369416e922724860b246f682a102862a7a913c6db0e3e35b450084251c3a107c7078301244e36246d28e5b1b7e38dc986921f1c054c3623f80a500b200bc11193d9264e136c43d8e53104e130c0a88dd8a60b050c547522784f24f0c7014a018e3e35b436d8d891c3a001c21281fb0832107c0fe8e4314020bf411592bb090e1ba4921851700560b2402892271c0e4b4e72992d189aa0e7295dce431ada38dc95bc4cf0739386e327841f04da205a6edc2831c4d280638f8d6d1c3a396c6c486db140208ac95b8e37099e376c70d8da4a56f1b6c6c48007084a07ec20c81fd090e1ba4921851700560b2402892271c0e394c26a8ddb020a3692913cdbf1bda0a8420c84231cba0e441b18b4e9403387438f8e5b0df235b402f86db1b120474017842503f610640fe8e0304f20b6c12e8881107a023c2678e3724860b246f682a11401485e3828816a30f388c2678e209fb70bf470d4f1d805e00d46c04e67a42e1d5a72ac6df1c9b4e0c3ac4e4584fe0a0c6f34e1d800e3c4470e4e29806600bc6bc4e1f84fe4e8a70ec0071c3e374436d8d891ada38dc017811d1c5238746f693a30dba21dc41e8e3b25624e7c02e8da52b16380a71dc4cf2b3d38766b68e290dd6387471d86f50e1a1c3c95d8e03011e20e45078e449c771c9c3758e3b0ead3916081892b1b4938ee11484190c92108c32995850496005ca3b86d125a61ff2714c72704f209fc1418e031bda389c115870f0dd656148c380170da1387e003842508320b24375839d1c3b07f40fd9243277238649418d6c9c33561c26792831c85383e212841f03fa041491383929ba31ba46e84e078b56128a702c2d51c3504ae095811d1b0937be0a691f29bb70294086853b1fb5374628b80928977017c25d4dc183f6013c0c14db38e4e4af26d3c6bf0eb1362e0ff8ac49adf07ec2f181ac992f090416448738dd2215e28b84a68db71c7c70b44fba696001a11dc5290eb105960fd81fd26bd02e60a380098e3a109420f81fd0e061c2417e8104800f13ec00480071c1e014c0238de51ac602e413a8e1726ce37da05cc419084a0b3c27d80091c3235f40038e0f0172385c0298de51c3235f411d8877107a21c408180511b66011c6b1802d02ca4c1470887090e0a017c6fb8e1f267e4c3496883951b9a38340f2931082cb4d8c9ee8dcd1b3204246b440b9808e358c70a816509aa02e2123c873011505960238d6300a236cc70a81d100a63794153864f0ca6059414082751c2e38346fb826d267a387c2fb8dcd0b962d720b2d5950475001e0048d7d1c3213ec20c8425059e1954324848f0daa13f42978165054e37940278db3091e1924329800704961bbc70e85bf0b2a2ed205cc0b91c2d001e0228d63048e001c2678e1726aa3842003c0451ac600b424a88cb11a2211441f86db0236023400380ba8db7013c6d980450392358a258c6ef2afd05963248655091e14bc0048d7d1c3213f420c8425059e2d5a05cd2351c21002627d8419084a0b3c32a86490962362c36d852f1c7600246b780452b06215c72280b91b4e563472684f9099632a205cce45008a37bc36e82210086370423f802d014a04340328a670172025c42088491592208c43b8165047d215e25892351cb108660db8218801312c420c8425059e13ec36d8e3b1b1600b46e88def009e396471d8dd11bde215c00484cf246a391242bc6e504f23812004ce3b1ba237bc3728dc1192e20ec41c8857020600249e78e451bb638169a08e049bb707f4380892b26690026372800900be017402d8e451c0a376c383925526c6092c7148e5506b2073c9c24c97823a325c6b4808f1caa376c02f93631c89374608e827f274621dc41e8e59246a391402f84cf011d1b6e6c5802d00a6011c02895831bde35bc6e0827f023a1b6c64b8e551cb200b46b48ddb26c6391402f93f69ad3016c0dc808a992f0744a13942d09aa369c72293dd1cb11b6e13f883b24724a2c11c86db06b239647338d691caa325c9a98e449ad316ac4839304992f13546254a0d814a043405e44b19e3a106421282cf09f6283464b82a50caa1924258848f09fa14bc5ab44b18832109416784fb141a3c746e88c97054a566409084b114cd12ce38f8d6c89634ee46b48231054a0e740a18e1b16b20b5417c84b309623584ac9825d10f208ea6e8cc97054a011c0218e072b3236dc0908a67012e2cd4564827104fa06dc6fd8e211c6e4cf46e84e078c921954023852f1c0d) (ReplayFast.packedGroup 6 0x1aac6568e3709f23622355c0b9097613e465484cb1c8512ee71885331c79124e14f84fb0976124a27dc0452b0912ee6c482a10eee37c2249cd8505424152092c0090e1213ea08ec16b2355002608e86fd023a1b6c2498419084a0b2409280092b222cd4a1086550c9e19243298d8305424f8a004c009023b109436d8007083e0bec08e958f1e92051e6d282d91c05047636d86ab083e109417d81250832124c164811d0d8a27fc150922b1bd5047608e86db0d56107c21282fb024a106424982c9000219540fd864903fa23542948147005612ecac88c47054237b225dc6550c9e192432984bb246a20ea46ac1fb03fa121c023802a907737f413893e28d57107c21282fb024a124c08e80010db6360c6bd8d731af209c416c848903f607f425d89f1005512ee32a8649008e14a462c8c550a92315a092c493023a1b6c212841f0d560bec0928d7b1ae635e4138853505b23162092c41f084a1aac17d86550976106424982c9023a000436d864911aa2364294883b09f224ac0928de1278a36543808535014a0b649ba48d9883e109417d88d503f607f4023816500561b2c50d87712b1d23560fd81fd099620ec023816500561b2c3b8958f13fe28741508f5c907737a46ce8dfb054214d416c8c908d5712ec20c842509260b2408e80010db6001c355800910760e74464c4cb1c6d20ee0fd81fd008e00ac41d839c91070a844f7483b8832108c26894831bda394c2d585ad054239746df839106c6280a004c0070dbe002237ec425083e3f6a355c4ad03f6106421181fd1af635e413886ab2526011c0158d89073a13446c3938b26363c446ba8d8f072202e41b18a228d5707ec0fe86ab1b021ba4023802b0d961d62355c4cb110636349be8d888977106421284930592001c32a8649090e1aec364823a892704740fe81fb24861954324852904520004022802b028e001c2498d81092b132c1ce449383fa07ec11480450056059492186eb09261c5c71b449389f2132c51e41478912360c71884f9136904ae1148045005504766ff80010db607ec324865303fa047413882771c9641547128229248601149f98479005638cc6dd8e510b7e16544e0411d800207ec0fe811d045201144c6802a823b361436d842508320b2482a808f85422cd2000c6db084a107c0fe8a01023a00046b58e410256023c727849305fa37fc08282db028e368429d8aaa89271b6c500811d244e1c240478425083e09ac6f78300811f001c36d8a01023a3c4491340018002023c24a854d092502e605c8d82892b07ec0fe8e2924863c72249c08f023a124c6c184d30db62804095800109e6001c91386df0832192424a86f50df21c0437e8d8d1af6364439395810456200c3aa814712e6062a24ac05f255612e413c827f050623646bd8d791afe20fc9f9933d011a35d40dc8d7689271b6c500811d244e000427c8493000e1b6c3bb8f111c79124e047802f0db62804095800109e604749138007084a07ec20c81fd24860b249be87770aba37c4723827f00be4aac35592b0811f000427986db140204749138007084a07ec20c81fd1aae13e46b3924305924df470e4001800e1b6c500811d244e00047888e1c8003001c36d8a01023a489c36f800109a61ddc9418e4680031b6c500811d244e000404740b98a663632047c0070dbe1b6c3bb92831b19000600086db011e09fc20c842504620b24625408f800200bc36d8a010256047491380070caa10940fd84190c9e192432981fd011e0b249f1805f01720a0cac98e45124a08ac99e826d11b237242fe8df3107e17340468a11196239940158daf252502e636f93e72669023e36d8a01000e047491386df0caa07ec32481fd248614a40478c7904f24d046fe408f9402000401786db0256023c46a88430181023e32a8a010c9207f40fd92430a52000436d812b023a489c003808f0506195450086490a52001c36d811d244e1b7c05c8a96811f017c0fe81fb248600bc249808f268e125496584b91f2a37ea24ac5330a6a3c4432a84250c9e107c324865303fa0bf4928408fa7e6017c468883f011e023413c9347036a07ec6d881b903a2372c7009365035a38242e186fd0975124e02f81fd03f6490c0178e21168209e46fc88c91076023424988cb108a28346cd85a90eee38aa249c1b503fa07ec9218e21092a124c355858b097637042e18db5035a06e46e748c99192210c24a8a0d0d56366c25c85a90a6638aa000c02f0db62804003811d244e1b7c32a81fb0c9207f414f82a1000220ec41c88c9252a4c3449292430a524df40fe81fb24861ddc71e8dc31c5623e4abf8e6a924b195432786490ca64f8c6f3805f141e4cf41368dc9124a37ca507c05f2b26283a986c6db05422804003811d244e1b7c141932727ce4c3499ad2831be1283e6f093cb0e02283c6ca530d8caa07ec32481fd26194c9e150865503f619240fe8deb261b490c2948b4080031b6c150829f140204ac08e9227261a017c02e805b1bfa37ac6e99585267a013c7118db90506073c000530d8db600bc500812b011e0c8436d4dc39be238ac9f98dc2a44f19540fd864903fa36246b68e4b1c8604ac2699227261a0a84993530d9b1235b47258e430256489c269865503f619240fe930d264f37b492193daa61b489c02f84d3005e07f413f93e7011e4ac472d883b0d56))) (q (ReplayFast.packedGroup 6 0x122426381e3017136360368001008200240b287189b17195432786490ca63844000827d09f64f8a6b3cdcb04ee09cc6e6868d1b9127be6fe82771c21156e6f682731c0504ae32786530ab607b40f089ef025608ac13688d50bee4d1c90880b8955b262410589a893d3147c96d412b8ab607840f6864f0ca6359c09586df1c3e4fb2095c9ef1ace1224095855b03da079c212841f0c92194c6bb8e5313d216e471b8d8d1b1628d48f993b9060a396c7018dbf1b12369416f859102162ab26c5cd8b1ca536360a08d8b873a135c72549e993de156c0f081ed0c9e1924003804711aa1a8404e839d026a18746ec8da503fe27a26c2c12f026a00026b3c71f0ab607b41ce808f000e390c72984d11c9527be2ad81e103da01c404a8d7d073a27bc6b38dd51bae13446e94d678ab601ac0388d7d012a27bc6b34d7d8dbe3c448f38cc69a7314ec7ac4cc7883e2ff6327881691b30b7c29d8cc717f9156e2ad88d900da1c7c6ec48d991b20004573c041013d13ee16284fa91b323642ad8425083e01ac037807100da364c6e58dd31bb23c446ee830505be14ec5b648d98ab6193c329871f11b22b9c6ec83b91a7217cc9d580a1073a0504464ce4b1192390a69cc55b0e3e37646b78e530142027c1ce8141008e392c26b8e3695cf07ec0d58dd891b307ec0d68dd88d1b01146ba455b8d1a34e435f87270ab6003c02080011b0e2362495c2111495236600780410002010c02380a1073a04d419b922b140223646be892b15cd156e2ad868c9a731a3469c855b801e01040008043008a011c2ad8d851b0f05040504d858caa10643278649084614a4352846f0eb610043fa83908ab7003c02080010086011c0508141026a19543248529073a35f40db8ae70e3e156a573c1b71b1636822adcda503fe2bb42ad8ae69afb36dc6dd84cb1b724d346df4d3981421a3400780410002010c02280470caa193c3248141066e14a46be86b50eaa361c3fa86a50e3e10041ff927b0c6636143888d389b0b063420f84231b09361e20c8423258d36161e68715017135f63468043008a10642118d7d0dce4b1a6bec41908461d549638015002e51dc200468d8d1a027a004c1fb03fa00226bdc1fb03fa1b24365802a9acf392c6d28e43125f14d40ff8119150d1a360388d7b125e359c38f868d1c960e746d281ff1c8614d42658ae91c6e20ec6d6468d8c9e19243508e4b1b4a07fc72981c30d1a2bb26bdcd7d013e01bc6bd4d838b9a337a6becd670dd635d46be824c9b031c2c3b84d7d858a4acc0004d67814204f40a0800100de35ec375824f06fa359a6bdc71f1aef564470b4d67814204f40a0800100e201bc09b80070c92194c3758479049e16fc6b392570c661a740db8d8b1b55359e20f842505f6000402b818d0c9e194c2fa8d67044635dc6de8e151b460b640db8aca9aef0d646bb8d9f1c6236e46c180a5208d35de6bb8db71af313341ce4d778b9206f456d4d398ca619242dc864f031a17d46df8e371c8634e47294d75857e552a6b3c6530c9216e4327818d0bea38046fe8dfb1b6234e62e48591037a2c5a654c13923e53246377940092b31bfc4ac4c5984e60e5c5ea4c578e3e3962625c6ed1c0d2aae43c928a952f109420c81fd01a6035c02582ca8973133c25c4a35827a3f7a511c1fb03fa08ac03e802a943f0bdc0804a1b89a60e72508c6550c9207f406b80d1009a149a4fbc2f313ed04ae0fd81fd0255283e31384c0940705949154a01973a2cac1038ad693ff003c08249f783fa215e03a8104821b215c08649ef800e01c405081ed011d25ce70182df1cb524ae29b85351c8d249603e93c291f3107c327881491b3195432786490ca636846d485331b3d220e29a8c5890af298c1078a7a907707ec99546fd9c0609e470b46ab81f61dc225dd1cb02dd124e3869348843307fc5434125800204946be811b0216358c0358d98824b049c09081171aae01ac6b9410da5122aea05cc39d011f38dc0928e4280131aec35e802a800f1ba402388568003000400488d5000d002638f8d890db6109420c8229002a08ac1648ded2b22220a003c71f1b12002400086db000e10940fd841903fa02e4ac68da5011e08641648ded021a0a846df8993008600aa10cc42503f6107c0fe86eb008a093c0b2802b062a0cac4cc89a905f6463499d410d821a56446f6870f04fa086471392551bb104962668e52811f1c7c6c480010db610940fd841903fa263401580450592023c6f640b98e3e000436d80070172124c38f8e5b0db6109420f83011b4a0b7409244938012563400041258e3e396c6c4800900021b6c21284192b124f0c1358da51c86059429d8045059237b41508c908173396c71b842503f6107c324865303fa380c17e82db166e564413b86eb008a093c713802b08f20df472e85bf1b7e165450f4009800e02e40048f111c95002600380090caa1924000822b11aa14a405c8f110b521b6c092842503f610640fe8e3709f2124c244802b008a0b246f682a116ad124e6d288d51c6e390c26585351a71049605c80071e22362205cc1251c961b6c00080090456235400381fb03fa124c3758045049e0594015933b0912463435584bb09f202e44dd44bb891212ec4dd46ab8caa192429489f7065628d2249c6db0002002409284930456235421284190592487c32a86490a52) (q (ReplayFast.packedGroup 6 0x9b207bd5931bee379413a8d6280b7315c6be805a8173014c6ba405b98ae03dc05c811900b61bac6ba82bf009e55fc016805304960d646b68e531b7e397471b81d10b221b6481d849680b702e402d8d6c811b042c6ab405b8172156c02d800f00ea36940468107021223646c4408d81ee046405c855b02563764729805b00fa390c26a80751b4a37b401981c711a6301472d405b81ee046405c855b025637646f680331ca6071c02d864f0ca609b472f85f703b20b4c41c808d09aa0862169d295266608669088e4283b302e42ad81071ace369408481151b12392c161851f01ad04ae0fd864f0ca601e490e83b523fe17cc0d94119817204640958e26823302e427d80f70dd635d415f804f009600b4029824b02324f7c6b68da500b2394c7138d891c6e36fc26d81d90212023441f88d11e1613cc3ad841908460e343fa8e60823313ec00792b913ee13e207bc0b90caa192416980f702321bac6ba82bf0096014c2948e4d09f627dc10c44fb89f635b210cc2d3023235d4029804b001e4ae410c84f99cb6392c6d285370caa19242948d891c6e13e45d942198dd64d0208cc0b901ee043454080b901ee04349a3812a821b2abc6af8d6104e6359207bc2d30172193c20f80f70232277408641198caa106432486eb1aea0afc025957f00a614a458687fd0eb5043632786490ab627dc6b992b9021a11bc3528119125e396c6d28e4b022a0862497cd6b1ae2356435482198a6e29d208cc55b13ee35cc95c810d03ca0fd498a892e821b156c50081e5021a35ac6b88d591aba046429b8218821b3694725892f022a1c54507810c9403396c6d28a011c9535ce2ad807d00f224be6d28e431c9624bc6ec48d983fa236207bc64f083e03dc4eec6df1e2225ce8f3881681ef03dc1618973001e35d416980b913ba156a07bc973001e35d408382d301721c7c2ad807d00ea01e46028d6d1cb636947218dd91c9614ec269937911ae213c730846f01ee0ce24eec075028925ce16980b903f607f44b98d731aea0afc92189dd1c9a1d6435f922b1ada392c50d8e429ae71c7c6b94d7f820a05126b9c0b90ab64ae470d483b80a220ea500c537140125ce05c86e90dbe1bac4b9455b8ab635b24eec6550c92032c29449739b1635b2169cd7309660b4c09c8d7f0dd635d415f804f0e3e0e740fe81fb2486109420f86490ca638dc6df8da51c76133c72189dd1c4e55fc99185bf1cba25cc182859516dd35fe6b984b305a604e420c84230e3e156c95c839d1cb635fc6c585170dd2381c02883911bda36fc6d293231cba0d8c721853b16fd362e1ce855b1c6e4c8c2678e429aff156c11581fb03fa00ac439848914a935ce259800f1aea21cc38f855b00fa29541ce4c058e1e0bd49a444fb89f6389a557caaf050209ec6f04aaf9bf209d46f348d58222046c6b9455b9c0609d46f642d385a6156c9a680b91ad9156e169839d010e02242ad887300a623524eec41f08460f3c13d8e030e2a4c5403e923313ba484a2adc39d269a109420f8e372646380c13a8ded1aea0afc007833b1c7647cc18242d3873a0b4c2ad84b3010e022446a871f14ab390c2678e3691ab1064324842310e6145c3748e0700a2128c38f857707221a7431487fd14aa29843cd8e5c896702e4259455b81721bac6ba82bf00a6092c1a084b3010e02248c383f714950b4e20c841f079e0b4c15f8341273a11d227dc27b1c050b4e05c871f025735b41408dec8173106420f8423025602e434684fb073a156c115806f11aa4d1c6bf938f07120b4c38a8713119205040508d6703c60f1c60289ef9b4a07fc6ec42d3883202e434684230256156c037839d268e35fc9c783890456235493884fb083e0b4c99d89ef1192050451a85750d3a11d472d8da516da390c29d8aae93df01bc20f842313de48426bfc22b00de235490f808e9aef06940f9455b89f602e4346871f0ab5359e0fe82f301f92db66d2810b1b1113ee09584fb15034d1c71349ef8bc6277227dc12b03fa13ec6cd806b1b0a03fa27dc12b0172389c6fc8425083e03744f784fb058635fc0858f11060a38ac16f8a6889f7109420f84fb067527be06e8df9084a107c0a08e251e220c1471582df0a6e2db246cc2c301a113ee7888304817304ac212841f017213ec035806f05f6236404a89ef1b9e38346cd8df9022e07fc16c8a8093df13ec46c80950256108c20f80b900de0f0c035800f083211c46b38d8f03fe27bc0928119022e27a470949ef950a0f5c54148d989f601c4037806b083e04ac20c84711b16280446c8da51c4e27bc29d8e5a91b313ec038864f00d6362c20f842500de0bec095842301720f0c329934b0e0a17f46bb8dcf1b3637e471188d91c5535de32780b909f601c4329934b0e0a17f41ce841f02561064238806b140201bc6bb8d8f9b2e09dc6cc4d8b883e04ac20c847114021c9c20f84fb00d6109403782fb00e202e432786530ee2360438185fd073a13ec0358da50256389c6bbc4fb00e201bc05c89ef1ace12bc0ff81c115d5271e37582c5049913ee0008041013e0004020800902ca13ec0fd81fd138e00ac115871b1aed271e000841f025610642388489155a25a409e839d1b16271c25789ba938f19244c489c72afa36364d4820f139d362e0958d8b1c4502e60fd81fd00da000402084fb1b1a35dc11588d50056) (ReplayFast.packedGroup 6 0x1d496b51c3804a005c06851b1887e1eb43378800a35712740bf9214a30f19b429786510b7d41b67ab80450711414e988809aa08f411ca3547218dc21c843d850478c361e644174c438326063c621503b8d8e1afc3e94fdb8dce1d5a7cac8ad129d3d86116822b05f93d7e97c87ec9ebb1a1440b4f21a15a40bc1538f209eaf0e24735824c9ea31afc3ab4f499e3a01e417d4f1d86020bec785c70f26753b1619d84769d5319b49204e778b0a195a73ace6b283a0e22156d52125f20ab2739c95528d539ae1c486ef0719399697c87f29cbf0e2c213823105160aaa6d4c38b0dd636a272dc43528d50ab605b87430559396602181829ca31bac8f64e4f80e606aa726c18d04a6389a725c7c50af618140ca85d29bef22446fb4e479c4e3e941e34e458c8616e2720c703242d38f681a94d11d7d38ee035806f05f538ce0d095149c633b1483e827520712c261ed83ef161138ae1418279210138a613b8ea89c4f0d2c1e14e25a54a1faa711c7b10715388603681aa92e74a0c4b94e1f88420b2270ec0410135386e389807504d5386638c92830e0a204270ac373084d384ea7195771021384618082fb0e1e383e037933a9b3f116c6cf4e0daaee483413380790bf1382621787ee9c0f1f3c40b4e05885a2d7a701c17d071d38063b7925a9b3f1dbc3b68d9e9bff158c6a54df384aa37ca6fec3eb169137ee8e2818a9bef37841734df3a0da51648554df1883a0b420b8c04d0b7105b6035807303e100160b8800502d937be32286510a5d37ae1178da09bd3190ca804de7852e109a6f2c73d051a0aaa6f0c769178137760fb924b03e5376e19687809baf07ec1a691b49bab1e6430d94fe9ba75484a278d6a9b9b2dcc12a8b489b9723ac4614dc9816a14b26e1c07904d5370633986569b7b1ec41c64dbb87d60f646354d6b8cca1d0c6b54db9888e11246014db78e4e0b2a6dac6b526e136c621382970ee136be1ec8c1c9b33108420b84251b312bb658c819515d934665848d19032230723c9c34f0f2536a61c5838d009e09326d2c9391181368e39e8cb29b430d340154d9f887a46d48ec834f0da136763cc95289adf1f346b74d9b85fa364c1804d99a3b23d7c2134d978892111460e4d9580961ab26c9c07526753646213836d0591363e1a784269b171ae435a87d29aaf355c1c84d85884e476414b86d09b0701bc1334d7d852610f402c91c3059135ce3b786d09ae30db41684d6f8f921b426b5c0b70a9e14126b4c2970e65359e3b687329ac7012c8294d618e76158c8e08d5c9abf19442934d5d8e7652126abc42105a133b616682d105260cfa663c44d244932a6085933689f313e470744b3840a12ca557c45919d90476219811c955b152ca544031806235a2357c3e52605018e03186ae950301c451a4a2380d250aa506c07b1add280e21d9558940310d4a9149f789124c1a4f4c42f2361102637584088db71bb436d49c78912288a4a0c43b2a8d24be02992f491b3115493593a91025235e38587d2855354e415448d3a4764d7416444bb887e05f43d6838c83631a0c0d84037814a00dc25d48d186324a6a441c33708ed213e17e8301014e526a41fc42f28d520e602885b3290514863a9847a8813012c16282508757143c290865687530eac20483a88db701447ab46b19cf23da413c8f648bf739d41388e728a6b3d447b082751ced147e310861f0c26350a095c1fb03fa04aa27cc077195112e637385fa8967082453d426d801e48aa089cd6d04da331c382811285a701cc082421980d636120a3caad12d1016602c814700e20b4c50141d1819a1d5202cc05918ae051c9a68d6c828f1c7c02c805b18ae385c6b68e4305a6051c10c81d100023624037806b00da380c6d28dd90e0202940ff8940828f1c7c72180591ada385c02d8c57084a107c72584b300de01ac6d282fb028e220a259c00126ba125e464839c85a7003c020800084db1c0c0894219827a27a20ecc03f0dba4a2a02cc71f00b1074608389e90249071e00f92cc8337083c5624113a696315a084ca6b02d6292a02cc39d0212315c9ae8e1700b6109420f8e37099e13647218e4b0912016451189e902660bec0a38b3680b3136c72984cf1c8600d4212841f001e01240898e3b1b7e396c7078da5060201640e3808b1c0a20e4701885b0e2a484490692330b860e540cd8dd8838f06d40dc8d6f1bb104ae114804b0055044e083811323e63692084c10918ae0e74000800f1c8604ac2698e4a8257133c4398e368213385c000841f00ee109403e82fb024a020402d81092b1e4c12084c41f000201dc212807d05f6124c62b405b98ae016c38f84b30dfa074408c800100fa1c7c25981d10dd60464000800f049a0a7c095824f06fe0df437e807500f2015c00f8125084a193c20f86530db6390c6df8d891bb2369401881b903b2071c08483011cb617f472f82dd1b0507660528e430dd6106432484230ca614ec29a8e5b1c961c9c95e879310061ff43aa84f30a2e02f470c88432a05074670b827f1bd9071e393871f0846194c37e870f0256495436d827f1c8636946ec8ded0902017c08986eb023200046c4801f001e00bc05292bd049e09341be837f053e36fc3c98151274a0b5407a884d109e210c41388d7141a1ac425c84f3247638da095cddb1c2d046602589c68213109420f93a529c2))))) (q (q (q (ReplayFast.packedGroup 6 0x10c4a9d556980f655a2819c27121253a7e74f9032abb32624104897cabaf2c6caeac209158d574e3438d8ca5f755644d250a98032003c06c50718c2a2cb2763c17325f53aee75d827520e136366c689889c5327043cc89d485070a0c83f82791d8d0a0e1418e28a0df3adc837827b2151574637684aaab9f01ec90955cd8032003c06855cba43a17caae4c2752125571e85a84cf2171571686d84cf21c1526ea4d84a4ab8756c477955a3ab463bcaae0c6510c8e562eac585beab7f194432385baab7b10fc40055bb82b2060a755c27104fe3aaaad7c2292b5d4b3e21b92ceab73197c53e55b787b6439aadac013069a05dc7ab55998d0e566267dc58119f556ce32e8a72a85b4ffc15e852a9c5738aca1655b1a226133c89a55af845a0b2aad6c73500b14bee2c292faab5718745b4558fab1e2992ad4c61d167d0ca62c38328ab4f48ec25192610dda0e3aad2c6e10dca0e2aad1c279212d567e3e29010ab3b197432d8bb4a937014ca4d55998d52566434386a914c556662598a4aab2b20c43f1558f841a2c6a839c43f28ee2002570c213041a2b82819d03320e609d475e4e2b9c563abc13b8ecea04b19c42934ead83063d5a74fd0251d5a09c474f502584fe09e4812558d8b7216ec3d784a6ab1748ec1c75589819600aa67dc34d19f5561e375942ea5f70d3497d5585ab0a083c3058ba0ab0b182c5975461a4765182646c37d1919560e32f865d177554e603a95392a1551862dc83870b6d169e2d394609b0b10f46c25581967a083c58d557f8b061f1c2fb5559841e2612aa3c65f0cb62f22a9ccfa52a53116440b44f789ee315aa38cb9b041e2ca210ac43d28e1066e0cd9529164a066e10a819aaa53082456855238dd2128aa8ac41b08260e426dec34d0721305660a83eb07b22f525fccdbd17f1540e0008656aa0310b42178b60962f187c58b54ff80e24f0258bc60b0c2a2c5aa70c0451fc534fe1a58d3ea9a307c41be81f495e72bcc1ec8af4a95352a4a68827305023abaa68d08104ea3b3aa54d03f204e09ec75054a7a0ae3bcc13a9096a93b1bb43d8549b887a01340288d56a90b108420b8390a85b41d475f827b215550ae1e781f4a84f1b042c4541d869a05cc0b054018dca479a6d0d1bd062f29bc1078a62861b0c5c1864c8da4760dfc2de431fa3b23684213431380e2052a186c31f06260c34624431f991a314c18f8aa88647106c40b4317862e0c8a9fbc6c10d6a1ec2711c229045e1b3c35e8e2297f32f5c5fc830917d53c9679282a720654fce33c8918a7db11141d24c1597ae0f6c60a53e78896529a186c309061a2a526decdbd17a60c2c5e84dbd86220c745f34a8d871a1e24194ce6b1b790c8e5468a9f063a2a3a18bc323062e0ca462353e38c3e1f8a52bc3d914ad4f7633a85cea7b70f7455b4a8d86160c4454653d98d9a1b0c3e9431386260c2455053cf8036003c0c453cb8cfa065410153c58aba1e0a9e1c6cd0d761eda441c4551105378e22582551bc651fa441c43911054de644888a329394cf6a0d94c7260214aa97cc3f5014549de32492f900b540e61198321207147b633792770ff934669d294e3101d0eb621383ad05f50ef61de922e95db2bb468c4f2b8dbe47b26aac76f0fa5340e37787b29887310c6aa8d0698871e6c68140fda67a03f43684aed98862bb2454c8a9270539b67958123025239b2795cf2b02363b2a454d37908aa10e423a946308ee0f3c1838b730d522d24a189551172a2e141a2844b04aa4f0c9e288a9074a1ef43e288130d0a2f2a9e2c889112e0a1c08882e4a7874de4a318de116e54dc69b9824f0dd61fea381c011001e03fa0e3c70326e103f60e3802501f91ee637687b8a6f34de49c153a9a89a531c3fc5379a6f2041c21d84550d522d7c50184772aa250c41e7833b170a4e745ca9365169208cc1a28b311782038c7ad8863143e2f2c9cfc685233d4e7622a843b1c321b8436f87faa6f34de49c1478f8f1e0d5a9bcc6a908aa55445c28bcf26f22d7a9cbc2671b0601e40f7538583f22cc29c1cba304162cc29bec831126d4de63578b48a6eb068c03581f4a6cf50e48c34d038f32340a9b2d44d298e1fea1b3c79506cd4d3639e934ca6c70b7c83e49e98e7a27a29afc42f0fe14d562bd84910b2d20a6146843110514d363cd87ec8fe710cc3f9435da3261fb4446882906ba0aaa6d1cda31a9a1cfc65f4da38e76368a290c4410a414d1e2208426a67f0b2439386eb0ea94cf6011801d01f94cde3e286050fc14cd63e28ce29aab1e746aa478d8f1a1eca999c7cf26414b6e3c8858506ad33de99992db19ed4cce1f083d51a210d4e1a983c4a6570d141b352cd8f1a4b32993c4331ab94c36274854f0a854c1e1a883c6a60b1cd43bf53038e6a1e5440052f98e6a55aa703c4591c0d4bd63b48542974f18145d352db87b233aa966c66f0f6d336e39a873f08f6336a965c2fb04a60e8a733c6e71ccd4b1e37582e8a57b0d4421352b38526475c16592b180964aae372824e85d3011412742e585d2102c17252a5913a0d9a94ac04303014a2635a87b2a4af55dca718816a4a3014c8dd428b851622ba925c453066211ca921c2cf0596489e0259372a44b1934294521f87ee280a90bc42d055535ce3b68d72a423003c0c14da9887e36a440040db81b63d5a906c38d009e0e2a8e5c30105fa) (q (ReplayFast.packedGroup 6 0x41bc20c800100b204cc39a82fb05964f1c730563d8d861aec24484870e2e0e74464960d22b925f64be89889bb758dc4e74d7d8d921b0c00b80250ee2376cb2180d31afa051a6edc96913761b2436187711bb6273c0a384392c89376e4ea80370bfe1d7c32f86770d1e248449c8ddb131935f6149845b0d921aec00b843906620b3c16487350eaa58f46be824eac8f206c2905645866251b2b21c5211032206c6c65641864e1dfab1fc6c30d7612242438671238a1c5c52aca551ad940de2458487091a16842d39036ac7b10ec40d8472ac771b2435d848b090e470c294852b2c7319c43ab563792d208344c4563580521b3422a881b08765194aa8943106ae0a72b19c42f1ab90a76364802508ee109c19b829c9383196c4e056318912121c717562f895e14f2b16c0b5155958ae22087fe8a871d7c2a154758d1e51d448e56298d0a4f62b13c3f108e9589622a8426aa1b54343f256238cda05f42df55c5ab8a3b3a282c54d0a09586618a8e3cabeb206c93d55a18d861aec00f80172a9e11c413583370e320934a5454cda99a1f927eec3f11fb9558e0f285fca06f19bc2df502b8f320e7a752d037205609e47524fdb8d921aec24586cd090e123433685bf0f664c4c19b82c3027e3f6c297439f885e0e7a8e4c43323925222512c79914494e8e1a583f108a20f0a945c54b123128963cd8a2493530e440f5838a85871b2435d848b090e149c29482c30ead25f64d4820712f947d632786a29e1f19ac8374e7b88aa57d26acc10b022239c246ace7b02363c3a046d1f311aa02346ac50bb866247d285bc8eb127940c662b91c49e472074ab149af8e761cf450549718ada25c223ec271212d086e34085f4806f26bc36186bb0e2e00dc243821b1e461224047961908f93c8e01b861d139d28d685d9031054e3c8a4bbc3f7259d086e01b84892c12086c26684d7225911f6243847d099a449223ec48922890df636b928a8437122424390ff09a2442a034c5710aea19a4837403fabb2273a01bc6c30d761c74243911312ee005c00f809d090e4e8c85b8137146a00fc35d86c30912023c8f8821b013e093c1ac81b508fa425c79e8f83044601a44c6827721d2078423c837d201a459c7e58595006d4e8e24491348437005c00f8977013a12242439609043644d201fc6c30d76122401f871d226900fe00b801f12ee0274243803f2c12086e85b8141217d00fe36186bb0e3a005c00f8977013a041c24390b7146a04dc10d84872226415c79e8f83007e029415095a12745086e4bb8017003e027424390b7026e28d4083809f0d86415c79e827104fa425c874933b04d607841fa82d52ba6086a79fc2a11e7d42de8a684cb222542ce85984cf216d25de243848912ee5824ad8d5b109aa136c87f56218d0a195ab0fc4cd1dad47de01f91f692ef1b0c35d89770e2e3bca4bbc6bb0d861224b0f84cd12ed587e35d86c3090e1c5c76b49778e2e3b824b5c9770e7a25aab0ec6771375586e2ab89baa95719a4a5556198916123434a96178d36195ab0ac9390ef5584e19a918cac230c543c0560fa21e1a74894560d8d321a4c8e2560b886e11dab04c6c30d761c62522c5570ac22912837c68323890a0e141906ea75b165424c43b187624eb26d3c6b51b4d39162be8e452959571eae38ebeac0f1eb47045605886a1cf432f87f0919721144658498a9cb16e4a7285baac0748ec066941aab7356e4b01900703fe3deab01c4d1288d56e680581ff1ef94fae33386a090df56045a44851a1ce09f485e421b836a3e0c0529447201a0184078885110de086a9c8c66b2b71181e2bd93910c0d29861068a60908f013c9f5400582360724060800510b2211ab00c6a92b3229eaaffcda1270629ea43cc19b15ba1c065988207174507662b684a680c71c04138806310f20762adcc43b2b7157f635c8588a5170a8c9454f1b85463c6a9e0c06f278157ee00784a4abf31a5c2ee55f78dda4662afac1832aa2062255fc73f0e7a2afa948c373285147de36e91f6a44f0dfc9134db1887a46d46d8482d80da010c41645ed8bda51ea045d291011500de0a88036abe70af4a0d4d95857a3652af8c03f047d57be336852eabdb3adc2668eb8a053194432385b69fbf192c34f4eb1ab9a3f7a751d0291d463b441398eb0a05357b4140827b205157b68208275210557ae4678498abd319b42db51f7a3ee1262835d0f920d609cc85255e78282028a908c01b2421579606683370599314639f8c50abc310ec3fd55b9903e1ff28ccc6670c4646626b8c43d084235c29ccd56127321d52ad9c43b103e11daa4fc3db0fc938261a583f3293d23664a38e088f4724e44904317862e577c32d8a7712ca25a4adc95b30c6e18d432c86390876577440d84552ad6148493d87fd0e8e299c53587950f46298c46c868514ea29e430595e510221ef46b78a6d032a0f54af055e592ca25a43af8d7314d20a3418780ef089e515a1e8c3d108c1578e1199054abc31f842e9890912991c1e38384c0a9e323cca7855df8aae29d2399c7470e6557763a687a91001559640d92788f4352243d09564a82b09a413386b52829576e124824b001e1ad499d4e4b8cfa392a27cd42109f14f2e22693ca9acf0a6c6b35533884a016439a8419059d51fe225947e9ec30c54a99484f9ec2213a154c431055122c621788b0aa77) (ReplayFast.packedGroup 6 0x1afc2784a0b826e3f8a503c14901351e862bd86630f4127f602384a4878f3e941e3826693ab51442fa49cf8eba0ecc2dc49c193821cf439d8c94938333fc39f8c9a93771c2470749b580d22d7a4acc03312b126be2be86230b6d266622a8f5c9327108420b8388931b014ca0d9319237508ee11d8b5e9313005c062958892fb3e5c74081b71d1d1b0e3618af507c22bc2361c3e707da318235dc0170dd636ca095c01702560002339c013261d0d4e3c48352891b51c45dc423b963a083c5a94069963a08245644037885652e200bc0170d861aec38b803704760e7200bc0171b1900de01b848d0c4e01a4339471b91fa239a339c6830ce5122614983330601121e341880e847700dc24484870d3a1a6411d4673902a203c22c93d8891b005c4be40d588b2205201fc6852959007e34285f2802f0354246833708721154238871b0d861aec00b803f003e477c4cc824f131a1c6418a8e3d03da00da01fc673007d1c6e06a867300d225ac00f803e8053114438d402587e2491a00fc0d500d21b0c00f845306620a4c24b8d9a803f00a400f8017004a4efa4b8cf6d26c6434a4b5c453066247a24b4c3f114051fbe40d926a81ab19cc4e780d52bb11c6e1f893e08d9b3c0c13a90a28d9328fc364827d04e24202364d0ab04e641d206ac0d5091b19cc6ed42f9918e182ca46429d864e1e0a06ac2f9053a11bc233846d01aa0504ad0898c853b007c0148017004a0be419a93bf01aa050435d824d08aa38644c680290d9a52a42ad83f507ee0d5c14e42f985f24be40348455102a58a4245c45510210be640d86bb0d861c6c3648757131a0be48638321132503561ce80d52c121fbcb1840d581aa58ec06a848b025e1b0c35d871b0fde25a44dd448b8916121c294848d0a5525a6034848922ae44b429d8f7c8fdf19cc2b289ce81ab19cc4e78a452c121b2435d875922aa582403491570eea42f406a9631140e1cfc51e40d5890e442c00b802512d241543f78a0b09fa035479c49698d76005c12647ef802e009415382a31e7242f406ac13b01a919ce034926c853b118c2348335053918ce74b84d3200d16fe06685288a4f41547558eba8a3b09fc1388eae892f0fd492e42c3886e3f72128c81b240d08ee464906e80d301a401b823b0a8e348c12894ab0d761b34161960d20de199c4da89d50e761ec4714918485871b0c35d8489090e1c5c24b42518d921aec39a87550cd20b0c02c906e8477273cb0d806881ff07b40a6408d8aca0e72034c0371afa01a404680ff1b1a1b0c35d868304761c5c12886690d2e25c48aa4251802e009428e86a501a215b406c423b8cd63c3c20c87fe828f45fc8c087d721e903fe04680691afa00dc40480ff0d32363207fd1c518ae03fc4b888191b1903fe24584870a4e1a746c6408d9afa1b2435d87570eb201a46c68d230ada051a034cd7d0d921aec0348251011a08ec07f875708761ff49e1843b08aa280ca3e837112d60a7207fc23b04a255ac07f423b9afa08ec246c6c90d7658e43ac423b8c920234128806908aa03fc21d8a0328fa578414e8371278503fe03480ff139e270404682511afa00dc2ff86c90d861aec3b8961d0e2e18cc19a94650d1e5494214891d13fa464c51287ee81ff02341288d7d006e03fc24686c90d0608ea07fc6c90d8651f43b8408d9afa00dc36486bb01fe376c34189411e1e52ec04687588a3b1b2435d87570916121c28e40ff8d921aec3ab91c30916121cb1b89cf0d0603fc28ed1c50a5e25c462b40ff8d921aec3ab91c3003e0094334869712e23cec07f8f7f021625a2246c6c90d761d5c334869712e24582128cd7d00d2202440e881b091a094440e8dda891b1b2435d87570ce625c48184251903a273c12895d885f3264c39e89d484a335f403485bf103a202440180370d861aec244848d0e2e18ac2fe81e503c60944b18839c84a31b2436186bb002e14743b88335259e050c12882f9295226322dfc6c9103a202401b86c3238a106431593c70c6501a622a8d7d006e1b2435d848b090e01a42df881d10361d5c4d78989238a106462b89710a4e14bc09f8471007e07ac7ed4989939e17fc3368993131226d49f989d4935f35f436486bb0eae273c3af91c32ac625c44c989d52c0a58544ae4971935e285c39f8a488b7f01a401b85bf206e25ae93b898c811b007c00b91c32c76026cb1f808d12e116fe6be80370d921b0c35d801f002e1d5c2df91c32c6e273c333862920de026c38b8d8918ae35b408d896aaac7122c24395ee8b7f1aec36185bf0cce19b438b856f22b916fe03486c904771b0c8e2877108325192034cd7d006e1b2436186bb0d9a121c24686430c9e20243418771139e558c0349637066a549405187b303d616fa034c6c90d76122c24396352ad6470c034823aaac71a0c01f53c78ee21a1401b8489091a5194aa788032ac527f650b955f13f935f69e38d8d2c86116c6be95d3278e00dc36186bb08721c64b1e56438d921b0c3b8563d873a00fc23881ed2c6135f66be86c90d8658f2ae9cd7d0d921b0cae9963d86661dc2ae9d3c71afa273cb1e803709121234ae9803f087211549338471100620240f291c50bfa18ac336856eac7b1b243618419084a016439a82cb0ee2273c35d80172ba600fca92824ea78f35f401b86c90d86007c3b8845b05260cccb1e869d0d2e))) (q (ReplayFast.packedGroup 6 0x25bc19689f493af0c1c4eb8a05065627b20e8c6cb0d7a08b411482c903a256ba7d9c9f5063227c24bcc97913493b364c586c50d7a3b347d8c719045642b4867827121453b364ba8eb390323a1a4bac81b12e938b675989d692eb10ec116822f08aa38b210bc96512ea3b344e58217134926164c289ca9f37114c1988eb292eb3b340838f9b103625d27cdc45510363e6a4c2c20d13093e6e21d91d9020e49dcac74f998d0620527b3c58928893b36116822f1032470c22a843b1c5b109c93b898a9c4707941ff4ba983c207b42fb49c3aab61a7a4ded1412242132c8ac49b78c9247d24d8c56d21d5267e0be8388804f009c4bcc979040e26124c7c43d05a10b5e138909e804f388c4cf844513a21af411586cf04520f6401382d7137a1ec43318799210a410c1cf827113150b5e16b857d0c4a1a140138e23133e0f644e886bd0d9e26144c787b313363e6c1a2820f1c5a272c33391990b6e195c0b194b50cca26c428492ee931f261416b862508ba05f4aac898f13950b5e711899f07b2009c36286cf0fa6270c3e289b7045208bc766817d05ae0e224dbc6bd0d9e1ecc4cd8f9b21f50b5e21e8fb31ab240f2013c9d11c46267c1ec82d713861f144d589bd08ba009c74349ab8cc61e6430288d8804f388c36286cf0fa618a44c2899f13861f1400e8027032a06cc808860f13550b5e4e8845d1ece07940ee89852ab2272c16b8663137a263e0ec8a1c85af27442178e23133e11141ec8f67031a2614aac89cb03f207740f287e708ba1af4115822d0d9e28740ec89bd0f6220fc3cc898f12aa0e7c4cd886111460c1c1a288af07460b5c4ca845b136e0bec33f8ba883b31af400a86670afa4c240ec85b89ecf3d9caac89ca9ecf27447cc8e23133e0f644e884451ece262c4c787951f61263e4c5822b045e08a48db89bd0f320e7c183831d1d02263c0f393809ecf388c22e83f89c4727447b389c3034a26142248e2313360f847cd820f1396262c7cc8fb186560e7a7ccc6270d02198c4de8fb12959388e115822f04520fcc7138413071205f47114f67930a274422e84491ece0f3c1f9899b1f36083c4e58a1d1f323fcc1cf4f9993a219643318665137a26c431494d49ecf3d9c10789ca9ecf170c36286bd003a1b3c7b387b313360f847cd92131f32438a7b3c9d10d7a1b3c1148f67137a1ec4331857b107e1e64302838f12b6058ca8b4f6788ba1b14115822902fa18a41c78683143a4fac8d38141234647b2766c99f138626f44e886c50d7a1b3c3d887d307b21f143cc90fa948f1a0c9f54a158d02188c34f4a098e7a52c216dc75f12e20b7416d8f6693af11544eb49f38b3a4d6a4f0ca47142a1cec50449d7802a08b400e822f13e610ec21389d713c2486423849e1845608a44f049d793e608b4117843b084e192402c873510021b148d189f3002a008c00e822d045e10ec213800101b23b344c7822b0452275c4f0c0f71315275e1148059087611c4324873510021af436787b7003a000432a864f0d8a04bc09e902526360e74915925303c252b4adc800d13c208cc4eb49f39ab227ca90cc3f7013d41ee1f2902e948f1cf439f8a469d4b1c643644e819d4a3a0483d82751d8527ce36286bd0e3a01648ec8437240e11ac4f99219142a1af436787b30f3645fa90cd2191315494e00a801d013d486611990ad845241a24f9c43713e61b2c35e8757045608a4830909d04e2431a796d041215a0a847965207845608a48e291ed8d92262a8e2c6c50d7a1c5a7d9c6cb0d7a1d5a7cdc79b13a13b3600a801d004603440004eb3845a08bc21c95af2b5a109a743d2fb13953a0613f82711d6539fe0e58e7e83af3a1c0e681d503ae3a02743cf9b1d9a072c7434f9b83a607247d94e95a38a3a540df81c91f353a568e28e87036e3a528e2c1cd03aa070c73f51c3820e45b650e8984a1ef1cecab350eb8cd252824ecc73d13b135664e8873d131d23566ac88d49fe70cac4c54fb18d8a007491549e783f219fc4f34f99873a12bc4db4a1d934a082c4b249e789d24fd24efc9e713be038c50e4ecb85be28724f3c0e101ca279a749cc9524a53a162a694a2957f1eb497e4aa7954e43ac3ea90f6954f1f5c3ec916c95472afc551873b154d2c3e2ab8561161d2bc65788e931fe6073c7cc4af195e23a140e28fb095e306ec0dc8eca86030c0457882faa3774c544b540d38032003c06951a9832a0f543e2844d235146de0be9198a1a712bc2a2473385361cca839c30b253541be0ff8f72a06f1b8490050318e3252a27eecf0f10253f6e3e587c70da11aee149848906660bec8eb86bb05913e96341881d08aa204a7bfc49109fd3db621f87fc95571a0c33588131e1e205212fc03304ea0174555825e92eb22a44ba4f5da836561c2954f0f8e161ffc393818a9d7718a4a7b4eaf80ee48b2755c7270e1a1b42747c57b0cea1742714c681277937ae334856d0d49376e0ce81a1131136ce69f87d29b3f1bb44004d998e5202ac27848119022494c22a83f89b0b142c9564017802e36126c6c01720e535f600b8dea863f005c18f4d73802e47b26b7c0171ae533fe00b8d9e9937005c6cc4c95802e35ba427c017109d2bc600b8db29493005c90c4a45802e51da51fc017236d28f600b94c8944b005c96a4917802e245a0c5c01703151b4600b86d08057005c0154a17a456) (q (ReplayFast.packedGroup 6 0x259a4bfc97f040e276a4f5ca2b281d138623f8481010a13824c0c981040e27aa71fc20712f535be6d287828e3713fc38d8596921f261c2798d6f0bfe07e423f84850902120c4d6855d1d2625ec3148627137e2714330867d121e274c26f881911b6243473192591c7d3a4e1038986917322e449e4d6f9ade39ca743c41f08320b6a739d4f713a538b622d82da9adf35bc217847f090626b44d98d5d0e761574a7a4dfb863210bc2a6876912a529161a583f3155d240e51589030ba1243e33186051489098e19982628a03243c2804ddb8cd24bba6c6c90d1ce535ce3e785f89adf19944d94d59903a269a64ac47f090a2c063cc8663254e20fa524c7990cc6165a522c47f090a120c3f3879928ce244251fc4372591097e1d0825e947b116c20a8417079a200c182447d88fa415a51cd0f51e0609ec8514a2fa24a133c8a24a2da15a2c82515c483090a22ca514c3d907ba0f545804a278cd62002510c66b143a1ffc3fc8413087e1bb49729422943b145ca9149d788aa10ec33889d69433426c1d09012940b0a6405949fb85260c124fcc41b23b527d622d833323d127c637387290055005600a91f484c7005413149ed802a429a4ebc01513ad278e00a89e293a300544fa498b802a28124c4c015143925e600a8e92925300546ed4917802a3aaa403c0151fb51ede00a8f0e85b7005416d471d802a2622368c0151b191b3e00a8d728d8b00546b746bd802a3252116c0151bf508ae00a8a488453005452241d9802a28fa0e8c0151479062e00a892881fb005448b4067802a062a015c0150da1009e00a802a8047019c9a1401d80a6324200ac01d002a27e44bc4015802a007607e9206802b47144c58229045603f40e88ff31c7a07840f381ed0d7a0fcc4c58229045603f44e88ff31c7a0054116801d0046027483a8e17217e3fbc0ec83a1219a201c18f843f004d0766514861d0c1e185c5178a2d03b228aa0e8c98b03a227e435e83f313a2289c4c586c51432116c07e822b045a0bf440182291c7a41d486681e107423fba362c98b01fa08ac94c46bd931627e435e81d18642074235ec6bd0d8a1c744f689f114721af436787b30f6e03f486549f993a203f42328e2c93e303f476649ed804e117475989d093c309fc75a49df84f23a9a2fdc5fb04f209fc7a749d1931603f436286bd1f61269632f861d0cee1544a3a49758b4218ba3dbc79b14411d5e2b68d228d97199c3174467887e1eda07ec6c50d7a08ac114846713a2277c23386cb0d8a03f44d283350ee20cdc35e89ed13f227c43b489750eae49dc4fd49d188ce1b2c36280fd134a0cd43b883370d7a050409a89750eae2744115916123063e3c85285371d95274607e89a5066e25d46ac44678d9603f44d283370d7a11bc236846712ea27443ab90311d0e050409d89e123b140c64fd925313d93a1e35e86c5045608a481849e18caa016c29689e0934b3a1c4d2502ba13a3bec13a90609f331cf48154e879d0e009c07e88191a4605047cc898aa057155c32f91969f331b1435e82290456277e38c86cc93b309cc8514743886a54843a194808d9b1b3483449d18c9247624e5c65f291a52224cac3eb2055085e21e8d3e81fb03f410b89d0930b0bdc9364965a56a195a07ec0fd22d908be22d8f9881fb085c35e86cb01fa10e43ab846d08d208ac1148d5920d6262a07ec22f0d9e1af436589950d8a03f422a8965130a11bc4ef8daa930b11d440e8984932b265410b86cb0d7a0cc43ab822f13b2315a4cac995042e1af436583310eae08bc6ac8c56932b259436586c50d7a1b3c07e899501c208344e5881d1b5608ba93bc73d2305494e39e8c5723b10e7e1f0839ea49715f431185f6a437506c90cc04f0b7947d6524921aa3db4c54ae551c38ce220026c2d4e32aee203a1dfc2411af90eee1df83bb084d01860a8806110452ae63aa851b8a36361243ac7f5097121163788846847307b455c408b847221d443b8845107a022a8dec00f2459150e06e8542928f197c3cd8947118d46de37086df0ff1457e25384a90a2b145428492aea1f7011455c50e388725192856cb3329122cb2853c1fb147e54ca428cac71636081c59e46bb90a24152131c45705260bec13184410d7628fc0fd92bc8d77110422b82932a66493c35d4fdd8d0a3f72747c6011d1d2afe3128abea04b00f49d6501189aa587a7eec1a5266528de1878a36942b199c50a4e298c4638a27d9c439249500962288024935f199c4d74f9b887e581a6ccc6712bb91b7636e95f09937107464d44f980ee13e2289c5131b3135a63a58d689f23113c9bc43ad88ae0eb2752d5232935379615f942c955710c49a649e9864a27a251bc4351bc928ce8de9382943b1a1492d87331fb528163428fdb102527d634289e3887611544ebc81b1fba1fba4cdc82124f125be2c085b892db0d440ce92ec85b7206455541d1860e3b3416d89d7060e25bc0e889e31f3625b419689f092df0c1c36586c50d7a08ac1168229082610e421e899505f625bc4cd8e8712f20b1c3aa80270cd215b4341814d0d4207b475289f492df009c4b7499b84520b344cd86bd0d9e03340998027147228cc51b87b30e7615343cd915e85b70b6c4eb49e3943a009c4f142db940a0b5418a8fb285b30c1c16d8f9105b2429a502c439060e56bc39a8059045f08b4117962492df) (ReplayFast.packedGroup 6 0x32c61f2882e93c327848164a2b8e3e41d22b9cf811bfe518c3438f8114f228ec2908cb10ae628aa7c0cdff103628ea0c3c01b001e061a515ca79145604047c04fb183723eea7ccc8190a413e4e30b879d0fc90a6e182829b0eb13e3e3b492f69e9f1d3c3a4802a9e1f1da47424a3b94762f32753c73f278939ce35c93cc9caf19a434a86569ba701b40d94a4381a64b5a520d43d248528ee6e98dff14f228ec5208b2f0cd249b440e93890ebe518c5df854716ba038c8d64a4194f2374c6ff8a3b176e20745204a3b9ba637fc51d8a430cd229e4341881d2af61a8c5c18101145618a43cd875d1f2528ee6e98dff14f249b43af8b71176e2cbc0708a3a9c9318a424e85bc9c7f18a49f54dff974229e41058b2e9bbf0f644684dd3979629e41068b2e986f23d4a9749cd8cf227324bbc33112ed20ae41586b298030f943f24a2b945630040728c3699bf2dc45c98255168d32c62b48dfe992b1cec39e8cb098370284a5449c58cc64d7a4cbc161004d24b622489c4922724b4489429d932e12a2030c29d00c1208e14e882292270a7448946b3853a1aca415c29d1055209e14e8826949303943b48a3a94872b6c53c8205165d2906a318bbf1ba62d7251dc73b0ac60c6c4a9877f080e100c8ce4a2b81c2038c66f49eba29e548c88449e38ed2039497849d3886a3e624e6c677186d27162228c1a937f0f6c4dcc2551367420472087190dbe1b8437186e52106421483f90210e761e6c3cc91f6934f1e64a58439f8f360e7a4d0d455293d267622082da932f004c2c44987887e1cd43fa8986932310041e44987872208c490b497b885e0c644a949798aa646224b3c66d0e3a12749ea490f8d0a243a488c6850afa19bc3fc87ff0f52243e2098419131653ac40a490b8882148425195230dda1fea456c6ed09451e4e146947e8abf19bc3fe87f9082a1d343a386bd12f24b64362448588765552241c4590f92205a239c5830f2508b640a88f9082608b432b87290ffd103e3b4844f2ad90a762af840f0d120a72207c9b90cee155c485847311de243c4cb840f115a269a207c677130e1154242848303f2113c07788b30fce103c4e99457103610ecaa2490f8cee242c23988ef090a120c45689a7130e07e410688b312ce1f9ca9389d292171d7c3b48997115a269c48589d3121e07e44c3490f8fce155c33b8485090622cc45a88ef12be243cb0280dd0a0e2642485c8ad134e206ca3e8987041a259a3dbc8030f6d237620e80b2890319dc945447f8d0a275a239c4810906155c29e429d88e6271414e89cd08fe121424084830d0a261c0fc86791216269c22a89a111ba274c40d8833102626fc104897b1366244447e85972aa21e744ce49b39c92178472b48dd88e62714342890b134e268414e89cd130e19e40fc848509061f9c46e49a1853a273432c865f13c6274a487c4810906240e33b853e91bb243448d88dc89c3155c3474473930e242c4d3845503f211cc14e89cd0cea243c2428483120606340ca89a107ea280c4e987e709c224343de895527c2231c4ce49039216269c239829d139a19d448789030fce274c40d8a031cae07946ef490b853a2734456c20f130d11ce4c3829d139a11cc10789a688e70a744e68675121e121424088ad27ba17440c68472915b0a744e6865f13a610ec487890b115a115440d95512862261c4ce91a9134111ce14e89cd0cbe274c21d86590f7a1f144d084551036122c1fa83c90ffe301423949ad87ea280a487c90f12f525fe21080b2921f157c104898691bb1a3c2ab89b8906719bc4f14603808e520a2afc29d1399155612a83a8853b0a744e28a4124da1d7c419855f1f4a1ef42aa89b88abf157c46e86031359237614e89c4906726b42a38a41271219a44d985491371157e48789a7137e199c14e868324da3e9440e875f0f7a1a9435185470bfe26e44e28555890a1204241867b0a7a20cc2e744e1890a12044f5429d853a32544d6429d92fe188c2ff829d137e26b42af88dd11fe238423f848109bd0a7614e88ff11c225fc2ff847f0902137c4d6429d853a29044bf86230bfe1a044d989bf11ba259c40f8dea853b0a744d9897f0c4626fc2aa897f0bfe157c27088ff11bb29244e944e1935a15544bf86270bfe2384270897a8abf1984520897f0bfe11fc242848312824e4439a87950e35155614e8555145628ea2aac29d0abe1554521429d92fe188c4df8a4112fe189c2ff897b135a38fc27088dd11be23ec49b8a4913a6207c4a085210e6a0a744c84a4988fe12145244e3f935a15544dc4d59943a312c3fc4a41921e269a515c54f1481276e275802a917322e43bd497f921e269c4bf881d28b626b47538a2a930319ac40f86a292ff1a0433486a3121e3562481c4850902240a487c97f121e26ca4bfc6830cd225fc2ff89da92ff26044bf8e731303261c34189811c7d32562a989b893032604334862913b71a842b689db130d260664a89be92ff25fc787862713a611fc2408d23103228848838707224925fe4d6847f090218a44c08d23103214842a3897f09be0c9446f89370f021e0c3af873525fe11ea787ce3f130d3b36340924a9d9708ac013849d0b713ad63d691d29d6701348d04eab898248b435a800f094d3a9e30b89be9d27129c4d74e638e220e4a515c47f0902446c89d84a50946003c99849db8416)))) (q (q (ReplayFast.packedGroup 6 0xfc4aaa558793ba1a1cac3861f2bdd561e3f4865d0c3e082459585610e7619dc347891d11ca464c5569587016a364248cc561123157be10489b52bc3120459555dd83b24d1aaecc8f51131574e3b4830f13a527764ee95cb95aa082459449dd93ba56628cdc7a30d1d27764ee8a2b9596082458f49dd8d0a066c3438a2b13ba52bc3f79565066e1d7c4da95d723362b3a4eeca2b13ba066aa55c7a32c2141de18a878293bb52ac3438adf0ac21cec4ee89b5061e4704b0249dd95be1cec56784550d0a0cdc84d8ac7062a095483b89dd20e952ae703875f0cba1a1c56f85610e7652e44da8337231a2b345638433062a465a515c6850336082451594af0fde559419b875f16462c7458d919b8ac252ac8cd956e945728ac0cd556f889655ba515c2090d0e2ccc2b0873b2b9628ac1838337163a4704a904a2b9646426c58d831504aa28aaae5ce070ebe52e44da8337231a556c58d831512a55526187828d089e13a4577c7692a9129865308aeeab73187434755af87fa280aad6d41b287216e2ad0c7af0b79233e46786b2ab130c548185587966655deaad8d5ca8ef51dc2785563aac6424aab6c70f1b85558e13b90e6aab710cc5905559a152050a57dc73b0e7e2bea7a7c73b0e7e2fda122c1d91e9e0b3c1668297144a0914015417f82ee05fc01354778e62109a9bdc81b11054da600794768bf700f49bd45358bf614d270ac77926d1317e1f78c5e87070e0c70a4e4982f6392251fc451147d15ce2bb8572aaab0cc496750258db24092092c1070249364692e829308a60cc4a9984391b2100160178004aa8b10bc5dd5517887e08a43fe54f58aae2e729afc73b26bd538e14a829709e1532633b86791849486691d9218a9571cfca555073885a41caa5dc79b0f322c12a5cc435061e254aa55c30f0efd528e4768f0ea9431144b1353c38d0a49e46c25033a06641526dbc04709551fee78887fa91a736dc3b846ffa476234c165425f8dfe097a9b8c27921453ec613f906892e33ec47fc42d985b225c2966c439057e0acc9b8956b0ff6109c122824125994dc615f82b327864dc2a4dca25059140ce81990bca7874f0c3fd498b88aa262a9e6c439279a0b226dbc2971b6d52060f081dd00aa3f6a181cd81060551fe34288030bf951de00991da952f114c40187cb1b35049602c81250e6a2a5aa3ac79d1881519e0d28d72a8ab10840b08a24a88b191432185f49c0f1a1470352b187ee4ac262fc3dd07ce317aa21c57d281e4fd404d542d852a02caa07c047008616e29fac06d00e252b29f9cb75118e2d8a9f3c2cf268e1d529edd32328a20f229ecc9d523b1273e4e785baa7ab200c2fc447d88fa42fa9e6c41d08ed47ae21391eb0f1e17da4ecc9d921e94f1e82a90e704e6424a9e1c375084d27664ec9068819f46b406753bf86620a4c21c94bf21754eb6321864d0a5d3d5635a8f54a707194c8f551bba84246ea9c0cdef0be54de685e915526d31dd48ab523183f648c29b1d44305994d3632f865d16252ba607080e515d14d1e16786eb05914b6e92791aca3d74b6c21347f3a3d61fca685c71f22152afe3378abe9a13343c68584911a11033e21e80cea6871a143a4874f19fe201c92d4d5f8c8a357a6c7cd8f00553a9625186ed1d494b9640192e4a6671ebc8b653318afa17cc03d931ea61f18545e452fd8ce21b4297dc61517794b966b48806a5b318745d852d58cee13a42a5853ea57b1b144c4482390462102956c65f17494a9e32d8b9ea53317dc2f981a327714a2e9ff82cca4ff241c8d15277808e49ba929c79d14d5492e2178a7c9cef07ec73b5243808e01440f8520780a20622884d109018e009a084c10914ed47de9ff948305a10246149809094b348ec37194a894af295c52c51f587da4f6a69ac6771d0933e635a86b90d6e0d5c93f4ce799fe213a396c72d145302bc27841a9835228a46734aff9b0220520d4ca2915fd069e0d481a7004d2bfe1f683e115fd339e58383e719cd33ce69a8cf90f3233ca8f4c3dd18d1476e1ab86c1267547663229368a38b0d2c1e651ad8ea21d2c0155109a212009a41cc529107214b22cdc7990b35467651280b28b6f49449b985b6945f28bc7815183a9d635a28b6c49b2bd1442651293e4a14f191c05950a5a64650848f4506b80421614a224fdb83463f6a538c1a30bea01c40f8483386a24d1a2bbc5770d0e5804aff829f08aa1a14532883314d625dc1fb906b14d2280c53690a514f920ce2bb86872bfe1154532868507ca29c453e94af103620ccab28331102629dc53690a714d129c62bb8a6507ca0c5c463879b12b620c43f2861d14e142b630e839ca14f1ef430a9084a14b0f6c12a89b32137538cabb8998a05b155c5434577841a1a1caff84392c0215dc229833112ee2c8458d8569065a40b484ad4af166540b6149865f0f3652c439a86851fe6346692190ca8aef083434395ff163e15a48168b330d0a280c40d956513ae34645918b1b04aa15dc84a50858f3a0d14a4f8f9527cd40b61068b1f0d0e57fcb00831b0ad20a7c8168b2107ee11543428b1b20d62c8c12a83db02022cac4d980e50ed241fea718f70a0d71f3c0d28028a063197c33b87690d1e1e8c3c0502d8cbe231c4ad895d106224e458d879b07ca1e043ef90218ebe1ef44cc4ff393ba4aca7edc19f004d3eee48f83e52891) (q (ReplayFast.packedGroup 6 0x58fe5e786652c7e0cac437563f885e1124b1f5643885e19948d7563f9bfa46bab1dd349102d581e1eb91aea9e3025401354bb96be55245e048a79932330caa48d008a87183ca2342e3a9760b8c59882451b76150c67382451b760ccc22083f916920cac85592b31e22581a2a1c24508b60ccc5e08b95179613a42a688a7170a2d2419589f5178e46c439a80590f0646d4499834311da228c2a149f58f8a392c30294f0914f09145ca84492352229c45f8833806e2d22122c45b06660a4c220826301f627b4419924f048a09943b789f4a947369446842e3845a2dcc223831929462e545e0854d0ed22d2412a9611126624fc44888c505c6101c6ef556d8cfe54c60778f0ea9472dcc5e09531170a29145e5867b16e61da42a68b492c222cc449980ef294554c63b4854d08564ef446089392c222d229f0c459248e4f84ab68816a9772f045af8b31089210b42a694bb127e23144ee8b48a9771cfc3208b48a7db0f8465553bd87c223427a3c17302f2009a2a1c3330526116c33d87c527da094c4fa854305f52c3e312857d161d2c4e403847295f30cac18c8c5a95ef18949de46e19c821b8438c42278fca172c3ef4225844a089c457422d95ba08b457c8af695fb0ff40514af795aa03f4936881d16262b7c3af8ad90cca1cec3cc8af70fd6499c4ae83072a612ba638f8a2e95cb2ba457e80e315c92c4e3338adf24da11543418fa5103a1cec3af86a30f7a17fc57b839d08722bd423a8937079e5652588cac5032a2b3a57bc75b01ae2bdc7a34afb8cd6207c3524af9ac7608b456e947915f62be407e926d08aa3e9440e875b16261f1ca2d873d16221e648c2875d0f6210dc35b946506052bee07e875b2c7e0cd457d881d28da516c21b875d29762b7ab1fc0fd15f61d6c9368fa5103a360435b963ea97752ec8c2563fa50645e2b1dc22d15ba51e41168add15aa58e47d2881d0fd21d6c57d8ad7073a51ec8a384af15b558e607e8ade8b3715ec2cd4d8d8af63632b13c241004d48260ec92090299277618e83eb08c108b656e822d13ba2b4227ac1f90cfa18142bd84f493bb277456a842f1aba257449c873b073a4f1497fc32b10a127764ee8ad095eb15743bd49dd95be2b542208e2d15960c640e88acf088219ac40c87ff0e6a0e743fe879529ee17fc9e283d9289224da116cad5045a2bd4116866526be25844628ac508922b24b138caa845b2b5456e89dd15be2b145688ac9085a1cfc19284491596348c40c822d0a8e08bc21f875f0efe24fc462963908c108b671692ff0459277616a963b15be08b6341866b29ee2064743822d13ba546e40a8813283e1c2c6c0963f0fa508b6341866b29ee206421f927b0ffa1ffc31787ab1b4e024c24385d90459277620987fd0ffe546c2d387a913b958fe2ec94eaac770b5456f92ff88b21a0c33594f705b6206474392ff036249e4b1d563d887e0b6ab1dcd81274218bca75859f0ff158be33d84e90a9258baaa4c54d0cfe5522b1ccac707be2b32b1bc1d90599587635e81b0a397587426045078a0e472c38193bea417223490556358666475ab18c6bd102d58a61a58390ac4f0fac56354cba8160b42370c4410e9e1b8440049c7866627b400783330526107c4f689c729955896885914d09b63baa189d22b07260c4ab0eceaf161520ce14984571065258e2788962ab973afc85a84db217d2c2e386932305fd1eee36183e50f750ae615c899295ef292c05b8ac895eb2bdca90895d12722c2c2a68af4aaef155cac449478f8a251a45ac8b52b9547f645d889125ed1c3e6c087710e1e009284ac3f11fb122d6109961d116a066a54bc193202522d66c890950cea183454b91fc89eb13d445a4a9784121a1c4da8b1b07de24645998a0307e22a5a8fecd91212a183433a82090cba1a1c53189b5164210c4abb843b103652bca328307163e2c6c14685610e7e08cc8fe868eac3f064c0c88a8281b710dc0d7867306960fc406d561d83363644b0e820914c610e422a833708e20f3c54bc2090cba425459186750c1a1f142b08a970d1d5876b0e918d066e0824531561d8412298c6c88337295e55dab0dc56f029955de104865d212a2ccc33a860d0ac25234abb560d8566264aaaad1b92aaa0ccc4f680fb04c62082964c29925915826210841707190d96215831d0466485c2068364abab00a4012807903595586132896aa7c757bc490509584122cba6c8c3ad2b952c3e337956112212a5e48f883127c527763948758875b0eb484a8ac4875b277434383ad033610ec40d94652c010eb60cd9599212a2c3c33c868715be1cec1d689b52c0a257449c86412ba90eb64ee833515be1cec02c8b0f0d0a197414992670872024492e8ad7075a582448e868f2a5e17fc56c8d91016a03240618aad11d225744638acd1afa2a5c9984d91a4ba36441fe56098cba23948c98aad118e02d46c88acc875b0244149845b1c0e0eb4927835101f65776aee86c495eb2bdc39f864115e9581e342925b1a7627d43e58d92a12b4254acc52c988ae4b229a1c0f901f6009a98cc42f1665425684a819a99cf110422d83330526375c673864900b254cc39a80c92316200442782430f4a1b12673c45b06660a4c9a19319231603241218ce687c71b0c1f187baabe31e543f255ef92721902ac3c5610e7e190284ad58713ba0cd41049094aaab) (ReplayFast.packedGroup 6 0x192432786d911f10b8e007818081d303a49bd870105c5261ea9194ca922b538c32b4909834206740ec48a5a806093c04b81f6905701e40fa42e385c620ac074852110362e8a171c0e926f60b8a41bc3371e9520ae452882b01d2110406687532c6a2cc407491d30f2a1d4c6dd8b9517822dcc0778769106e24245c291b1178e185c5d7490996e60c645e0876908560d149de88bb1b9a3e42453c979185d229641580e923a6229456e8a451fba381c1228907280a1dc2452c0e91056474c3ca8b3117962f041228b730ed203bc4528dfd106d22963078bae906f0c645988449299a234420382e728922252415c45d05c5204683681ee82e342a40b847fb961648aa0b8c0d9045605c23d2c0f929b903ae1a8817529a5039e07580e710551e1e73b871c8e9b2ee45e08549175d0d9618e830b18b505a638e816884bb1f441e640e981d2549c3a680e9243e03a4a578b5f01d210ec41b846f26ca118c3a683f5079e09746618c5b199210c41198cdb06ca0d1460187ef26ae190c671848523521e5495288a486cb0d94830872727420c0c99a906686cb46943fd425d81d210ec41b846f26ca118c183874d07ea4e14484825d19d6304468088a708960d9467e847f1a09097670982330f0e1d7c3b4881126ae345c12e9351204d1e1e1198431051a378c60e844f051a345c3d280ef08f61e1c97b490997c631ac641844d06ca5524644847f18fd20de50180e88f570f943994787a416224a3a6c0e92a4e03a4a5780e90f56280c21d846f08c6384c5a48b9516e609543c3867108f627443a681af15da38647f447c38f86074c0e08e988f873b4c0df8ff68f571eac4b480e88e330fc41a595a50e324d0438280248f5726d407487ab2b5d1ede22683648f5703a43d58671087654b45c286710876114440d848508f61b9c70c952b16911eae07495270f0d1e966648d172a9234523c3cb3116e652ec5dc45d5912e17543a3c9091279175630785d481d303a45d1425d84ba33821b3c6250afa0d9c3428989257a1f1c94c4733a15650dc8174405880a20da2afc01b001e3ab2074c0e916bd11ce22e823a81d31e1c07442e5925e531c29742a99e8e0e32148c55321a508a633883f3069636a421f845b0f5608a2074c0e916610a2630787e284bb09546414237a83e120a0b4c52b0a5a1274276802681d3112422e82e3064a3814144868510f20b941b58bc1170a19fc1f093ed117622f446088bf10c2223444e8939106203a4101818d02d22e5411b87950f3a2f1c312857d264257a43e3849b257908de995823310dd05a61b58b8510f219c470387cf1fba1d7c5e3886f0f3a08cca9d9297055103a6224836b170a4fb44608939111222f444e88bb11460f845e082d51392117443c8685064a07fc07680e905222e541a2891507461ef43e1925b02d22f1c312857d253105a61a2879d26560da411b823302d2209c43d825c852321e493c87cf034a0a4443742e588ba21e4224832516e648842398b85148a2e541728bc088e748841468449064a11cc5ca84491bbe37dc45d4473864a381c3af91fd27790dae1b587470e9a4af440387a508e50dae33895bd1ace4bf43d5876f13110d9e3d4916c852308cc06e845b05220a1439a8253079a28f41a1836723850aa6158878105521cd42a38dc88513112422e82e3064a21e45e5867d05122e540ca8dbb0f8a32ac45d88bd114623cc44691a9074e547c5c2840d06862f1c8d8817d130e49ea1b2c0ef0ed24f2ca9f92f685c3377ca8291a885132f2c22e88790ce20b841448b851f362f1c302836484531e943db86c5248e1ccc132822886cb37f422e887907e60d2c2248cab117e36a441895f085132f0422c8bcb0cfa117443c8449064a0f849f688bb117a230445f8861111a2274444893910620d94101818d10de08cc1138289050a1e543ce808104a62f1c1b580f901f608ac6f08735073a154c320436b8abe063451e8f7f1b3247747d186c486cb0f8422c845d10f219c419280dd10de08cc1488289050a1cd4040825306ca0dac6f0892903ca05142a38781073a50cc38f853b0c1e44d26f0c1f10bfe1f8c3f287bd0f2a0f3420a91c286d703740f781f7125205142a384c30f021c7c29d90e086cb0f8422c816306ca0dac20a84170f2a0c143fc8803147a07741e242e19796117443c8449064a38145b9828d1bc22e141f982e1117637f423042e188b219f4430889124420b8472682029bc32dcc22483251c0a4ef445d889124d2378497b526996e648860778bc08f6f19c43db87330d793dfe33888f710021e54113436586ca4c0c1b548f78e8e1d3435e489b8e9a4bf244bc5530f0521a62ae8f7e8f0f117438046d98f6e204a29bce4b24d24f2a1a7c41b060310841a7830085c70b8c5dc42e5851a1da417388971182377a148c6410a6e1df2147c62503e10966199829323ae0b24963814284af030c0ec8fdb012a07d20a9c3150ed21534274873b0cca1f9c0fc867f089e3a14a2b88ef11ee101c147829111ca464c459886911361414a7994d904060b9401d86d90f0e054c12b825910553c3e7879221264d0b8e1718ba2909f110414982cb23ae116c6eb8243109e1dbc3b68cff0c921b42b1fc2e5112224ccb0851f98f8a0f6c0ca8e4b23f21552171c2e32c7e1cec5e7563fac7e31145f18c39085e3574195854d2381))) (q (ReplayFast.packedGroup 6 0x26fe7819371219d07160e28ed4934f01e499d499f8eb257f432b4971a17e45943ba916292d344642e68ffc92a30ccc149843d192d1c3e2be91aa81b705a406d8be68c5b15846fb4193832a567a06dc19b01b6170c73285c30d0e206cafa89690c5a2c5c0d78b112025036e0cd860d04121a1c45a80db03264634acc833714fd064e30682092bae2c8c0c98f8e81b7170c40d95f52c8e1c3c31680db152e2c8a47bcae514a51dc632f8ade8e8710dca50470f88aa10dc338881b0db255ac38788f709151cbe597847f84122b6a0b4c16923822f9c5978209041a29e423f833726262b6a23fc47f16ba2f34ae98bbe88ff2cbc104921f15b50eb63be91c70fb905a68e08be702d211fc27983ad07ee11543428a451406477c92b8307066e1cbc342925712a21dc2397c4f30eb62e5c5b08b4b0e7e26fa23fc47f041a15dc227867903f213cc1d683f7086e115450191df060e3c7c5338a7d12aa0a3448c87e7086a22bc3a18615068608c44cf8a7688ff13cc1d683f7086e1cbc23f833729f111fe23f872f09e60eb41fb8455148a55448ef8307134e18940be8971073a1c7c5f48c1e934f19744e98bf717e215847a789a693a72ccc4a8c56118811cbe27983ad07ee15dc5018a63163a2544599447f89e6487c1d64169a3822f9c23f872f041a0fdc22a8685148a280c8ef816914e60cdc5dd8b57171a495c5a0875b0e7a26fe12a83db210505a622a91df07ee280c5228685041a274c19b925702d22d843b8cb51137e2cd20b4c45523be0cdc0b4830707ee280c522844f0cf21dc417095d30aae226461b8bc893a715dc76249a18296052404a871c8ee34bec4d0472f88fe47045f395992bae082418a87711b2219b42be868513ae2b7c7fb89d30bfe0cdc06695330e5d1dc66c8868513ae4a047fb472fa30615f43429333100e1dc44cc447fa3822f9c23f872f18560fdc22a8a451406477c60b8c3517b6426c19b825507b62fb43ad873d210530ae1fb8455148a280c0b48c2a97d3159462090e717d20f6c5e84c1f983e2f942b295b69857477c19b8307187630ac620926920622fba620d1e32c0930ee5fb8c3b1882307c5f286770ed2155c7c8952e8e5f15dc3978a7e95c7025ca784a7f94fe2c720b4c45523be5544312817d12e205a223fd1c117ce11fc5998b2b158a187c2ab95892bad29fe59995d3165511fe23f8d9084272b8c1098a7ea54b18745cc5215851a0c24a9e41698d0a3b1c2be866d02fa189490a8a711b9a05a40fe83aaa52f197c5995289829a0524035809ea4d318545f8524d8292523c0a652478cb62cb28fecb1d2c0a2cca8e0cbe72382083c59791c123fa42b41078b3316561a1c92351fda382083c0cd8abf165a083c3438b2b0cee155c3b491fd2a5d47065d091c1215a49320a9c0ef02a549363438ba5173a491e2ab958910dd47060cd8abf2382491630a8b9ea3832c9433c8687173a03bc2ab87691efe24f48e0520b819a0b328fec92112724706b08886e9857155c2b28c2a97d70c641878beaa05b15a48164be796c628ae51591fd2382474c90591d317ce19e45a6839d2b56488632f96050aca52325f3cbe7073a581439e856512ba24e43c1830726252f9e5f3920b866e4c4a8feca2b2382487c5ba51d3963e083453451c1963e083c5b351a587e21a143e793e0878f0f1c9d1472f88aa206c397518f864a2d328b6d5ef12b9434e3609288a113581439e8565238125c6237814103ed1e463c88356839f1e645c041c592e2073c0e28f9ea05f2b341098a6a9dab3a6c76a81bb1d1939967328ff795ae2b1cabb8ade9f6f2b5c56495d315bd26865de8b5917862e3c5a18799134258127d1d4a716793e46aec956e9f1f1f141ed85551f2a1f8a762ca7d14ce574c53a472f886e3b12387c70f0e5e28fa7bfc8f511d6463c3474f5f8f322d1278fca7d2c0a299a2a8c6770aa256e24d5c3d913551dc63b8870d0be53b4eaca891e9da342dcb084ecb8c72515a756c5571779399630f860b15b5393630586151789152e2a5868e93a72b244e98ad69c0b466c3bf4dfd852a4f924d5c7c51355274e3b489d29bef52349af40498092010c0a14531868a112c41485309bc7113ca614de1a3523e5499b4dcd8cda3b2a6dcc92901d61c7267bce6f04f23c7a4cbc6251aed229e04b81e7132d222e73282aa85cb4c041724227970a229c1138337060e03a444548a7844e0cd419b80e919ca324c3578c5a91172f3c5af8b3116922f04219873d051a08cc22782ab11160b82113c22717450d7621987e706b9071e0e3928287bf06749834227844e2e12170c0ef1f1d089e11380e9179d089e67b83331b7233dc19982e108560c1c1ef8461239222ec46088bf10c224e44188879114e2dcc5e38fdd179619f43cd822729822f021efc3df10dd33de43786af04750b86215830701d233dc6cb8461118224e46e6833310de229c5b98b9510420fe412a82e121124f0c5e548a79806229c61c4dcd8476365c4f44d8d8cc636326e4cf5f05553666295924d0936276a682cd0520c935fe6808ef299d310546744d678026003c0d94d159da207247db4d05a13e09d477f427ba1da427413d8efa9a03589426b84dd1dad33ae039924505a5336e02884a6985f01ec0d64c118022003c6bf49ff802227fa51ec155257d2626a858d8302891c061e383c28db3) (q (ReplayFast.packedGroup 6 0x18d431c8beb0cda13cc343823b041e0c944c189470b160f842e888db1266250c27284df0f021f943f18035240a1d943b087850d65174622d839d095e251c343823b11da23cc29e93dd0ba21d7c3de87c5031a205c59191dd0c9a4c8cac082e50e3e08cc8264289873a083c1448b1f0def083c59584e1124224e44bc428982d2251c343823b17d60e74107858b051227ac595867724420d9c59942898aca13cc192820f130619d43478921123e238449c8831165612bc1f0889705121e0426f84e50e721cdc37b87bf006a1aceaf586b29877480c5b34beb9f362fac61d8b670d0e08ec95392451c9535be227830f09c257641704c3b97d649145cf8169128e1a1c11d92a718762e74a7a84e11242247c49c88311d1e27ac342845b1ade5602747c4e1123e20c449088e1123623cc1ce84af1d1e3e4c272818d079e02040fa4f9b964a2fae107907117d5138633b84e097d7083c596924702d22fac4a34f8f8bfe40c22a5c6770a9537de33b8b2a9adf0c841f28781238e1f8a61dcd6f0cf230ec95385ff1bee478a76ac1ff0ba137de61d891f106205a44a38ddf973e1e742ff87e507ca56026b7cc3b1649310622c83cc9877083c9238b2d02d2251c10785ff17d71e741f08aef873a2caca86855095b3251c343823b267a578cac04947928e2de255fc18903f64bca4f5cb2f041e2e824a3c20f164122ae336865709da373244dc36b171d1e861ea87c5051118f62c093948c0319d417c8b968a63112c1a2867507aa182c3e28531074e18f4a0b45d3a91622aa25dc79d09750dae305836a89770f5499b436b87aa251a18bc6010f410c2e939868e84530c648c7416986d605a4114830b0ee2082494b430b8d0e57d443c42298cb6491c1048ad882d30dac0b48317041a197432d865f1b422ca45998b2d07ee226c3d68f9b02fa30eca17838e82d30dac32e81692b3a560c25d947082d30dac345865f0c6a18e41ac8229145605a418585d50ba657d422a92971daa477c227828d060e2bbc5e14747832a3e3a2e9c36b0d121a2c31b86350d0e08ec9568b2523623e6c39a8b89061e06543e287830e8e174a2ead54721064a9a185c36b0d16196c32f868708ba083c11d8b33165a0c2c21691b11f361cd45918d6f1bbd12ee1fb817d23621eb47cd84bb071e106c7fb91de84530dac31a86872a4a08ec11492a7255a2c945ce8f9b157e46c45c48ba12b020e7439a81950f8a0c842ea422986d6549434586870476196c32f820f085a2ccc59691b104521cd45919581182a0c9432084451b4a1182480c8c513b90dae1b58f1f03350dae4808f1f06b20dac0b488690cea28ac5f5839d0aca1a3c49089390f021da459548698b8656121b5c6871e3e08ec480886906d60fcc5228df7165e10fc33a926916650dae43486871e3e08ec480839d0aca2c8c30e836b165e19d43e2868f123e20c460a87e286d70e7430e89eb06d62cac5998677244127ae1ce861d28e21cfc4f58abf2bc22cca4f5d471073a18742b28687165a12442b789ea90d31a1c78f823b120217fc343839d0aca21a459586770aa248844908b3312720dac31591b12b021cd43204869873a15942ff94710e7e560419090310c82310431d8675126a2ccc59788e5157e21a45964df7992e37dc0fb4dc189e237024eec42d13b935563c48d549e3f420c78f89010d0e26d4aeb8b330e7a58144ae89391656155c3204f1f92023c7c8168b1d06b254940b491ab0cea48841ce502d92022c7478f873d2c0a257449c958f205a19028d5c60907393c7e1fb890114062cca480cf1f12021a1c11d820f174a1cf4b02895d12725604a7a86409e3f240478f82090d0e2b7c4da95d7064231042ab8ad69e3f0d6478f952502d228ac33c91ab073a18249108b350aca56245ac5269873a182491051ab86b23c7ca928a2b089e05a422a91df060e240433c8b610c160e742b2868f123622441708bc28f471e8ca974f1f9202083453e8a671e3e1cf44ae89392b1e577c32049a1818a268407d871d2a26009a480d083041e1a1c11d91ab10f224045cf8f9b17121f1430586792b020f6c3f1839d129a1594a45520381de2e72480c90114561a1c841823b2356083c3058e4b8cf2392c48d91e3a9ea1a3a725c30f089e22441708b9c92031a1c841823b2356083c43c867923c651c41148b8929ea392c480952ea3c7182c33c9118a357420c107868710f219e41ac91c117422afc1b5924528e244668189580a1070d64501881b07ee036ca3e9598a0631cfc2b093e30d1d4046b028ba48f471e8c3c14ff78d1a30ea7d8d605172d32f639a80590755325664a8cbc9f2318545ad4df786960fcc6fb4ed58cbe2d82762c799172139963cc8b9e9bef325c8364be9a62a2fa499d42819e0643d41409068992f0d2c7198c371e8d30ee55f817d23621eb40f7838f1ace552a61bc1fd25910dde1c283768bf7409490185fa98570c941908a948603116c6eb843d06660334180953301210c0621e8293066603340628951059e4d1c1808026983f0cac5a24bf784ca4712062c29901f213b406280b2860303ec1804bf19c76027a4e6c67513992fa638985f897a31dbc3e5899891371ad435b889a962f114cb054aa186560c845504b1197ca58145e84ae5a6b60b4254bc73b0a0929feae195b120223b82529c4d32269274e8678fb11e05) (ReplayFast.packedGroup 6 0x3c941528f1a89cb416479f90c088f711ec59044dfa87241440fb447b841a29aa218cd6703dd0c5e18b847b09ca10c498786af168910c601a843b09ca14c40fc84df08f610c40b48a0307ea2e445a2823306421a1440d87ef28fa4d946fa875f0f262dba298c31709ca187461644e58c2a0c5a26fce4d062d11ee18b81690c2a2e02208c5650fba40843bd4317862e197c0b48687082253f44af88f508f619e434786af253d11ee0b483170822139418b816908220e74a7e895b10623e4c1f28b1a88232e0421a865f08f50c5e18b803502d210441fa81a51c0e1f3c55783c9082a3d2c95c927109bd10462088169170e2cccaa385c5123a14c48c98fb08a632f243ce85308b8b19e4046868e8a6322741448b4a89bf4f3c0f744999696488459f4411806a0c5c0b484990cf21a14ab294af13a2275c3f783070cb21d7c20884df0e7e158470244df976a1e745c684bb1681104633c841116f912ee1448835293d126618b803502d21a1422a8a032aca206c4eb8813079e51f43de8b2109322cb43ce87e1129624e4ac38b1a8933305c5ed8c31210a2fea1adc7e70f3213d218bc35b062e13cc3ad865d02d2126425d81f90cf21cfc26f856112321a3c5e6891d0af61d743ce8e69116613a45e144df92322f2225dc4bb0cea2cba25dc9191665126624c867912322e1a24ccc0f0cea2464609435b806a0c5c32e816906b619e424c84bb20622d1a25dc6790cba1584818868f1236228c8d48a0307ea2cea24cc6790cba10468188b3886b70c5c59786750cba40c458d4317882205a425d84df0cf2551c18b8bc9178a3ab417c4317882205a425d84df0cf20c5c5e689cb0aae2efa18bc035082205a425d84df0eba551c24c853107ea1e7433c85c50f3a07e421881690b9e2d2c59b87e729fa0c5c39e844f051a258445b835b061e37222e7c3e50466410ca1b90f08b8b0cd40b486870b8a2d2c94f82f88b8b0f941198321215d14c6aa38b970c02155c44d44e58d5e2f7a26fcb330d5e2c6a25dd547170e2e0421a847ba8d6257c47a84e116fd104625d847b006a26b42088b91178a0b84a938b6e882310c432d84551406206ca5783cf28fa384c18384df068a12645b88cdf051a382c20844df96ca35bc5c744bb88f600d49238b2f165a12ec4d68b22897712ec4a688f509c22caa23dc03502d211ec4d68b8317022ddc40d853728fa2dfc0778be688f730246078c0d0cea10ec40d94af08f60c1c60587350aae1e8a24cc79d07aa3782240c79d26a90a26218823305110f4e13f8eea87a311141e8428987a64caa142d3e529e2051201ac0351b4101568aa910b09fa3ce201ac285006a2c9402a8b9b16a62e74aa48b6708b613a432e867903f20374343828920222e944aa87e7090223b448692d51a6a17143af89eb10424d5a144c035164a01545cd8b530cba19e40b48b792b023e3c81883e5248a5614337857d1fba0a221b3cb250cf24a9434742e183f206542984055806a2c9433c81f902d22de45a9828501ba53d45ce805516ce0c3c227828d0ec20b843b485ff11262264a2b886711d618fc6f185451052063425685c9068a27ac6b98b8880ab00d4a7a8b5309324a9cac08321050a03ec07c822b006a05a4ac08ad906ce04dc0998b8901d6009c24e8055298e51348c34499806a2d4c24c83212b011266ac08035173a53d45a9816916f20a1456c813302724a94270871f123e47bc85f8831125e531ca269439230e377a1b3c39516a605a45bc823307a62b6409c83f90e6503ae0ce80ea806b083c01a8b29163a1a2c0b48b21050a1cfc06e8b2b06ce4fb42228b230932246c2a586b320e1126633b88ed1a6a1d7c703958522310d9e2b088bb117a230c47688e511ea4b54a798d790a9500d66d0820f1bee00d2185d58506164ef201ac6870476083c192898309e60a1406e8b2b0aae1bdc31c86370cb61a2492392970ba20d9c4f5839d095e14fc47888ed11be241449984e509be173c44b8035240a12643e087bf0e6e233a37bc20f1656155c37b91fd12be23d4856868e8def1e1410787a106ce42b458f86f707391e860b48947041e0f8459690710f3a2bba3c2c20f165627ac2ab868704760c941078169128e0a14ac283e109c2248449388e1127223146559073088a2c7c59180f901f62bbc3ca879d165a08ac6dc839d112e12bc39a84df091e461a37dc61d16f50a26343823b28e21cfc4a395812b5a0fe411990411caa40fa142d0ad0df61a1c11d828528e219e432e9118850b0a2437d868704760a145b38761851a113c187867929ea2e743b48d6f01de3b2a142c4f305121bec4d18169128e1a1c11d867917d6162ca7a8b9d073a48845d2836713d612bc3b0868f0c7218dc3c2888511b624cc4a182848f0b19e447688f31daa240a3b2d1a91f2a1e823b0c4f31346162c490891f1112238449c883105091bee1448b24850b139426f80352b020c84119864107ca1e0490282850e6e1f8c37d84990f7e233a39cc1fd11551ace107844516463f74ac24289a15a0a22345c65d1651102e2ab8b5885130a24a38820f02d2251c343823b16561cfc32e832509c22474493888d118a560411980370816485a144c2890ba31a1c11d8169128e0e741078b2b163e10b49de8da512f10a261078289252e2fac59585d106ce27aa2e8c16905121a2c1ce84af0c6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc1498337170e2ddc5bf865f0aae09245be873b06162e0c5e88d9b0ebe1dec49e88f50df61382185c60b0f8a3b4c2a542498d1225dc5bb925d16420f3c229843928c60a4c19b80cd217654cc12c82c9277e109c5bd871f23760374963925100260d0c0af86d914fe218c3c7896b03ca2e0c40485fc848b00d49bd820f841e09145b38b25049251c45ce86790ac21da4a9888ed1266584459e42458616083c5928679049251c42b0865d0d0e116c5ce84e9048a2e94410873b264e0be44d2879b12aa25745d088ed114623a449c868524f24e7c556881317121d7c3de844d068a0f54a73853d1d0a1dfc1d388250749091610792a5006a0914185845b041e0924a38865d164a15845c48367174219e4343868f123e20c43428b8907aa0d6443783f918021e743f18b9f0c4a19bc37092c086cf19e430585d323510c2e1078b250cf20924a3885610cba2de418591c116ce182c347891b11da54c45ce430b841e2de412494710ac200d4343833308b61acc1a78dd7173a4d0c5d28d3b06ce1cec3af80b511722ab2107c24928e2083c185862d0aa22c7c37b88c112722cac2b085c48aa30924a38820f06162cbc2b086870aa22ccc410873b2c664e7c4ae86758ebe58522a8c20f049251c4185862d1656197433a8551164d19d61078035048a2c8c2228927118a00dcac0462d841e2cbc32e80350d0e2c848e08a4519ce21bc5918b3306560f5c2228609885e53ea185c24928e219d42e18561041e197401a8b2b0c12251c215830b2b0a0be41f08b1f0d1e2ccc122891f164620c43e287e28c1319d42b0820f0cba00d4434868f0c5a24845998939069e2c7c2e2c7690b890d3e199845b0d66375c42793430e6a1d3c1a7805923690d9e2b7814884931e4c27982490c122e74a648b2529ea2d9c3b480ef06ce4a9432f8f7f12be231a1b3c60929ea2c945ce879309e6092432f8b7923821ce448d83668e732d9c077876911da0a445cc46098f2613cc124865f041e2c7c2238319073e182233bc7391b9918262798249041e2cac3c98b1f0ed2155c33b865f0d0e2c848e0886f073a5844304919a8f2713cc01a82490602251c1ce8793134a2e723c9c39d041e2694595479187e6325a316c6650c591e16a068986852319ec1484761abae2d2238cc4370e31166e331859a8183003c060454b8cba152a1e8c42b07a11d1e22592148e6f17fc68047338d722c4a37bc42b27791b6612093688d6703244a8468b88321b62344c439106d18fe9a6822c8c2b2f9c66140db86b2036a0afc15f0f21031e0638dfc8bab06d445a449988b63fca18bc1fb20d503060098966817f206451040038182000c05f42498d0e09242468317006a03343a984412c6a126433c820f16ce2e74a7a876901de4a947bf893d0b8b5844ac04499806a251c3a980cd088258d45928b1f165610ac9de88c11272102e4bc839c849300d4a388249062f2e941078b328493033421e83590ea63ad4b1a8a2b2382182cac08317041e17545ce94f504910c5e9238b2b0aae09263b494ab09c100d601a839d049205a45a78b59134a2d8201ac03508760c5c3378249081617144e8881b16ba51f4a18860b166a2d343a38b50881700d418b866f0492102c4e88bf2881709241708bed17de0c5c01a868b0cde182c2a5891f10621214501879529250b8612482e116c205a45a78b55134a2d62170c249006a0c5c0b48b4f163a19b45aa843b13a2206c5ae94310eca2d42124c39d05c20924205958e85c3092401a831702d2563c298847b087619bc38f952d0975092617082490cf205a430a871f09321abc1248679006a0c5c0b492d9097624bca639301287251348c3958320622eea24cd5a909310b8601a8249062e05a421d866f295e280c40d943128ca12144e8830709621c7c31f84bb16762cdc1708b468c7f2f9c5c18b770f6e2dfa31bc1371c2118565c38b3916f6102e19090888493102c124803508aa0c5c0b4958f04661abc298843b0cde206c242952d20d21ea470c4601954e40f2124c6010c6e18542058035064255d42058035062e05a44978249286e092c828944d001e486c35a8625073a484c1f28a2f2b8a11bcae346378c02102c01a8455062e05a421d866f1036280ca579431090a2744a9687ff079e0c1c3ca87a90e6a386425d8bd317aa2f745f087c50aae1da4305877f26fa1f82300c40b006a0cd4a57863707ea18045888be517aa256c4ae873d0f360dac418893917c20e74208c61d082118063438169062e00d419a86370c02102cab890388c034c0482886012c3518de01a8317081605a434386370c7e0cd4a578be517ba196e4d2839c8c7f0cd4119832120f518de19a892f298e4c048289439289a461cb0d461597ca2f4cae98bdc8c0324bc25894c726024d9a25dc2332ab9102e0b48b20862f0c5c5ad83170976171418b86010c2a12ec33c83171f222d8420589ca8c2b0c5c01a8455140652bc40d83f5066a2d447098b35296e2d32300c169169d17161068a6689772c7418bc4bb165a083418b8a770977171410684ba8ba330045a544bb89760c5c0b4847b0cb614c4a44895f0c2a23d42708a74897712ec10685c582d20c5c23d865b0c2a1e745958b1b1f76138225dc3170b8a00d40b4925314ca185425d89ad14d917160b4847a8acb1cf461a45319666083453e44e589ca) (ReplayFast.packedGroup 6 0x472c02c9399226d182e59994db1651166e2cd803501d23aec305460d8dee372ca98460b806a11040748e2d088219ac40c87ff0ffa1d2448380672692121a2eac9791b4a1bda2cdcb4f006a03a43ab859a8b8b00d4a7b80e88aef1e7424885768b3700d40748ebb006a03a4a7b8d23103202fc2a38b5b16aa1e742bb849116ad15deb07927f224915ce70393bb28cd15862b08c0d0f32304a2b0c79b28e9155e2ab85608ad33b0c0888f6a8ac3459c87887d922f9155e96091690fb643ca2a8c5192819152e6bf87372c4a136488943a38d0a0e8a298c531190e1e6c63145318f321e746334507a2824484266916689c3049c08b8e7c8977405c0ff8f88896300d44544485a32a4f1223dca7f295231b2225c67d03f21f9c6c643e7895e45220d3c821034d0dae39e873b195d0c2e41882f98c1e1f92170c03501c6038467042138e7a1cec650420d8c0a166a0d3c03511522aea0cdc0351a5d05a606690ba81b7069c2fb408d887a0fcc61b879106963f64719962680d3298c25d8b1e806b00d43438069011a21e2034cda1006b036c01a808d033601a4180820d00d2036c01a8335033603341498439059e1cd4b23808d02d2158432f84330fe247ec109416981b600d40cd8069019a05a419a953308721154149842706860b2411882cf0e6a591c046877115be2b3c1ea84330f361fca0b4c45505c21dbcab04069806a036c19a94af02d200d40468069041b112c5664069806a023410680688427197c2ab861f09c1083601a808d0ac21a1c3578760806b00d406d820d12ee5662106c20d08f500d601a8169205e083606d820d1036518c01a9598841b08340da9598841b036c343820d0aee497451d89cd2c0214c41fa865f06d615a417c420d806a2984185820d04261abc570430b806a29443578a4e85c30a4c1988439217654cc96d420985260cc428340db84120b8404680db08960c2a170c20907ce420c23d420987ce206c34382e1036a17544eb85210ce21a142428209140612c439785510c1a18c482f44bb81ca2caa170c3e710361a1c170808d03361484338848500d2280c258939d09761d82170c2e10a9617142b980348b8b36442e2820d14f1152e1f3881b08aa1a2c21d9599140652bca1880350c164b34709939d2b1e1b340f6916a85c30f9c40d86870a420b84b0043e78a9606d406d83e70897082459043e78896152c30f83e7289653f22abc2091655112e225854a86d7182c1b5862d1525152e30e8acb0c7e18742a5830b2b32066c19b80cd2a6653f44aa895d11da24e432e872f0d0a155c34392810cb5155eacc819b0d0e3aa427386751656155c3b496110ec119d633c8ad701de155c97a465d8d0e182c32dc62d0ec118fe2b0861d811a474c30e808d0a9615dc51d958f0c7e08343059577165518fe046958f0c1655dc53a462da9fa1e6c658461d811a14c22a5c0350a95174e18d8327065a311a2e2cd9115d50a1604b8141026a0a122b0c44b15bd154658e8233163505ae0b58b9e8a374fbc916847f80ee050a124c0ef049106760ce8f1688970824599430b81b62b320cdc08d1b22066c23f851a8337066c2e283350a3602342ea85510c7e19e43438ad50ac2112c5668f1f259e2c5caaa83cf159e0c2c56b45c5811a175406d8acd011a146c2a885d50cf22b2c56f8ad5264e2554476953115ad15460cd881b0a3602342ea947d295e2b54565833700d2552456b454b9f6e2b2a28dc08d0baa2b120cdc08d0335112e17c8ade88230d2c73543a59fba0fe21d1c8030bed0d9e40192988517568c85f42598e3e4572124cd2b1a4e343c69884e9198d0916ae2845f2b8d083e7088142811b02341228035041e1a2412482590ac20a2c5b28b9729fa1cec4ae893920ee2cea145c2590cba09241a283d505160d9c3cd94fd296a25544ad816311da228c443883107462c6c33c953116850d9e14582590ac21974124808d048a00d4107868908720cdc22a8b4b062a09545998367179a1a1484d907512e6390437288d317861da483c428b8492096432e8359011a09141078b7527e61e6c1b5873b12b625745b88831127210445b442598492091401a820f0d1209641d28249011a091401a820f0d1210e419b834508960f5422a84710a361f9c32f84330f3653f4a5a895512b6058c4518887113e20c4a9b823107462d0458d80cd03f20a2c16443a388960c5412a949f050e0e8c2ff808129d1146e5dd8b4b019a0c5412a871f25b242fc83a81ed2a16050a1d2c249011a091401a820f0d122dd45b2879b29fa0f544ad88312b561f92124c08d17ce09141078035066e11548ef8b8716fe2ce42ab86fb2b1102361228035041e1a2421c83370526497422983cf049202341d28b8f172e1cec2a580592a990e9604685610cba09241d28035041e09143448293066e0d9c28d856108a62f0c5df94fd0e762f444ae86751b35146e21c897705260cdc2798a410ac2146a2a5c65d08661e6ca7e873b0fe6257411888e92c5a0b2228dc6870e3e15bc1ce861d134a45648a68bcd0f3a18945e44259971e2e5c4d28b8a811b092401a820f048a02345dd865b17650236344843928c6114c4bb8293066e033485d953304b20b249df84270e3e46ec046839d258e494436c815f1c5e146c4b543a5848a2ccc59589a5164d092601a820f048a1a2492e83cf08a6)) (q (ReplayFast.packedGroup 6 0xefc06489ca8aab157439d94b08a7b14f445f88a911ea26ac4754311832a24642bb8555085e0c44a82929a90531a2c12a88f28a43141c29047779c2a4de43bb91728ecb0e743b287d99c7a147481382791d411d9641487dd104a1d943ec49d18e3e1b3443749cd94fe0e72267c6250eba260c39b912122823bfc26785208e6f260c86545218a420c5439b49cb882a387a453c1e1114d0ca6194941c9393453489a84952225270621791ae9223115c3e88bf68e37198438d490f89d2198424885490e35201e2be866b0d023a1c4888b0f0cae1ca448788070d9e121c3868af68e9b1a0c6f54035806a1d324d6c03515f10d9601a8364844f00d411340e9806a03a24d2c0351b5d08b601a822c930f00d45764983806a310a4bcc0352709259e01a8da292a300d4584494f806a365a4a3c0351b7524f601a8ca8924f00d45094921806a324a48fc0351805247601a8ce4923700d46a64919806a2f3a486c0351a8d241601a8abc920700d46a948ff806a332247ac0351a2523ce01a8d1091e300d468d48eb806a3502470c0351a91236e01a8c3e91a700d469948cf806a32ea461c0351a9d22fe01a8d42917700d45e548b9806a352a45bc0351a6d087601a821c916b00d459848b3806a30ca458c035183922ae01a8c28915300d4690489d806a326244dc03519f9226601a8ab2912f00d4683421f806a087a44ac0351631223601a8adc910f00d45524869806a3272433c035197d218e01a8bf4909f00d465a4837806a32ca41ac035194d20ce01a8cb6905300d46444825806a31923f9c03518b51fbe01a8c4e8fbb00d45f147d9806a31aa3e0c03518ed1efe01a8c8a8f6f00d45af47a9806a2e8a3d1c035175d1e8601a89c88f2700d45dc478f806a2f1a3bdc03514f51dc601a8b488edf00d463f4739806a2a6a39bc03518f91cbe01a8d508df700d45e046e5806a345a370c03519051b6601a8a5e8d9700d4561468f806a338a345c03519a51a1e01a8b148cfb00d461c4679806a311229ec0351a89148601a8cd4890b1214b194291806a14f45ca8291171214845cb895b107e58cc5c88b8d261215b433e453d806a2e54341829117122e3c2908b97126e23c44ad8b930cf619e4b198b8d1716154c257860f12f22d94343925b0ebe14f43c08639065e0c944638a6d16a20c045bb4687a8f6362c8f3912d0d3a44d233cc035172a1a0c1488b890cf22e346f5867d94da082c591467985222e242908b9712b658ca148c035171e14845cb88f112b62e54341881d24da1d7c14894791bd62d445c68a010cf22e4cb178b8a8cf300d45ca881d28b63b12148cb8f164600d45368b9524da1d7c40e86830a4223c433f80e3261a2e3433486a317160a4451d8627040a2b3a290c035172a03f45c488bf171e14845b2845b2c7a26745bb8b51164611249f64521806a2e5407e8b8911e2225418c852116a2103c5914521806a2e5440c8521164655b45c64675a13e419413990f08ce310044ec88508cbf15742a98bb28cbb1a0c35386cb0d4918fe5d282071665187e149933f23ad036e3e780da8c3b23747ed460d8f963802305c6df276d02de59a80b71681174622d94228b37104c8314569806a2e52270c4e10ad115de01a8b7289030c1c79682a3054a3c521f0c03505f22e8a122c24507390eb6a19922d27de4f3c0f842f9806a0be45e582f9073e0eb469194f71032151c2b68629017e2e0c5db8bad0aee2f121d6cb83179a46fc59742f9873e0be4185803501d22f3c8df8b30861700d45c242f9873e0eb41f0860b05f215b46918481164e28b42b0830a890311244f493ed179222fc41885d085f30e7c1d6860b064a0be45948b2d0cc21cfc3028b2709024f1449c88fe85f30e7c1d6860b07c20c9422493ed1176230445f88a3127220c48d4859b103218343ce8ba705f21ef40d88b8a8c1b2ed47538baa8b370e7c1d684490b35182e1f08683085a18a471f94f70ada166c2248b330f36182a2cdc32513d24fb45dd8bb111821cfc49c93c4875b1a0c192859b17021814306856d1a462e1c39e87991cb626ac4ad895d16ee20c449c8459075918362cd8b8116fa198439f8b7b278a12442ae893511ca53cc5bf459b8d060a7c3148e3f29ee15b45c38b7d13822dec2429520885701dc9e8439f806a10ac5e5842b0c3a166c5e68b2f0d0611241cf832b168d0e7e1f0839f239219945e2861f176d10ae01a859b08562f3c215861d0b362d8459986830cfa18fc31493eb176215b43078bc3177612bc3068b750666472c32dc71f226918fe2248bc90ba2253c4628037169517463ce86050ba110ae30e842b006a2cc401a8baf006a11243cd83e105f2253c4628832885718742cd842a8c5b2d6c4d58b50885710ac316879b145a2cb44ad86051062300458d462d873a11243cd83e10c1e1f944a2894f23262314a448037168910ae3cd83e1085618b42b6863f0c17182c593830b8616256a31fc79b07c211241ce860f0fca25144a79193118a4c9c01b8b408c5b18a4523461d8b362e1c5c18035170a166c5a786830c3a2c8230fc56d1c7d1876217861d17021e64331946b0896256c27388fd0c3e15b45bf84e916f9187e2bd86050b2e123c2df8b7d09222dea2dfc6690b7d187633e81f90c52199c71f856d16fe2df45bd86650e7637ec274860f095e22c45b185790666) (q (ReplayFast.packedGroup 6 0x19a434c84a5285a2b8c29e93ef121a076c93a815b11ae10f4546839d0cbe456a46bc71f11ad243638f941d11af0be43ae8ba519e6141c30ecd1d146230846658c6d02a6347a29ec64506ce3f6c4ea864723b2187440b43558d4e078c0f48627052e1a0c35286450c8e02cc571816108360d441aa942311ae2052063c71f01d2050419b80c7069b208401a915c818f089c21e80e9026a04ec0a08097012a0cdc88480c702e60d34763853d071a0e249f787a30d1a379429585ab0e3e2084486453d95c63b1c04b80951afa050419b83f303c2229c0f6871f19f6191432586a101d2208429e93ef121b45748b584d1228913be14a80c3016613bc9f347cb812a025c09e8137233a2b8a0d5c6670d064ee49158e070d7e1f2c18b81ab1d990a5e341841d05260a5c57f9422920b022478148f9903a49e247ac6810c4e260246cc66b1ed922c618c892091371bec25788ba9133154c2ae890c912f41b40fb4887910e57b475e4887a166136c26a90b090673afc85c84d5217d20be2a9855d1a4920ae38f90e890031cec33296068fdb582c57e47e5aa464a2a3bfc55325391ce693693771f491c2638f912c8db318bca7b46cb998a337466689ab19ad18b62b6869e880b219c074888687cf1e6433188d887bf37542028942873f2c743db839f07be299c40e86ca87bf2d541cf87b710322d8440e8b530d060f7c56483e71c7e2d6c30b883f0f32256c41887e507d62cd21f3c39f0f6e20645b0881d16a615b45ab873b090a0cac59a439f873e0f7c56487b70c4e53dc1ef8ac90f6e0e7c313868107ce1b6453343e796c21edca2f8deb16b62d5c3ad873b16aa185c8b7439f87ce2d4c1ef8ac90f6e2d7436c8a67073e1a0ca2f8deb16b62d5c302857b0cc21c245b0875b107e18b439d895b12ba257c1f980d521f223f449c875f08be0d6c3bf47098f6e1a0c6f58b570cd610fc3ff87fd16b21cd43ca890f16a91b661f386cb84162d4a1f3c3df15921edc1f38b5724da03f4abd875f16c22d3c39d932712ba24e457a8b5487cf0f7c56487b701fa2d843f487b716b22d5433486831f4a55ec3518b4f0c52189c4fb879b0eba0f9c5ae43df8f6e081c5a9926d0ebe2d5431086cb14ce159c1ef894b12721e041968b3487bf1edc7d287bd07be1f8a365c7b701fa2d8440e86831bd62d5c3ad873b0aeb1c7c8bc43df87de2cd21b5ce0f10564cea156c36b197103461ef857706620ab43b887b700eb01d419a80d108da225c119872f0ab215d482a40d19246034403a8919086a1cf444685cf0f2a1e64701878e8b9f1fb44ae89392966156437d446d8d5e0c2a1efc5c105590ef60fd896d077a0f7a1b0c7b704660c2a176c3db10d10ab62bb83350ef5034619a80d080eb0cd403a80d188de12c43bd4075866201d406884b108da0ab4176873d0f6d0bb6a63944d05da50dc1b08867113a2004337949510650d86a63944d05da1cfc48c91c31002226c33788e10f3a173a176c7ef0e7e1cf43b791c30f7d0ab6068833100ea4144a1b94c7055a09ec3b842ada98e414498082f311a903461988075289a531c19a80d1110e03dc39e86cb0876470a068c075066a226439c8331289a4144a1c9437298e09ecaed82eb01a243e47eb83612309034662b830708da22c41dd81ef0db101d619a877b105e1c2421b8335066201d46ca804b1ac61ad43b895cd01a230dc3db891926761cf4758827a80eb20bc3848335066201d411883070f6e246439e82ad11aa1e4c2ba8f5c80eb10dc198941b0462114c18382ed00ea0e0c21383750ee21edc48c873d086a0ab43c9852b230e151c3c7866322da1fc2464c5950f1d1c2621b845308ea206c198954b001e1bac39a83351ca21dc402d87030e1120be22984372aad1c262298e730aca326c1828a3f26751bf6a1a94c7286e414413d45c1903612c22b2c6b51ea113de39e873b191d06ee80590e703763f1a1e1cfd5203a06ec87a426f92fa3e5c73f41d396ae1cf45dd410d9e9e15945f640f795462504482873f110d026639e8a9c80eb0bdc0e98075066a0bcc19880f708a60bdc5fe809924da1dc204cc41908460264007920d04de4db427d409981320432137c5c120d903de17b82f3066a108c0fe845301ee074c8e683c283a711bc47c40f780ea0ff403a833505e60cc407b81fb1c9e07f48c88ac703a6317c6b241d383a606fc6e740f783fa46441fe882e80eb13dc1fb88f500ea0cd4179871f0ee247cc1ce807700d62322047c0f70dfa003c095407589ee0fd4212845304de0bf46cd8075262a05943848001009a023c1ce426f8832016439a88f509ee0fd41fb842504de50841ce871f011e385c9289591059637b415187ee91eb10644c2946c811f023c0f68a549193156c9288a5489ef1064229847105ee49b420c954f0aea13dc8f94649800204ac212841900b21cd41658a1089ef03ec035807700ea01cc27b925d2b9913de211800f03f61064327864908a623d4198810d0ee21a8471f86a503de1c7c0c488c907164cb499284f69193506caa584f7a526232427b8c7891eb106423846fd81ee4aac356c6fd1ad9043608686ad09f520be086943709f51fae41787ea916322c42378fad03923b02475c11b1e7522fe73881231dd922c668a81d303963a2a454c8b101de23fa3e0c54d0e5d0efe3e083250fdd0c7e21e8427063e) (ReplayFast.packedGroup 6 0x171e2e385c92035127e001822d0ada033419983370d721ad46da875113624c2c6cc86f10dc61bb424f861c8c57104c6f8461d8c5e381c13483ff158e52a409a809f24220e3c0d48f6f158a2b2c0778ad68c131ad492885ad12fa370ca5488508bab100411693fb0946129c1f1897d0c4619ca2aac6cd10a1150e5068d5a888f10f4625887327f648ec6ab43a5840e2e6a1adc60917990ca60e681d51d11087e10f8b9f164a1e646ce861b128a25348a88b9b174223ec1ad421f885e087c22384491baa2ffa10fc42f235e1cec8238bb482271a3461240c78f1e001633189948007000c00280c706660cdc08980e910421c7c8b58f03073a136c26a9125228a4ffc49289d082270cdc10f8b25043e0ccc06380050006044c1948b2b16662ca46fd8b1e8653000ca7b43238dda289a10fc39d0646087c1998003060e0e9410f839d06461574194897b000653dc5e1867f2a6242dca6f4329873a0c8c10f8003060e150c3b494f706522f0a2a1c323043e0ccc001839d060e0e96a7b832916e90c8e19980c7000a000c089832316d61da45d94323843e0ccc06380050006044c1ce94f7060e2dacaa28bb30aa62d04b088933127e21844628de325360634a15421f8666031c002800302260cdc5cd833706662d9c1ce833706660014063800302262cf44178b9d0ed219fc7689530822715b406690eb077605144ff94828007001406381130c4e000c40c890b0482022e574839c80070c8c19b808b174a0e74089871f0c4e00140da8333060e0a7c0838b25173e087c5d08b670cc621b48fc879910862e242aa800308b22e6c06683a51b123d0c15a82c10ea2493c3d843a582260e9434e80c7019a05140028de506461a6419b871f0c4e0ccc9d7930b10ae041499685430f1a3412191c337167a022e089862705f20d641ce83a50d3a1c7c00280c7036a0a7c08383230baa4ffc75284f3019a022c2a98b428117415479c8eeb0066022a2eac32302260e7418383a50d3a1c7c3138005018e12143158b410aba442c1948491190d0c8e089862705f210f41ce83a50d261a7438f8005018e1754242861d057a4f2450793f70e220c8c4d4461d8c3a1212315c0cd0c3b3abc0a245d582260e9431382f90d261a7438f8005018e0ccc75280cd028a150c2d495388a874ffc21e94a913fe520c8d08d711351134e2b680cd028a27fc36544859c5e121426c84cb1dc1121676b84d321fd0e9608986831bd60ccc3138005018e090438f83a5069a36d425143a58e3e03544078d8b09460d36517839c848327dc9e48486822700140638333066e03a4113811310421c7c9e1886f14721b340f5824119224ffc7ea917f119244920a3d3f7028d044e315800586660cdc00286290e3e03a441086290f4615dc31481130ed21bea089c6290c4a45ec9e4889b22890016002817d044e199ca6a800502fa089c08981dd069a0e9424285d5066e0ccc17c94f7174a187438f88651a52150c6114865973a268c0a98b248bab0cdc002817d069a0be41998b66890b00140be82270cce04e497743a5800a05f419b834d05f22cf21a6c005022605f419b83a4822700140be82270cce05d40bd80c706660c1c0fa818d02260be4984857d04ae3f6c0d181a50a8e15b414a82670e3e16dca54834d090a2f6463c8c7b10ca3152242c6db0e3e05f453f922b29ee434a1a6d44105a211041ce8b410652321462e85d518cd0ca639d84848227031c002817d044e07d40c68333066e044ca7b8ba48227089c333830725de15b409c871f0c3a4bbc2a3811319823334332879b0aa9044e0898c6f19de308c69283e52a11044e5ce876910ca556c4a940c181de066a002c34d0652001406094f7022503062b680c08227031c0fb834d0652044c646890c82270cdc1a68329001e001406381f703e21c7c1ce80c9022648b46b383f3076a0ee417c8fa3122a3b8478085c71741245626a9091209a09d459e41138e3e1a042be81a507f210f433782d10e6a3d549cc922b0226394c26a8e42921b494490c85b90f16340a337c425122900160748004869b19bc3338004865317141948005844e0d642c580c7066e1c7c4108f031faa00142b7834c800b0a7c27980cd000a3d12194c683283253940638e3f0e3e04fca0c81f10ca2194c2be9433121a10f4194490d818e07c40ae8e3f027e04e4328942d004e06840fb833707f10ca60fb8c8d06520b44a4285b113990ca693789cc818f031c19481411a45235ea4184a52342470a43ec64710f91e3617c8cf28d9719a46f58de90c9a53b232fc647263914f68ec957c877719a4912941886ab0eecaa0432986520cdc06381410a7a4bbc0f181e92afa1c7c3418e3f026a04ec04b8095073a0d5488493ef0cbe520c296865102c2515420a91f68cbf14a498586510ea20584a0e878d19e626f21aac337026a0ca406381410a7a4bbc0f481ed0e3e04ec1aa86831c7e025c2528b9b073a1b2c43a865f19e615748ac468d9a1a333c6388d2b23f234b2194c337018e050429e92ef03c607a40f6957d0e3e04ec09a83550d0638fc04b833305f210f4b0691f7065207f49f282170cbe0e7434686cb8aba0152346c68d1766154c8738c1501de3df2346c6cb19b1197e3468875071d0ca604b809515c635f4194453d8e3e050409d8135018e0d543418e3f012e0ccc19b86450c8e)))) (q (q (ReplayFast.packedGroup 6 0x2684353864b03ca07ac0b046cba45248aa35ec04717e11abe229833507621fb221dc79d17910ec619a86af08a656cc1d89613103a1f3ca48946d0d064be405184171bd60edc1dc875b045a0bec21d8b1b0d1a407c0c88b468877524440e843b026e1972357c6bd28c60cd42d5961325f21aba35ec3b10b56584c40186bd076e0fd44b586ae8d7b1c7c35e46c38e7a26d235ec33524ba1af4855877106420e7a35ed61306160f943b843b19f4a03a41d889188c13431c3b990c8891719ac074443b937e50dc3048e3104e2277a1d8c43b07ea584c19a8457091611ac1d886af8ec21abc185448b88760fd4b0983350916518c3b087e90d5e2274190873d2abe3cac86846af8d5e26d21d8c2930cea27b4048924f07620d44aee82fc8877584c19a80a32a9e497421d839f0d7a207423687708d7b2e1c40e87bf10ce08cc19087aa89031204790468d8d1a3144640468d8e7a1cec626467588ae533a32ac6551d2519c60e481bf1f3d196674681b71d3505ae0b58b788cab26bc02891988c67128ca918d9e837b3a5c0de8e888c3b1a5c2ef460993c241f22eac00323c116fe90e85a9102d16ae07489188aab06142008fb48373407478181b91fa9124e6da941f09261c344ed852c89ab39e47b282751eb5134e848827520990cde19b8ef289971be48bd43e981aa36121e2d0552b923baa19bc00d06661344770433389ba294a0abc6bd07890036775914d09aa44b2001c00d00060cdc43c400d82ae0034199833703890afe34e89f7090d071610f8769163e081c5b341ab8ac2081c679415783560ccc6da928302ae00340018337073a07140a0813f0ada0e9442880891ada3b5c73784fd1df60ad415f8c05050252a20e2c00d03560ccc6da92831a460cdc1ce863f038a154c10f41c580060cdc428808906663bac09a8f7d038a081c61d41c580060cdc4288333060e2c7c59283e9085e528c3c041ab8e3e055c0068003066e0e744288089223e3bf40a091570356132c9f781c51c0e0ffc87743a5874a2ca211bc56d0b7d087e5958207173906ae26581aa838b072c0e081c5105a3f3c9c98fc4838b405c9c9900883571c7c89f4157846e1a0ca0c81ab27d6502c0e28003030a10f436d92bf02ae0e2c1e783332422014435092e10d6a09ac6da8a3d0cd619640068337060e0ffc7038c410f7a087c31f41c5835608dc0e285c90d06011c9f584a48583191496f41c5866e06ac11b800d03ae0ccc00184d3148e17241ff940b058207140a289ff2ba1134e20081d68583033406482bd2ba2071211bc2c1035600340018337046e04ec98d84d30cce16b42aa83ff0802071415f82b3247614b432a82808aab1c7c2d6885107de111a294c3ed23d1134e11b8003008e027c98d82c1001a0ccc19b93ff254648446da86e30c5e381c1ff838f07c6111e7da81b71fe908de16081ab001a000c199833709a64ffc22380cd0cd2051438f89ff09524684a418db5275e0414908862f1c0e0ffc4be838f046e1b0a269c2c1001a000c19b86670b5a16ac2ce84d3247614a41ff81c5080114a6ac583e312f9134e2ce85ad03564c2433382c1001a000c1998337019a126c0a2865d0e3e356c349865723063abc276885709a60ffc4be8af107da0fbc60a8c6d18ea064431944d388b21af48e28990858306ac006800306660cdc9d5835505821c7c34c8529261206bc33984d30b5648ec25381c508020f8c3044529888e03340a289ff05a6520c9d744d3819a33ac0a242c1a75606ac00183330582134c223c4a5281a3042160d3090cb9071621e96288357000c1998337027e15b491d81ab0d3a071416086230e3e19cc22384a70d6a370c33842c1838a06ac2b6869d247605040018333066e128c92c86b51b8615520e2c1ab0d2215b462586970d3a48ec09f8141001a000c1998337038a128c25292590d6a003c1358554838b4fec91d859d038a0b0437485d5071e127e1c8834b07fd07160e2866f131e10020d5c56d247604fc0a0800d00060cdc0d58e9500a24984a1f85a5094e199c35b86e3093e1a5433782d1083210f432b8181004213c224fc851120a0e720d5c56d247604fc0a0800d00060ccc19b81ab094e1ad43718dc30aaa129c3768db5094a199c937923b0d2a127c2949199035d14a60eb862b2365127e2d287b50cde263a0d5c00f00a219cc98881d7077206ac7528400835706ac71443298652529a1aac5ad14790036001822d0ada127c00682bf2616014c1aa83cda61212a21aac003045a15b456d871f000608b40668355028a3abc30e4355a7de1872006c71f066e000c11680cd0ada0034949930b056a0ccc334852909da21f41408ac705821934328849f046e0e7433a8281158e08b49728355251a4f1a1aac92506aa17f2140c3ff042e100211bc14510ae52a2006c71f093e000c116856d019a0ccc19b82810d061724563800d046e116434681452952156c200834b042e005c14a87cd05a60f32346c003093e08b42b685c92546188c33ad3ef15b618761ce877f15ad0036116856d07fe52a49e3813525464c6c1ce86230b5a00341c781a90cea3ed41b1855316050a06001822d0ada19a406683331312187443e8deb0a5a193c15a82c107622b1c60c82808c3b0ccc001822d019a15b44c4861d1ad2127c2e4869308b258c230ec5a924e205122e4c56d1bb5) (q (ReplayFast.packedGroup 6 0x3fc2257c4af07391336193832d0fdd0a8e51a84cd1e320a8c79b44cd85420a94827449989320fbc1f583db160d12662948af2892f47d452b408981120e72006c00d073912463bd84850b824992244c5c10ef5121690f95fe888b12441ce42018c360802215c55307390f7e310839c811b375c04643c78b3a357a1abc18b04590d3e1f79046866f1cfc2b19640863f19147ef42bb8d02270a15bd22d0032006c7b3428f9d2a08b2137c97d038209ba104c64d0d4508061ee879907be1f820c5c6690ada4e220b4c681058247b20adc20714c5039625395f70949038622d9518815b4684376818b0b6213ac253408f820e1edcb0080298ee2023c3bd8029061610e41f288b5015a0fd47a5849701a2038408086fb0ed20392056c08f0ef60cb4014830b063e10e42b480ad0aee0344229829310362464104879b086620242e784990e6a3462072cf6f038e3dc2056c2d5011e1dec196825501ca1bec2ac87692c7d00a604783f712ee00a43bd87710aee15a408080e50df60f6c12a876920fe3d8a014c0ad011e25dc18f84391e96068406880290e32056a056c08f12ee0c7c21c80ad1e96034438c8201004a056e4018168815b023c4bb826707ee0c7c21c87710aee15a412a828f08aa056c7c083db0f8a42048438f631bf240ec3828d8b015a363a147c977011e03943bd4201a57205a63bd810101ca1bec3b48f8882bf0d2c22883c682b711548ef80d1063e206c1fb829f0d0a1dc42b4825507b626cc48c408f80064c4c04784550ba9023e074800302be023c04b81e703da1c7c3b8815b24a211e412785bd0d6a260c39b84c50a41056e047871f03c21a240af8d8303da079c04b809501d2000c21c839d02b60334af287510592272c14a8a2528aa0ccca698587053a146c3ae89830a0d056e2b788992065023e0af831f08ca1a240018439011e056c0668489019a030c0748003020a006c0b482cb0e6a0164a4c41698186041403b8133019a032400182bb02d236d438f803526f105a638f834e82b703a400182c9029a050c16682952a16041403b815b26c6145c38f8765099e27320adc2cd0ea215ba047c15f01d2000c21c808f028627fc127934713fe0a5408280770ee24aac9b9925102b605a4ae3839c82d30c5430a879b1239056e86583150aed023e0af8689282a494418f80e908ca000c21c80c90186033491392b1056e093c35c86b50d6e36d4047864b0c86193c342842706ae4a440ad8f5303e1023e40b87d327063f6c0b48357084e023c6ec87f30f7e1b843b788250fba08040ff8f0e82d307ec918828f1b81057e18f80e908ca1a24001843905260cdc222848502d20b3c064824f0d6a366c40188092566000c14980c9049e1ad46cd86b70186494407484cd03f6006c0488f1d02be056c0998dc1264210ac3bf44cd80064d0c244c56f0295121600184390e6a1024a5e86eb00b20534009800f01220d5c8ed815f0d8e2ae44b54445852603a400182c90596030c0668735287a3d5402c8d9b26960244404876d276e057c6e08cf90dd205d42de801b0c4a4cec3b2433785261a240018336885f06240f8434f873a129c242433395c61614199431f8962220c3bd4301a97e166a121c437212908d611a879f0e82222a07fc1b507ae0e54195845d00061c7ca9a83f906b20e7407f8243217e0c0404a809703c2079c7f78fab02a20c7c85a84cd09ae4e1c85c90bd10aa04dc42d922d1ed2170c0cc431f887a3a9437f8cfb14490c0641995cb262a48ec71e4243872a000c31481e503da3a947f795c7262a41d41d089f7219903fe00186690ada033407f92ee84070904574407d887a000c359845b06020a4c1a78dd726860bec277831f1c76080c23b8243174a2d2c1958003087a13bc18f807d17621bfc38f95c684870c041a7845b0d66375c9a184890526000c21e84ef063e19d410184771c761d7c1218b2916822e6c5c6844906560f5c2178461118224e40a585470f01090e3f38301069e116c3598dd726861224149800305f610f4277831f0cea080c23b84450d0601e403e8e3b0c3e02d4a0386650f462cf4592873b0a9a01644f38cff0af2090c32b82cb0cce182c5cf857b174251fc4e947a38cca2a5ca279632888b2ecc5ce8b4317862e3c2178445065620023b9c71f14fd1b2e31381f084071acc22d8dd726860a4c001834f060210f4277831f0cea122430f80b50df61e4c48c87710ad222d4332873b089a016c282809111c623a41a1895d2c661ea44bb8951111a063c101431f93da0c7a101c86111464b2c06e82030cfe1bea33ec56904aa15da170c42f086a20d2072c2e1123e039433e46af8162109a31bcb0b09890cde7088097025e4efa199c095114d00360068333066d11de40e820f8762114c19a90e3014611dc20a84170d5e1dcc31b86cb02ea05ec9a18f1d2152083a365c453066a028c23b84150d5e1dcc31b871f2c16079c20b9261279e1b2c1a64637866a028c2298477082a1abc3b984172c16438cad983b10c6e3d240f080fb0d961c7c1a6945d125e1c7c7a484a30d6a364c366875d0eb61a3429891748c6f0cd4051845308ee10543578773082e0ec43d186370e3e07c4313862923960e7451784a31b16508a3d1c3350146114c23b84150d5e1dcc35386270c5207b48e5814d281a1e7638f877f890a0e723b9c56d1bd6) (ReplayFast.packedGroup 6 0x1dec3b880c107f20c2406380e903c20952063c1e1129e03a404b934319f62464063831d073d0c261fc81a70ef6030404a809703c223cc455830901ba03e49a18d7d066633ec45b853711a50c2645580e904ab1c7c4108f8d03fe4072060c771079e020412a88f3106a1a2c4148309050e221444880c10e8d09563b881a70ef603a41e78081129e0d942bb95010ad2095423088c111120a1a0d3c361020e138c0d3836107f1069e0838485034d0d8601484cd096211bc1fb802920a20d8430bc71f2069138e22e95fe873b138c1ce44db89b60e72043c0870739020e041839c8a9315241ce46118c2e0e722b3c5670739136626c839c89bb13741ce460f8c220e722d7c60f07391346268839c896f12dc1ce44b5896a0e722c6c6250b5d12ee2c684ba8b0b16143814507a452141a0afc3f102bd196633886588a7b189c29e40f78e6a03da1ddc56d0775055e22c815681b71a1406d476582d62b422a9c5531b51023e0478a328e9f50343f247499032201a1f4d19f07d10f8e0da83e2881f0c3c2074741836a056a1aac1df06a91cce001920a8e5f1b1c39947058aa6545a368c5530da1121607484848d671b8c951449191b21242306c6850c191aa6b1e84908d13000c4f6463b8aa656f227ac66109e9095e06482568c5b1bbc4524545a7de1c1c2a542e380360b8a056c6670d023b342be91990e2216e4915800f015915066ff80fd1475135e1ce888724b220ca1dfc4d707390cfe2a2863b0a810b86170894f067e2584462846106560efa310c6630f1d1866a9f8de286cb0d94458433fac66259c4e288e08183030445543398672000c19f46098cd218b22f7c73b18dd173630c839c8b8f171c7be81111dd5171e09492c288cf1ffc23387f88b8b3e046ff956b147514fe3bd86290cd21a8453a857d0a7e19dc0ba8e770a1225ba29fc6290cd216bc3de857d0d42151c1ce867f034629c49fa94ad03ea12b43888393079e17144d7879523461f7ca23894311da171c75484e70a7e07fc74b84db1ffd171e71b84db1ad9171628485b326a627ba2d7c57d26624c7c0cf86768b47477c21b817d07ee106c44b459f8ef6477c354436186c21dc22c6c5c7201a17348b444bba00e44d42e5914289171cfcab94447a8ee195a164c75b0d1a2352042c085073909be91d95a71c06168c3d784a7281e469a131d5490e5d09263bb860926f108462f485ef07550606363872912c9056e108815b14dd044e00180e90c424dec0c08137088215b413785c50d3a098c0f6862903d2078c38f90f502260c0c12482c91ffe3e742c68b9e849307440744113888203a471680030c4203a42e2869d0882122c3fe818104c61c7c2b6937b0ffe18a40f183030bfe1e5439a8627073a07a40da8137027a151c0e882c9022609247898f4d1f3a243c49e430388be433a164cc1503fe3e32131c4410916188407485c50d3a1ff40c082630b5e48449c642638882122c07486210ada060409e85c50d221a743fe87ff0e921c7c11680032a66098c2cf85a70c4619bc27882c900424f5c344844684c7110424580e90c4215b40c085c50d3a1ff43ff87490e3e4dec3178263097608b43448302897703a4310856d091611042e2869d0ffe1d243488317030207447104303845a04dc00184470592107418181c510a212ec864832b1649098e07486210ada122c22085c50d3a1ffc3a486910c5e0c5c0c087fd0e3e08b409b937b0526098c1648e210932111a344c1cb03823e7230ec315199909266688c27049234aa191d165201a44d47c18d3922d109be0238322830303a40c094f684074d0c17f41d783ee075c11641818406060407486210ada122c00184410d3a1a443ff87fd0e6a1d2402c864f0cae169c93e92b50b1205640f7826f0459080e0c080e90c4215b4245800308821a042e2869d0c4e188c3ff822d0e6a1d2402c83170c9e18741378203030519d61ce85f323ce29fa0c0c0e9091611040c094ee8c6705640ae828e830303a434181808407000c02785850091060633a86890c661eb410180e90c4215b42458003088219bc37f85b90d661cd43a487f500b2517c32b84f1002200840c046b3891603a422094d68d1303a4310856d0916000c220874f0dde1ffc16586950cdd18ce24580e90c4211042b6863304061acc3408705120e0e0434487378ee60e72382c39d0e2e130453f46b3891603a4310856d0cea080c33786b30cae1a8c07486210ada000c22087f5059e0b2c061837f280a13c2359c0e90c4215b4245866f0882000ca9980590e6a489c1654689a8660a3e0f8828e8ceb03a4245844129ae192c10180e909161fd4351464f8a2613c40578142840703a4310869d052e122c22087ff00061cd402c856d18964dec1ce82810c4e080a23cc47903aa070c74c4479a01e06fc77b42c9800604f423c82c88c9b004c00d809e8c43348c074461b83b2526a30ac0af0291182e483922a8b9f008400d81048b8303a440f80a28b0b000c064923d13fd152e2a5839c8abb0e7438f854a8ab315741ce4323a4de0c8c253449181d212422a9c48b0cd61242174c04500e251449f793930d02154c174843d013a027c0a494191d8e009c3e58a2509de19441678ba90fea155a2a9c69d0c4e281a174c4c50d6a0ba2294d23b27fe14247544521835e261c7f74507a41e4e6c17d44cfa6a2))) (q (ReplayFast.packedGroup 6 0x2e7c331857b0e762e7c7328e250b2d12ee31382f8890b46dc8f341e18cce3c8a060c057018207840f6848508f912363ca91990a6112169368f232776191410d447d80ae03040f6847d0cd23c8a23ec0c100ae11f424283f5265249b440e820f283d12160608fa500ad11f602b80c1103a07b4a4b80c086db4764a524361887a33b216cc5630e7652ca056c2d91635015e07580ad00e2027406081ed00ae199ca07857d27dd015e07580ad00ae07840f683e108c201c404e8041008e11f41b0836d165111f61b08a6288c32e7c596820b14ed0f861f083e78c222cb21f0c61114ee082c5cf436d888a3cbc08591cf1ee50d864fe836d14e60d8453b436d93fa082c5cd8b9f06c311147fe91cf20dd0b66532820b167902b605680eb00ae15c2056c057018207b40f382c1015a064e023826b094902b60f680c10582079c0cb81ed018253dc0f681e10182015c07582c104360db41998dff27ee1d741f99237015a16bc0c982d906c23422056c2c1043602b21b6c0ad29ee0d6a1b0c20b14d90d6e1ad820b1cca2e921adca770f3229f2056c71f015a2722199c33306b6443c6bc915086b7134424a9116866744e488183bf226109ae33394e481ff415c8268d79209103ae1b08137027a05040f680ff06b60be404a809700ae07840f383f90e3e0db4252926f094e48ec07586b50dda0b3457195bf01be09ac199847d0b5e33d48f78ca486db07b4060835b06c21c7c07f83f927de04dc09e814129ee0be404b805703c2079c180836d0cce03ac2dc85bd15c61944a1e80df285a2fe419994472ace18742d7873f19290db63c6875d2242459c6bc914086c307b4060868329ee0d6c07f80571c7e1e344fe875d0e3e456489083bf22cd0d6e07f81ed0ae60fe207fc095018207840f680ff1d8e2b8c104835b0d0604f409b93b928a20ac446e881686b703fc7638ae300ae03040f3809701ca07b438f868329ee07842fa865105821f2c0a0813d026e1d6c18080df17f208a41b0430984262e9207fc1ed01821c7c34183f3012e015c0f083cf27de0d6c32f82c11c7e50744fe8ae301fe0c0409d80df067103fe18386831c7e1c7ca7b89c906124d0c1b6831904522d9407f8b3686db16bc3088d3086c32e94109956686b707b40f080c127de53dc1f9809700ae0f3c0a0813706110cce5eb833318e90c2638f83092076362c253875506020d6c1958b25174a43dc5cd435b96360ccc5a343098e3e0c2425d8ba1125a2edc5e6832b0cca0d6a184cb1b168e2cec2d7819284131a0416089d50a790666323820881bf4d0c50240ad8b5e184461e4057818207b42e481ed018207840f3805703320d84340871f239e0c241058b6d288e02b406f436183da07840cc83611bfd0d961968b3c86c31c7c8e783338b5e511a0ccc1ed0182473c5318b2b00ae07840f381991bfe4fbc25785af1e66042c7bc41998e3e2db40568b2d0c223cf40858f82815b1a0405694ac80af07b402b8199150e0ccc6ff93ef0b5e12bc32d433380ae066454281ed018219a40f081e7079e55f454085191c8a17e454487bd0c220f9ca7b8a8a8333015c02080c103c207b40cc8dff0d021c7c7f183098a7e29dc3089446833307b402b8a75008207842e193ef0b5e12bc18481ff2009015e02081ed00ae082c5ce80e3033237fc184cfe327de16bc2578f7883330104060866903c207b40f3957d0e3e2a0428c8fe31c8a511c06fc611173d015e02081ed018219a40f081e7036a0c24977871f150214647f1809d1a7a015c8898fcb201a3e0c84b803d02a2088c595913501be12bc413885d03310c26060866903c207b40f383092afa0c462d78dfe86132a0428c85af0c2237fc7228b2c860342d485c8d79217d0b664b490fc85af095454a831515510956196831b18a5069e20e84130601030606083f52bfe03a406083f5133603041f983f507c103060f68771034e1dec07480c100520fdc828822704aa0b5c3ae89830612459c4dd82d8861318442d7890285af09540d3877b01820fdc11380290ee207b416b83110e3e0c22188c1e703da16f404a809704ce3c2c70784530d6a1e94253863d15c50c26113905108fa16bc45d4271a1724244138904c85af03041fb81a70ef603a486991e503da095491b80952426078425d88ba84ab069c3bd80c107ee089c014905101d202543b881e103da079c5f4871f05ae0954869830924563912184d0d3076613142fc42d78eba260c86582d720c90b6682e909904e2431212ac57d0b76190c9ec40c5a11a42d4138904881830fe40d3877b0182000c0748095012e1dc40f081ed03ce10f412a80c5018e33eca0e8ec71b7a1e2c9f7872127ee1ec43e986e70e660b3425d848d027a230c2a49032818b07b40f08771034e1dec04a80c104aa10f43d48689000603a41e7836d018a33eca0e8ec727fe161c9f780910b9e208418487bd0fa61c2c16c88ff123e0c44347430986120d9419990131f0a44ec50c836086cb423c8018f77220e0e841b0c8a91eb10cce6bc831d8e3e4512184d14b22e235e4895425580fa099a062c1a70ef6025c07480c1087a2b8c06287a9000626b438f8821219d03160019343018a13ba063c0030c3503060d3877b018203a43b881e1079e0fe4184894f018e218c33c842d063a001423088db117a33ec8c98ae32a42031445940c7834e) (q (ReplayFast.packedGroup 6 0x4b609681270e3e3bac266c69d1e0511ce76e84951dcd0dd60558374886b3b9424a8eee8823013496e440f8ba2355411741d183a21d74900843d0821089e1138b9a880b2cac1058b9c866b0f2c19a43f1a2d235e489143d7870606221c5c107065e0b5a1c4c4af067d0e1619787a900521332193c32d064e0cbc6244365865e0d921bac50d09e10c7e50a831f0d020eaca9143498d023aa21a3c047094e1ad42624335a41e0f22170c00f09510abe38f91ee84c74fbc757814a844f2ca41058a72838f0b840e3873d055e000c131875b004a20742ba41c7868e098c1138335000600941a48bed195a03bc40e926d038e36d47c6813513fe16a412686cc86930b8439d802500060c1c29b95431ab90d1e157800304c60b8401283070d1a49b43af8537068e31343328559232d0d1e170802524da1d7c131822716821564a5c42e1804a062c17042ed8c32103a170c2af1666000c1cf82af044e2eecaa48bc280ab156402a42af81fa0092142ceff22b2286c8a042638316009211ad0a90289089e012881d066a000c1138025031613dc3f4875b0ae9089e0128335044e009407e80250006062c3ad422792822dd2112d41b01e60464450420d8c7218d497a408d88ae02320fcc71f0856055e257912c81cf115c3548003073e13cc19a80e70c7e08b2073c73f09e6000c3ad802501ce050438f815702bf1a748bc415787e6075c3c8838522ea43b43ed916281cf1c7c2ac9154804b16ac11380e7004a0fcc0af845d02ae03a400189670eb6208443783eb21f100960af802502ae08b40fc842d040e0d3c3ee41f982be000c239415f82ae000c083815f124e20d4202883710c607e4068415f82ae03a40af891b0cf22e9413180d082bf000c0ab80e912ce1d6c62b822701ce0d2c01283070cc610d43f8895b12ba257c47e888f02be0fcc1428a3704621ea421b8451116a090c72f81630f2a2914112820d1171089633187e7117613d4504415f8006055c0748967004a1d6c0af80d10469057e001815701d2259c0128663086a1fc44ae888f044e039c1a5858b05aa28dc11887a9086e0fc412187610abe3d840af875f1c0e4baa073c0e7044a22ac11289a50006055c11282af060e009433182af01d204344a789c0855f03a433c423b8e1a573a112c15701d2000c3ad896701ce00941128ba5046b162c4108799230a1c848bc422581ce000c0ab80e912ce08940128449046a246c47887bf07ae32ac46089390f82190211ac58b01d2251c170422581ce055c012858b01d2000c0838835080a21a43f783d705c1039e45a800301d2055c11d80d101ce249c41b81f98fde054c42740e781a2009400180e902ae259c11d8663086a1fc44aa8891081e1b8418380d1051a198c21a87f112ba223c4a48a37007207e43f3844f12aa22bc448840f044a08d47b087630ece1b943a383470692039a11dc0d110ce246c131867882af03a448c80030476055c39e8835004a0dd411386c307ee1fbc39a82d50a6e1154a35895512b6257443088fd12720abc0b1820d119e291434282ed10d2495c4dc42af8006218c183884f0ed2378c3c0818d0a8e07bc012858b044e000c09d8f5d012e14ac8d0838e82af0dd40018537004a198c3f8895d1272055c00183070efa1da4427415786ea055c22788b482af0dd40128663000614dc3f8828d12aa224411d89790fce089c18388af0686055c15787611ec2089c001853706ea08ec01286630fe22554448815712f21f9c14688af06860c1c1578769069e1a1a157c4370cc61fc44ae888f055e02d451b82311272162c1fb8389071605e41fb843708aa11d499291a10a56151c3c1415782ae22aa11dc00308e61cf41ba845d000614dc01286630fe2255411d8891116a147e20786fa86eb22d4142844901a2000c0128663060e08ec39e89c107d621ba142c0d10f51066e215878282af103c0cd40358ab21e0a012c78f044e000c183802501a200d443c83f3018203a44378821123208ec39e871f02ae1e0c3d4893f129e24020abcf0309b2286c892914528364c543664035804a0344074886f10421c7c87a83eb0f51009611380e900060b5419c84370a3e0fdc0be871f006a0d2c4cb84512862382429f906d1cd6225c4088e752ad21dfc3b88025243a370c9f08565275a15ba012c34b086e009427d8157100a34fc39885a6806b0b5419c82270a3e0fdc0be871f000610dcada93970ee200d42be86250d0a469c9fa8897026a04ec04b8ae30cee1084853958c806b000c11395b502fa0dd4a548993028204ec1428035278d0dd600182272b6a05f4074941b0a9207bc6b381b31aea3d5c03d827b06ea1dfc4b3813f1bde588a2a4c0032b6a05f40a08135027650bc5718f5d20da1ebcae0897e8a3f0b5419c80030a3e152423784630ae6261c0d78761203a516433e8fea8ae70b54074857d0e3e15cc3368e612c421a14aa984eb1b02204a2b9c9670eb645e22a4c71f05aa0ce428f85490ec2426c4a882d50cfa42022a4c2d5130e06bc3b089510a92516433e8fe68a9306bc4c389511fe9147e1138339086e000c38c83f108a256d429f85490a3e389c61793d70c62273228fc2270672000c21b83f12b6a1524aea8719243a386c45a8631288e147c2d788948a930ce48d282268a7f0d2ca0d85b51fb114de21a839e89c72e7c2228ba50bfe) (ReplayFast.packedGroup 6 0xddc117837301250dde20787f883031b0435a8da708cd01fe012871f0c5205a43bf869d0d22071c19c807f05e20bd440a407f804a1c7c31481690efe1a5c34e86910272000c03f818114720ada1b9cd8b0ba1060600c83731d0e060400d801909e2267a1b9c7ff0ff2106421f940512c50ade3ad868d22f106ce012822d01be1c7c31480150006483c0d986910d3a1a5c91684c1001e1b0435a86bf1b4e093423382b729521a3462b41b3802a46f400a8003245a3abc00c80d9028905a62529261086104fe09f910314363b6a09fc4d90869037e116802503ea00540eb8155036601e403d8d67038e000c19c813f1b161a0c22d8973094e0934a5480de827f07d40eb8155036601e403d8d6700061c7c09f94a909be552c1c383730aa6074c13d413f8e3e075c001813f01be137c1c38556827f10340eb40df8e3e00940e38003060e11ec1cf8b410e7e00d449a91932c6653dc5a54015804a08b40e380030d02189c19c81690706050409f813903ea067c00a801105320ddc06f40158c4e075c0d1801524c21c7c26f868129ee18343ad875d06d648ac37994a90cea17ac2164383838e0ce4012862726120e0c38f83d487070094313865f026a04ec04b8a051fb608220b4c1c7045a0ce401286271d8e05a409a813b02822b8c32f8a0482d33b1c0e38339004a189c34081f503ae068c0bc8f4726860a640b4813f140a0dde328819923da0d9c22d830482d3071c19c80250c4e075c0fa81a31e8e0a640fe8ec702f24d0c00186a702d2116c691830506ee0e0c3ad8803085a074c751442d8eb61a34300440d8db6155a1eac1f503ae152c0aa920687531d940c28cf31f710e9e2578c7086d31d5c012435d838e0ce21a2c6b7093613c21a1c42b0ab23492185cd2300490aae1839633052b257449c803483a70e7c39f81d2851b071c0018308851310b41cf42878d3a0734779425384a6446c8a984d91df1094e129911109ba3b7a129c3bf09b63bc2118cb2d040e2e7a082c911020905fea0689fd029903a60e3918c81a305f4ad0408f8b5e1f8a014c08f01d200a401287a910421dc438f832b219d023e01495fe80eb0fcc1a5881108261c02014c029038e1dec258846f01a215dc501891908a2023a014c77102fe0c2c03a856907aa52bc48c80d10aee16e4236802907f905fe068857708aa01d48ef888d116a16ec118888510c205fa118c07508aa477c44684370ee203442bb83150cfa11c41e78089050d00a6014839e82ff378c37d40d180ea15a4068830b068a0a541ae828d12b620c444f83d50f360da40bf888d039a30043b8417f852a0d74146895b113e01d42b480d1061600a41cf82890ee1034616a80d1259e114c8ef888d0ee20f3c21b829506ba0a344ae8939111e256c4188955114601d42b488b50b3e16ec226807d073e0d3c39e83210f1e1df43af817f0f7a1f144cc88ba82ff1e9402c83a707521f7c206834304a61e54155842705fe08c4a4280fb02fd0d7614a82d501a2114c2198537061601f42cf429585aa0344a578918851b0a341cf925d005201d41fe802900fa5802146c2d501a2114c39e8d5d0fe21e4c3108aab0616477c3b88321116a223416a80d100ea15a40c786fb051a22ec0d785210f8a133a146c0590d0a3aa4215871f218e142c85e4153835e3fe203ac48902a615dc1d88075096622d20a9c07512461dec01285cf02a60a341cf415392321dc445a87a1052a1e4c0a986fa852b1dec01285cf08721dc403a89190f361dec14a83df18010b3e276924c852b250c4a288ed23261e6c066802505aa22d44639285059e0a5437d924d01de151c10642cf804a1cd439d82cf019a1e4a146c28d061e246439e88b5089e25e41ae88930a3d01d603a888c88a3278c37d4075923200a41cf873d0ee218643bd845100ea0cea228c029073e1cf43b8861908a2167c236461980520e7c1fa80250762502437e82af0615173e8c6830a8b7b35e489e45bb8ad2063c45a45b9862a37ca2dac6c72852379a2d5c5af217d0f061e085568b4f159c52d457b95ae169c2bd8357111a49b43af8a4b25e2038c56245a7ac7222321abc357111915ee446822d0316223440e80cf073d122607484888a5f244c3a244758ef245e2067c22d08ea1d2c3a8961d125649b4a3180ce88eb169c297822d125649b4067d41f052e1a0c33486a50d4611547d284392652499c23a870b0bca361c9d283fd019e15ea297c683045a19a435286a324f203540d8862f0f9214bc28c8515093654cc3628a1f11ee36aa297c1b10f921f34116868301aa116433485ab0d8a587438b810111ee13ac297892b0872499c23a82bd01420edc26a8ac68b571a0c06a8db50b4f518c49545878a1216ca2bdc1012a3627dc6c0807f1af515d6209936a8ae710ac52d456f8b6252722b2c457052638ea2afcb9f088a2e6a1c2c9f326710d9619382cd131a0e2a0f0c71f001905b67c18f7b1af23dd2096c365024f04b40838127022e04840f0816d070a157c27ac0c12a0d0e1638f8f0c82db0784096816d020e4b5c0908127239e1c7c73741e1820e04b41c284f5060e0404954870308a6477c0f0818889eb13d408b8127020e3f942afc71f1cf113d61c2801b001e13d4abd81888a933cf479a8d791e6114fe9fb855689ef4aa40c444f5870a0784096c38506ca0c1c09681ed274d))))) (q (q (q (ReplayFast.packedGroup 6 0x23c01280751666000c1cf873d0ada0a2400283ed028e24fc46288d1163e04c45954147860e1e0c2158b2a811f0014103808e827310ac1c4408f80ea071c5d28003073e1cf429b8307011e2d9c09c8b9b052a357209cc1c7004a15b45ce813188b6009434185c30455023e0e38003073e00140c882ed173901d6012866b000a170c0da81c7103201d40c8808f24f604c40d894f7043e090424284af228904c60d483fb02a501d603a8372811f170c04740758b8601d4047c005036a1b640124075804a001418383ed0006081c40c839f24f62c841b48b290e7e00d449b893f1062231404786f70f7a051458f40159dea286c89b4005804a00542b681391a4601d43148005165a000c1838b33073e2cac33187990e7a10aca584005804a00542b68d23004a01d409c8131028e00142158693002a19a42b6957d03362f340d9918916ea116c115c36f03f106ce001839f089224fc46289dd1695066e001839f004a01d409c8147089200142158629060e1cf43c18935127e464c462895713ba3d7a0a3c02500ea04e4002842b0c5200542b681c700060c1c1cf8b9f1a462e94732873d0cc652c2002c02500ea04e431480150ada071c1838d23173a11245a18bc3000a2ef209cc1c702722b420a2c8190ba104e609c8adf004a1d5c00a413980060e7c39e8ac508920c1c56389dd118224e40cd8ad6826300943a68014815350cc0f84075804a172400ac1c7000608b400a8075028e1c7c054814102720ce409882f9028a08ac1199323036508ce4e6926f06ed08ae1468024836751ec9e4943323b9051622b800f245a2734497924300a2075c1da822b06ee05140d9422b8dd2374414d41b3994a31242d794a6828b0d2c0a294a7046641349688ea0828b1cfc6374131834a07c4098800f00a22734991922b27721f448ee4131834a07c422b8131139a4c8c7ee8189279e0d4412e922a82633f7493040a98e3e009400181450276152c02680d9004202a40d29309085d02a60a280030e3e04ec2a5804d01b202a400690a902620d7422b93d1241e0c120a2c1c70672009432f81c7000608ac0a280c1036653dc221422b8e3e000c09a82f305ee152c006830b0456490c2558e07046908ae001871f0a9624bc0068025038e069417c822b167a369c146902a861700949848eaa8367115c0a28a05077a2b8a0c0cfe11d2e09d47f44147845a01d40d98147038e009419c82d50e3e1a5c34e8691027205043138629002a0e54001810705f20c2c9d48181167a087400583e9081908762078f74801707fc005886b0439103e73c92b71ef510367ff9007256e3a5a1f4c71f03420794a5492b907d10d2e39f8cee828f009438f86970d3a18a46ac814686171c7c0a341b3845a01d438f830b028f00943148627028d04fe09f849514363b7a09fcee909b2441a059c13f22623bbc95b910e80eb0054012822d00060d2c1f981b30282025405986290c4e078c0f489fd102201d421f840d0eb61c7c06f819da2aa447424a913c816702540a0813b026a009400182c10cbe02cc5718f47033902ce1f9834b0166281420e841720da076c72341b3845a00540d983f303ea06948d395a7056f50cc39b41b3845a00541f980250c52189cad3834b038e009438f8339081a1dfc34e82b7036610fc95d922e856f071c19c845700061aa43ad82b701be09ea206c457241e55a49764387a2aa136477d40578ab243d434e90e6802b005402b81c707f210fc01281c71c5a0ce202bc22d002a015c06f80250c4e18a40e38387081a2e842718b9a881b0f3c2068bcd179227d45cb440d88920c1c20696431769103622483070cc627021c3c0250c4e18a45968373165e2ccc4d58b2286e7071c592436fa79251ec40b42998f32349a02bc02529ee0dcc00a822d00060a6406f875b00ad0bae21d8b8680af009434081c705824c2402b83390e3e15741bb860d24c229c49154299838e0094001875b027205041b98681002a08b419c871f05d6037c0b4941b20560dbc15b869b08b6183414c922b0afa57ea1b7c71f0eb61a341bb42eb87f20ce417a82eb07061914329836f29490a661b389f9060a105c2128299088d0e0e340931523da086a1b9c015045a000c1b9814107061d6c1c38eab03a60f521b7c69508b6205c1b7921d03e10f5638f8376870f000c1b9875b02821c7c0e98168870753dc012428da9ee0a321bbcefb22c64b4489e4373838e11f41b98377094a15721bbc0250cce4bbc01243738022003c6b381f11e8e0fe211ac6b50457484c9cd82348303060426041b380061d6c0e98f07228e4adc89341699df6447426d916281bf000c0e9407f8d5e195a02ac4d909ba445200ac22d002a01fc0a0813b026a00940b480df03c618a44fe80030eb61c7c0e980552ace2ca206fc0030eb61c7c0e38339012a050409d8135004a0b0432f8a0501be48b44e481d3032716f488e416982820c2a06fc9fd0456064a03fc015004a08b40e3800301be18a40b4871f03661dfc34e869700fe003c6b381ef02f2013c17c814703024ceca548b3c828f0be40e380030eb61e343ae828d22e901fe06f8025045a1c7c00a862902d206cc3bf86970d3a01fc1b9837726761c4c0a34377800608b400a802501be18a40d9871f02d21dfc34e869706e6071c19c85d11b160934a5482b686e700940e383390006) (q (ReplayFast.packedGroup 6 0x3124255868c8d2b09f407f4693800648ec16682a3073d0a1e00190b880530a1c01440c5818a00a20a2c14500510a261448028828305040144199833200a2348d6170051039e073802881bf037c014468f8d9600a21c1c38300510c7e18f8028897712ec014436d86da00a2112c225005107460e8802884d709ac0144197832e00a21a4c34900511a2e7918028891b123401440cf819e00a2344cf99005117262e48028841308240144687914200a2079c0f300511a164db80288317062c01445418a8200a2072c0e50051195632a802885770aec014447788ee00a2107c20f005114f629e8028857f0afc0144241848200a2341d51d00511a0647c80288cfb1d24014467991ea00a21ddc3bb005119de43e8028852f0a5c01442c1858200a232fc65f005119d6a5280288ce31ce4014466d9c7e00a232ec65d005119ae97180288cd3506401445d18ba200a211bc2370051199e57d80288cb72674014464fa8f200a2321ce570051190672480288c7b3a1c0144487890e00a231cc981005118d67168028817f02fc01446319d9a00a2314d0eb0051189ea2f80288c4b285401446239f4a00a2310ce2900510b6e16d80288c3b37ac014461b935e00a230cd4c500511826a4880288c03466401445cfa72200a22ded5f9005116ee50780288b7355f401445b79a4600a22cfd57b005115de4a080288adb4e24014456ba8b600a22b4d4970051159ea7b80288abb4bbc0144559a8da00a22a9d309005114de99480288a4b4b8401440fd81fa00a2291d26d0051148634080288a3f1a4c01444e38d2200a2267c6230051133631480288967199c01444b1903200a2255c81f0051127e40e8028891315b401444858d4e00a2240c6a5005111fe351802888fb1a84014447b8d3e00a223ac69d005111b634d802888cf1a6401444518d2e00a2226c6950051111e3358028888719a4014443f8052506471f843f077e1c2221fc00302fe1c7c87f44358c2234aa218c0c1086210d221dc3bf21a910d638f90e0886300a4a0c80c1000613446bc8431027a10d438f90da886b001c91d8481059a0e7a218c0290182000c71f817f21ad10be0f980c103e10c1e014856d000627341198a1d287e4d740098e9503ae050c33983071c9d10b66d381131ea9103e394864e87df433c23a915c879b1a0c01440e181c200a2109c0290d0215b4001814d0196052c3bf83cd0a4a144435a86b704921aac1094357805208b41ab80030ada4a3c1f7440d805215b49848669114214b414d948287df1c7c85e92ff15a10fb601486670b6d0fa614d877e877b00a426190ea877300a434087130e2a17f21c4c5670ab229ca117c22f00510df63868373a4560da6001807108fd0d7621b839086a33d549a5434f8006052a1a5cf0722c2286c8a343278006098a18cd3390537000c023829a861712bc6ff4307877238a2182c6e91b6d0aae75f90bd09ba42fa10dc32718560e7a0d2c02924f20aac0d286810c4e1a6c18280c127b635dca56821b008629141834305a4f20aac34d8627034a07d41f9871f1fba0c1431381f10d02086c4e6865124862afa182c627034a07c40fa83f31fba0c12183c651157d0c169e793b91c0d0bde26d9124855749e415582ed8c4e00a2174d0e10d664352155d467034a0aac06093da8557069499187cf07920fd4674853d03e215740288fdd11ae208214dc04d02990a660ad822c81df29d40778a68852b0a4c85282fa8407000c101428da16a0efc85e4153895e44d20a3c1532236051c77c4289903a51a203fc07f088d09c63cc8a8a821b0c64547407580ea043212ec4010175091e19582d6846b000c0a4422b8e3e4eec0c9815f82be00a2109c5230f0d066626286b527de04f40388003008a50bc127809f05d23b1c31381990f95071e001814c8327064c8b141b394e61cec53e41b1854e0e7a0cdc41328dd06461ef88f682cf3c2489492b72291054e0a992d109b6441a0a9cee91af23b7a0a3d2b722750506116856d149900ce019824706f90436086910c82774d64a3d41358d6a0c4a086d12f256e3bb2073c69d01bf121c2e88db4818b20642b5407580ea125450d8ed880eb440426c8ee2800b031424a82708007001403a8003038e00d65d08207165d009666d85b30d6a0d1400c922a8007009434080350006039ca0c875b038e037c5d282130219037e00280df040e051a086c10d0009039e012881901cd04c61d2873f073d04361ef871f22c503b624f840081cf00d4012868101ce1824076866b000a071c08685cd04610436001875b01be45ba076c0352af20092073c0250cce00d4abc40bba1ce436c26c8ece806b071c01a833880af15641d24039a01613647ff4035821a00141f780250e3e001408680890262050431180390e3e00140da81c70006009418383a500ae00d41ff80e7080100e60a080250e3e04340028089038e188c01c813b1dd6023e215821e807300140e3823109e606d40018107043e10ac0478f39026a19347ae8e591efa41547e380a5044200e45928167017603b44114141800600943118005021a022438f82890262081c596834f1a462cca098c02502821332086c005036a071c428408f81123baa01ac537042600d43328b9a806b1fc48ca83df006a0a643f54075838e023c592808f00ea000c098810d028f2ccc1558b288263) (ReplayFast.packedGroup 6 0xeb638f90e121d24ee42c8852308c10a4617680c106f2010c0f981a5008a151c174836b01020eb498a85f127260efc1e0829124920e761398b3b168a0e642c891688523448c1ce908d11be0e6414843c19fa63ea41cc827316750efe7d3924920ae41242c8906707322e421d6c71f00860694174836b05da0e9e87f91351f8216445a283db17210de629082ed01a202721b5c52105da0344259857d060b4fd4a07809c85d3148417680d105d24fd481142e9a7fe1acc29082ed01a2412c8268305091e148417680d12096030417443058d66148417680d12096011c0d283051fc602747ed8f7b00de401c0ff8c5921210986413887b04c10d1e29086470562200c23d43338ef2458a138c27109a20efc87f427184e2442a182c01100320272169cfbf1af23f02138cd79225902de34680b71e5103be0778a6284af110c0fe91d4849f1b9c90041e78afa065a0d1cc9f0cad067e290957e833716e4223844306a216e42a9819f03360bb4242854b03ce076c29e93450346092e176866a83471484176854b01a216e4221824b03464b9a125c52105da152c06885b9088629cc1768a750a9a4b9a0d1c2270a9e10120cfc19f05da12142a985b9088621d20cfc19f01820bb40f985b90886154c182844706a2068c13789c90fb60cca0d1c5f10aad067e0cf85530b72110ca91419f85da16e4221844706a2152a0cdc051247d06261ad827108c105e600193b4825b000c1a040af85da069470683390ace02bc0b890cb22fa406484f8eff025a25620b8cf5f169502be83280af20ad03e6a538e3d0a3a3414057c7d520cd012e17681a3279e10ba024c2ed0a420344024800304ad012602582ed0186148406881a5000648ac35f842d0092067c2f4818902f212cc2b580f9015e050c0b8837503fa1a42057c4f905a602bc34840f980061fec07c84f9142e1a42025c2ed018614840688003264648ac35a842d049e092c02581430b36066a0c4c0c3099201ec0c4419b852a27fa0c4c60b0c460fe42ab4179800658da024c1730186069c001842f03ea0bf49158711031201241fc847713fd05ce0d1842f05fa4f3a00bc1a702d20774061800329a247441bc817902e60e0431d86f303a6462c06384250e5e000c25f83692152066c00b430f834e030c21781f5000648b4260851b0d6a211c854819b079a0dba17ec1a7018610bc0fa800302fa0aa4916851b2152193c1fc42a98ad6127c1fc4189875a062429086330bed095e2a9817f0a9508ce26b821586ee25c43ba81d7a27e4b4477e40c38ace069c4e6923b0186075c0fa926119b64fc4a1f91a70d6a0ddc10a868d14b20f041b54215834e07d40eb815500060b340cd82571212175417c836b174a38ac2f740c3834e273491d800d00060aa43a7830f089a0d1c061823306ee490c250804d276e3d5492a875502864d8c395841305fa27fa061c0030e9e12cc91d8735059a24ec06186ed068a085421785a50b6619bc20c86fe842b000c39a82cd03ba242410a83f8868f127c187c003034e2734154874f079a189a156c1a507f10aa60d3875b0547074c1bb426f84de0a8c268843a8547435c6bc90dc851b16bc0a941a7879a03420ccd14522d635e489240d18182025c04a80030cd203440d3828d141604f491a9323098a1fec0cc842d0d920b341518229845231241878c528547000c262842d027a066416690c70ace1a32135c00304d50a36068828d000611f4223866d01820c4c388853e851b4e4c0684287851a42fa135c42d0625069e0d3866d01821c7c31c80d1098a514429f41a78006030438f863901a219a404b8095141604f41a3922d098a51440cc86c10d6a10b4166853f0c72000c30d85a30f6503461438627093e034400181a70e3e42fa0d3c0d1018220ac22f871f012e19a414381a704d604f406880030552001c91d82cd09ca0a8a154c71f050e025c33481a704d6034406082a905462cf434a86990c5a0fb2154c32116790a8e651815319490a1e06080d104d620ac143849f2bcd0a1e33489fd01a21c7c889871f0cd227f4001830108be157a135c0d10cd219b4135426fa1be439424a90d884d7000c0bf871f13910346334800301a213446bc826b0cda05fc685426b81a210c4060826b04de579c001871f06060a1a137c66904d627f4068843104de117c24f8287886a12bc3088c731a620f6c0d28d0e84df000c151426b812e034421886690c4e069c143849f04de0be413585af07ca33d2137c4b30182000c13782a38e3e0c02143c45f093e16bc5d0426b893e0e9c63a41a7807e15f40ed826a81a310c43348097012a000c21f813d00021c7c143845f01a210b400382a9034e189c24f8b3c834f025404b8431000610fc09e80010e3e19a414380d1085a001c154845f0546069c15642a984ee1a5484886eb23e1069e089813d012e282c06080950006579c2ea843910ea069c20d84ef05510ab63088c728547159c3ad40d1886219a421f871f050e117c09e80c100061a4c0c980d10d3a0ab415186950d2e579c62442ad8182137ca1786b50d6e1bbc36890ff1e6a4504152858f05591a7622f80c1000645dc34dc55f21fd0346334813d0e3e0a1c22f8693012e000c31380d1059a1a649b983ed87da40a42c087ca8d3312cc0be946112de19443e540d181821a5c26f80d1285d1a5e0c982a30d2a))) (q (ReplayFast.packedGroup 6 0x14e428040db8bfe070c05a84890a8e000c1ab862f043e08c41d285df0cc2111428284e911ce1c6c47e87950b3212441cf816b036e0c947f640d98006195c02c87350cae075423f841f038604f4099848900060364089825121521c7c09582a1139a4c8c3fd95930451036621281fb0832107c0fe81c3027a122400181d9004e0364165849f0e3e273403d89c706de0e8c06d83bf29a205ca0ecc0c90006016424481d283ab195c23a871f1cc1070e24480031276503491d804d26ba1adc25983750386138c2ce8657083210940ec8008838704f424493f900060854a06893b0d6e0dd40d1835703aa3b847798d6d039a070c7448e970b660554290844d035e06b408c82c305c507560ea8e5303923f2c1e685b2842b24ec35b83750d6a4d7491d940d24563aac290856b0afa1a4420c842503b30b2c85441bb92e208540dcd0b925a23afa0d1c489099a030a0b8c48502bb1334312865c823300d4257821e810302040dc407d8f760972031c063099e071c001814b014e044c06c90a9245a0fa2031c1c70006052c053817f0efe01dc08c806305da48b2031c62f00c601f208cc0a70226509203ec44700ee285c2ee40638a8608b202bc00300264822021c73500c611d4233851f00ae010c9378119000610b438f805924661dfc03e81e30cae177c0abc15d27ad046602b80630986010c02b8063250e49bc23a879c8087127c02b806308ea010c26681e32a460462021c05700c611d40218299085a1c7c91983e88233130c3ce40438e3e010c116806308ea0464001932f07123f1c0e590e68233015c03184670232133c33941198e6a0164008862f193e177a063d159224212548a0406b84c61dfa02bc06308ea09ac02b838900d608b41768f81018e127c075c157074d031e03184750b6e0d42035c71f036a018c28f805704d6119c23a80a10efe4feca91926f1ab6167400881a280af09ac031851f08ce11d41d6871f0efe01f40358e77099e0bb472c806300d60bb411684cf08ea0eb424f823100ae0e942228fbd036e3fea035c06308ea01f438f826b075a1dfc39a800300b2147c03581e912e901f600185130c2a327a035c06308ea01ac2db875a80d7044c035871f04d6018c23a83ad0efe000c28f846700fa03ac116862f03760464a29814913960374a6980c7085211ac31f821f074a00d46ae84e90cf612bc91140c78b0a031a075c7350006016438f842d00c611d426681ed10ea127c089800322b242f43c681712822558a03ec11328761c7c135806308ea0eb43bf873500060164216851f093e015c1a1822d099a0be407588752c1210f41c68db300fa106cb1d41198e6a000c02c851326c20762035c71f04d6018c23a83ad0efe000c035806f012a052408c822d0646127c02b4323a0660c4e24f885084d7018c23a826b00c611d418984c10b6e3d52189c06308ce133c176822d062600640388c9f0bba48446ad431380c60bb49158f550956056a057d00b036e3f1a031c71f062602bc19180630142152a189c0af064615c4138819b0a8902be191842d0e3e02bc001831304e10c8e0579523060f12cc2ae41f38b5e45a207cc30d067a0c02074c1f321c102be23a8063889a1cd438f806301d215c4001842d01860164207932324561304348807b06d215f42f3804b03ea046443a83f701f242a403e80ae854342d485f84db1d7d03a62b8822d00c61c7c23a844d0e6a000c216840f060e016434884c10bce48ac2f4933124220a3a031c71f08ea15c421681a7026e13143268063105a4a5472c803f0ace08b4216875b287601f49a483c101d214dc1ef832280c711d438f8571000649dc21684c5060204dc0b681a7045a04f41f384c7008a0b4c07f81cd03963cf489a911321d20a840319255212d0f9e38f83e7039a06dc80643e78e3e0b4a1e0c21f006a183c0a943bf845a071423c43ad853649ba136d259094627f425286b504da00321ccc5210966510a138c2711391056e0ad892a86f3046c525422781e612b4176844301a215f4a07803f073a1882068c0d1093e089a169c2d31f9507ce8748d7921b5034629082ed01a207cc24242278e3e148417680d106f2069407984ad01820eb41f08227088643a423f93d500da200c1f883a71e16473c60a909702da0e640718a6c875b0de407982ed0a42034425683e1074e473c8b2853b02d90e9e2028a7486f303041bc89fd088616e42a8852105da11fc02384a90da613cc8d093ff29061acc07980d10aae200c23083e122ca3cf482b916322ce1be43928221054e1e5c3cc852e873b14847ed85eb04ad0de64fe836b88860bb434542e98aa615ac2be85710a12190a148d09d1f0e0b7c8b9422788c2089c1f08445222509be24f80a283e719d4221857081e70bb41bc82910cbe0ba40cd80f30a4203440f9826f0712442a137c2ed06f20a44160852104de4e4ca0085f284df4e4c176852106f20a4423e844705820ba41b580c10be617d486a9045243a40dc0ed908b22060e3c139853083e70bb41bc82910cbe0ba40cd80f3058214841b580c101a2069404e8fe5070601140f9826f0be24e4c1c4905521ce424c1ce8fc684df09bc38f83a686f30ba41b580c105da01b49ba80710e3e05b4803913503fe0f9a148c2e906d6030429082ed01a20de40218291075a3ebc9c98fb4875b0eb486a939321b5) (q (ReplayFast.packedGroup 6 0x1cb438f85a903460d5c010923b0162336c04984a7059a003c000923b09660f342d88657018a167409e837681631224396800b096612846da9343079a07ec9b04021823a1c7c05a89cc80171c7c00180e70042002c23a811d00cd002e0109323095a039c244800b0946005c00180b1218e3c9c85a80d9054241d485f84fd0e1a04dc9f780f31ed2432431b835705be173466b40b1804212b407384890016128c00b8003023a019c4b8844d08da036428d86bf062e02c407983571cb2030c3ba81cd1f99030e0e68fce816305a43ba911f09b63bf2010c0e70912002c25180210326030c1ab819900cb127c06d81130261008607384890016128c001847500ce00841a6404b9df6447495b913c804304dc0a2847509c61144244800b0946039c00b8003020e08ac7308f45224a45147c682a509fa00ec0528065017a2104078865729d6497c025802101624c5c80e81ff13ca2fb403082cd0b360f5c7ea40f1802e11d47a28107026e3e3405280bd1082212c24480fb203a07fc078831517b5051623a8003219d039e24480030086039c86740fb83c6176c0ab40e7891210b406c84890016128c0498043002e041c8bd8f45069a451409b84cb1f1a029429d82dd00ca03d44268853108624c407387590e461daa073c0170912010c7a281371f1a029400584a3224a00ec08393b2812712249db81130125019e033917881ab1bac37385cf279a1d6a033d17b0eea433a005c6b70d6a0f3400580e701be205420980d5088e019a06ac017079a002c35a80e7102a104c001848901be1c7c20e93470eb6051407d80d5045e148c6c582ed06ae071406d9172828b1ad4244800307261314aac922a81f7066492c89fd0465039e244800308ea010c06c871f12e2030c03fc3df06ad002e005847509620512005c4890016006492f8db501f6051c00180df01ce01fc2288145823a05aa03fc0031b6a051c00580fb0912006492f80df01ce006c22d83cd0d72005c0a2816b028638ec2108417084a01fc2ec8588828b4c8c9e482fb084a4d62073c01b08b60f3435c8447236e18f416d8657082e15d42c48e3b264617644e6400b9b6a002c0a286b509621adc3828447236e044c24480fd2772051c001856701ce0bb417c93a9167a05cc0c184af0d35060e67a82af194905ce65191ef19e1039e1ab862f030a49e42f283fb0785002e9dc816b08ea051c38f834d0e3e36d49dc816b08ea083c073814705aa1ad435c8017000604dc0b981b505da07b40f481e30fa60e540c1800b0dd608ac86791251e8a3f5487a8f8d08be13f449e41838e3e1224001951103a243d411583030611002e0da8107071e0be43c68f8b001640620b9c1371b6a4ee40b58475041e039c2288017000600040a3845b079a1adc24483570c5e0c5c93c85d90cae396427384f101620bec87d93b104620d5c244854701b618fc1d2822b0cca111437384ff071e23a40d4895d2c660ea20b5c1471b6a1c7c4e681a706ae11dc1ef80db03261b9c8b381678c7e1e641184147879a005c2448003094a02fc008800f24be00049dc81670cae11440a341678912129400980bf0d7216240a385d901cd051e24489fd00061d3c92c8a1d054504f6194868c82574c8c14a411d802e0df206cc01706e5032600b8003099e146c05ac475069902ae2d887f88117148425992408097138c2288011001e13c4a814017802e138c0e1813d0a42012c383844d028d012e00b844d09c6012a00bc0170e3e1144236804b838604f4024cf0305ee45aa00bc48900920dd405586bf002e11d402584c313ee285c26085bb0036003c3188357027a060c32c404b8092005c23a813d0386022a00bc13d03861cdc1ba86bf0d6e1224a038003027a103c05581c3142e130403d82b1051e479c0b482a1016a012c11681a505fa005a025c13d009502d609e81c300060a840fa83570eea1f0a024c71f009211d406c8653016a16f406440db89120e9439d863e816b02d40248475019304f40e1834c816b012423a80c906ae0364329813d0986130491686c1003616242d08658809303241ab80b501b2070c09e800302d20a844e6804928664f24025c77508f101260e1813d139a1224319857d0bd24d3c1474017802e012c02440c9816a036406481c3027a2734244863301b615f42f4828f03ea005ca0940db838604f44e6848928660c3a064c1c3027a11d406486c10b760d32064c2ed099a11d40e1813d0b12006c916834c816b1224021842d0e3e02d410793490a4502d606d81130912010c39a80d90af202d42a380c9023a189c1ab821f0c7e0e943d187e70cca279c592411d891210b4260811328760b1416380430e6a15e42c48159097204f40e18113016a36f408e878d02cd047608984890a8e0d5c10f863f04620e9401a87a30fce198c08e89e7180d032606d80c90912010c23f80d90ca604f4176856b0bbe0d5cadd865881b704f424490a9008611fc06c865301b615ac31385a10b020d5c0d6865881b7036439a8489008611fc3ad842d215248ac09e81c30ca615e406d86750256157c001824509760fcc2488705246e1c9c2434133895e0c72095c1c30912000c85a81330256307c5cf4133873e0c946948d25095e43fa095c5ff016a151c281866111ce23f42cb879509220be45ce813d038604cc05a854709d238e410e90ff1c6a) (ReplayFast.packedGroup 6 0x1c7c0ce93bb0491012e00380030d660fbc0038023093e16dc359931b0006431c8ba8cf30ac2117c103805721d9008e02a80070006012c359931b004642f41f7849f0b6e33cc2b0845f040e439c02bc1ed06ad0156003800300961acc124931b0ef20fbc0628003219601541ab849f0355015686581ed2156200c3eb90cc8097001c001871f0492012c3bc90b5092a4eec85c404b800e000c025875d0e3e092403f802300aa07b40f1900b0ac214c40ff95630b523df202ac00706ae01540368187015d0156003809f0082015c29581d2809715dc02a82ed000e000c38f804a80ab044c2bb8007000618bc0f680950e3e414417c824927a201543bc805da16a125485c4055800e000c35d8b3c809710043dd90ab0ef2439a011c0070006432c3bc9158802f07247e340158062008c0178075002e49642219339009a37a400a805509010056025802f0046005489792d1229d0056025802309ba005202ac02f0062008c03a801724b2110c99c804d00a2012c62b805500ba286c79b811f085629d202ed12f1e763f240e4811b14ea292c25782ed0b89005e0258031004600bc03a8c570106286c968914f002e037428f805d11d5037601780230695005e04184b3002e00bc0258a1b25a2453c26785c5095e008c03a803127163f2426681c914b5020e00b804b0062008c0178075225e137400a938b099a3f0c09481c90ae5005e0188017004600bc03a8c5700aa05c2025c031004600bc03a8c571dc63bb42688015009601540b8831880bb013425e9339078e4d6a02ac51f0632071c14d859d26b612f2025c023005e01d40188ee31dda012c7d08f050a6629d2025c04b1e0e008c771802f1dda134400a803100ea315c28f88bf009a0e12025c02f07123bb2018c02f00463bec8aa8a1b227900be0118007005e1c7c1bb804b0ae200c422880070a3201541bc8f4080ab0bb42e2913d095e3d0408d8a74804b114427193fb00a216b4284915f0cae1ae4012815905da1622018c45109c6315c0da81c91f9a4fec2d68509004a195a017c02307aa11d4783402580a256ea011c01d091e1c7c0b4815f0e3e0e1c00ec02502324c8c02a80dd213a088c02e802304f2020c815827b218e4ffc00e88452be618047e68f41098250cc75793c928f61bd480a8f87052240f41d08151014a0982011d323213a315c08e80e7098627dc80a903d0742008c43d887f2472217c01885c30a42175c267959726b64ffc7e68f4120c24a8401786d30d6a08f49158359030d00c608e89f7207a4c8c84e84c3202a008c440883d18ae02c48aa80df1d5e16b47c38fcd022a00c208ed323213a110c62b801922c613748aa850901e240f408e94330b8a172c80a411d98ae170c29086570bd240541d0802310fe217cacb87d51f9a4fc48ba40dd80aa009462b8707246a003c99c83490a12154a02ac71f2239009608c8c57004a447438393e901ca443406e805481cb001c2b840259d56148401280e50022003c9158a170d6a128c2d8865481bb0bb406e822c82333b649a98efa81f717b4078871128f60094915800f01c903c6221850902750096012926081bf48b406f84c081cf0bb426685bb245a037e35a82e08163114427185090162195c2eb922d0982006ca1340dda00206fc76c40db800e0c9a06ccfc701ab3f0424a8fbe81931eec2aa40c38a3e05c2049c4dd1e01022e23984d91436441203fc007000642f200cc0190b92001c183826c80cf10048e283fe802f006400b85c91561019626e81bc807700ec0328ee909a23bc2032c4dd25a244ca01dd1531df2286c89d4017800e00640e38021002e0782010c4b30886503200cc71f0032001c01d854a8033001c8a680070a96008400c8f83025e12141dd80430665008638f800704e2000c01082630a42000c003871f04e21c340328669085a25c2010c0070e3e0084262827080430374010406581ba001c001814b0077069c03f4021800e0d3a00cc00700060a1a00bc007000611f42908262801706e485f40078016005c24480030042001c256939301b2146c9dd80f3085a133c03f8970800f008400584b30912000c01d8ab1008e001c0d184a700ca019c6da83cd01be203423f80190162109435e40198912011c253800b068a006404f406580160084244803b1562068c1ab8003000e11d403283df12e10196005803b0912008402384a71006188400386ed018a2ac40d1849f08ea0d5c06d80350232183c89b403b8042122401d84750086069c1ab871f00ca064a01dc71f0076451400581a306ae15ac29181188077000c01d8059001615ac0108017091208ac21680930e4e4d2435c86df0dd6035406f845b03461f4c1ab80c30eb6272c6d884010115030e00581a306ae15ac010813700061b3c93d8575076e022e3dd811921c100ee01081370e3e002c2c580170006041c7a290cf1f1a449405282a509fa00ec36a88cb0179008638f80170006050c045802101862732045c00b002e122400180d90a3613e435f8a290115030e01080c900150086010800301861ad437186e901b206ec23a80668187008400b80030286002c2448cdb094e0044009800f0002039c04580b11d561c7c06140e79452285c64f86bf01ce11d438f806681cf56fc8d181ba81871224147800b034606b2058c4b309c64aba010c0170006050c0058489023a)))) (q (q (ReplayFast.packedGroup 6 0x47c138410f821e0454737412387d60f6c55b411f895a03ca08ec70309ed031e27483a6807300e40db80c68233032c0db80d8822738f428e8ea11436134a073c3d32179031e0638e96804b20ec01240dd838202ea065d00b01963ffa063c0c7200d032e24a9006809f133c2a580cb03ce03342be84b30a42195c285850d05c6013a06dc33d061a0a82027c4cf03ce186c2a589cd000e48ac38890d30c6215dc3da804f0ad61fdc676834101ab086c15040cd8c361e9c2be84cf096605dc0be93330e1e148400394430e3e27340138657019735b472984db1c6d009e27584ed005612fc01340c98afa133c25985210609030e3028a7680f354541fe404d9d9e438450d90e680733a247e08a1b1f8d008600b862e80230d044fd8338801300241e684590022178c264823b102d004600480b500220bb4340815a8023002422c83cd016a00449d5801727fe18bc0f281df034216dc0108eb3115a1bb43ae87b106a6090c7ec84830f16106421e92b90756086c00a8617073e0a9c79340218b6e0f341c78285156a14c42e385bf2951002600893ab0042178c04b80210bb6178c1768521001202d400893ab002e4ffc03c84a52342095c0618355071e00e402691cd0b8d013605a80112756005c9ff8667009a0d541c740c388ce15b4711407980420bb4988404d8eba2ad414240398932032473681088043004400b8021002e18bc00480112756005c9ff81e503be0e3c6b384a5290612a41de86b500f216dc29882848043359c8d04009816a004400b8021009a5034759851109521ae495a80c3001200e203cc9a72951002600b84a927564ffc2118419001206bc46b89a900f20794a5485311cb9030e00b84a927fe0bb42ef8423083220ec00488d7072201e41fe8c1b091a397205ac0112756005c0e3805d809a12a435c92b5281a000c0a58073001200e61e6935a8023004401c4005800a40ca008c1e3098e0104008864d016a000c710805d0762493202ec1e30c9a388441684c7098602d402280d900ba000c42880c32066566c35d40c38186012c1da80048187117c0e58ad0816b498c01cc4c30efd00d601c8e96802f005c266803501421c7c05784cf0186127c12040af816a1dfa00bc0af08ea16b4266803501421c7c065822d07123bac38f801681970334057851f0b5a00d424e871f08ea133406d80cb258a035206dcdbf02b607242bd40d5819a02bc2d680350e3e11d426680db0856035206dc0171495035654c808914b50336057851f006a127438f8475099a02846b68eeb019610ac737812314e9032e2ce84b30cae27cc12d40c79436402a057c15d099a133c061857b0b5a00d405084e3015e145438f81fb1ab636b40d640c3899a00d40ad40af806a15c204bd15d228a286c781404b8096439a02cc3ff093201648734035899a133c04b8357015e001c01a81f9043d02be003849f02e10176001805d00fd025e0038003012b133c131406b800e000c0a5814900e22b9a031c40107c6012a02cc3ff0932012a02bc00700064a2202ac0070185012e86d849521c1010e38f8055099a012c0f4809700864ffc8d0948300c5010e176805700aa016402581e903c6010c003800304c6001c00190b50ef20672021c06b0086436c0c58c151eea07fc7ff40438006010a035c003025e01ac021c043014642d4057834280d7001c00180db0d0e42d486d80d50ca213b40578ae302c2507420a841b258e11c404a90488097001c176800300d61334003829b2906012a059c007053612a2057c45f21b5025613e835f18c1016638f805500b2022e001826e80b30154266800700b20a6ca41804b01071334003829b290646849ff81e900c70e3c011405980aa015c176800300b2078c19a90b521b643fc22f8ba1095e2e7202cc2ed000e000c0e3814b0efe483c03b828324261c441e489291212018c216868d002901562668003000e01540bf81ed05da016203ac4cd0006001c0bf814b0e3e1dfca10852280ab001c0f681c700060bb402a935d00b31c7c0354055800e07b40e380cb099a015499c804a80ab07b400a800700060bb4131805480af0bb402b80db092a123c00380030e3e06743bc90b880ab1de402a4057800e0bb40018263000e01640e3805709e6136424a848f036a01d405980831d0600f48128595119a216404581e51d2205440b7835906c6102474e408b9d06000c003814b038e13cc0da81ef1d9201cc2fd814f0e39020e0038059091e01d405984d9092a07ac764848f000e1dfc36f91e70fae022a03ac059091e001c02b81c7019a1334992813e80b3015c2798495091e133417681b5000e000c0f6809503d2078c06d871f01aa401c87081510bf6031c02c80a30b824c943ae80cd12ee0b3c11b4059892a1c7c00190b921c2117c803873500b2001c03a85b7049e4c943ae93f722860ae4a0882170736424413b8c6880af010c17680070006015c1318075892a451202bc0430dbe3c448f3848680ab015424a84d91d71015675b8a1b2161008e01180550e3e012e00a8779000e000c1248ebf09b2286c85a90b900964f2202ac023000e000c38f82490296508402a877e8097001c001804a80ab4ffc00380030e3e09240118055038e052c01085a90976149c2b68b3c80ab001c001871f0492008c317804b829605fca1082128047012c01180070006) (q (ReplayFast.packedGroup 6 0x5c3008eaf2866171435889710c1e07c447b401d804e24ec284809f091e0074991855b1c7a0b3467b82a5020e472c17f811d8a423aa438184a8820f38f42e99619153d009e991809f0d6a1bc41c9855b1c7a14d417f82490162091c74f80510321006e991809f00361bc43ec401ba772003c00d93c90a424c8c04f84a9004e1ab475440ef8dd2245a075c09f002e18bc9ff855b0bb9039e84982791dd5027e03880e6813b027c02f809c800307ec000871d0c91039e825804700be027a05bc0830a8e1c7c01980e7016e003c08a922d0601039e02380b780be030403a80331bb9020e38f805f0066014404182270b5637fa041c71f217a017c2b8407583b6012a02fc0330031010e2b380338e3e00cc00380b6806700cc021808280670bb40198327010500ce041912d099a06d40838003217a01d4775877f029a017c9ff935d20aa0054073803280eb078c03a408380a20bb46ff80eb27de020a05bc47500a20bb46ff83a7048204ca041c0511bfe0e9c38f808303f1023602883a7011a0bb42618475026637fa046c051011a05ac6ff408d816e014411381a5011a04dc091846121d207741fc8fcb01de273488991ff0b2a529c1bf916681df01449ff8a1d0aa2047c1b08340816f01442d783e11bfe02360ab817b0a4205da041c05127923abca3d83a7057e038421585c701de3df203fd4a70302172c78090a104ea419a025c04b095a03cc9f7404b80ea012c028807f0ae2089c6ff871f02d101fe03a804b041201446ff871f01d501d6025807500a20bb423a8126809701440d381ed0e3e020c1768043000e000c131807f0096032c22f8ba1000e010c176871f0006098c03f804b08be014405b8c2518e2065418a832107ca34346678ca3011a33c205bc00703f101d608e807527de02da095c44302dd049e6ff93ef0e3e0144075c0eb08560e9a08ec1a70086001c12c40b780a237fc09d831c80eb0bb40798675095a5112028c05100ea047424f8289014610e419d4051823a0fd4028867081171c7c492826904ce1ad4483800f0b9e12a40aa4075816e022c060818b00e9047607e80b7025611d426684532aa21d74a31811d024e13cc38f817503d23ac48e7816108ba06d47a18fd1127a3e2a0bac0b7099a11d4028824102e71d7422181630ca20b940aa8519143a00540b0906503623d0a0aac75d02c205520b1c4e30eba058422181550a12397432b4155a282448495b8efe82570474221856c824f062c08ec47708a602dc2668571023a10e4198925d05261e1409580c10f3904763ad80b70ae2114c2668051079a1c7c1b781d3006227f40ce40b7816e19aa08dc44308f9042e0b6810b0a9102de05b81a70235030e2d790c2816f014438f811d02aa058c1e686390b3e148c311868b0cd618249748d8b0966110c003892f01ae14942a0800f1e16030c0938e3d016d030e06b80c3023d058e1fa811d04dd055624f80510e3e273408e80a307ea11542ac8671082e141a08ec11d000611bc08d8484823b1c7c02881f52866000c006811b8ae203de221868a80a31c7c028867901ee03cc25682ed0a4212cc054857d15ee00fc0ed89ce81ef0344028c67905da01441fb83f501ee494408d811d000611bc33a856b0c8a1d7455a83831a0a299208ec11b0496001c02883f701ee49441fa867905da299408e857d07061f6208ec75d156a4194865827f1dfd046e33c805107ee03dc093811b023a432c75f875d0766434c088862107263da208ec79506d6046c092805107ea0fdc07b8679023a11ac232816105da148430081750b660774a3991ea823b15ac0b0411b80a20fdc33c846f0ad6058433c805107ee11bc2b5875d05da121408380f71dfe046c0888f4308223e2a07bc11d02e6055434780510cf20bb44e683f506d60fdc15494870a96001c98a83cf14e604f407b860902c650e47408a91153a543c54940f782e6055434780510cf20bb41fa836b07ee0aa4a43854b000e11bc23484630d0a0db45698427030e1d6c07b9184823b05cc0aa868f00a219e417689cd07ea0dac1fb82a9290e152c0039315023a11bc23484630d0a0db4569842702fa060c0c3c2b5056616d4379898a8307035ca1c8d05059105f6003937e823b0bb42a5800702aa01441fa81730d1e19e41fb82a9290e0474270417380a20fd41fb82a90cf20586175879b039d0556176815482af0bb429081e7093a05da028c2ed03ea01440aac9cd0be2188a028c2ed03ea07dc0aa805109661a2a028c051093e39ea054c157099a05f405480c1025102a60be84cd03ee0fdc0f880a90e3e05840ab849d09661574226817302ef0e742c6417380323e040b5d43302d102a638f84cd003205f4259867524f628ec0b583f7018202a40b4416f879a11fa0b5c15702fa133409441578e3e055a0b4c01902d5055e2cf817d099a079c0b493ef032e192c00c815702d70a341d34169899a05f40f382b703e1058626680190ae212cc266855c82bf1a0c317415d88861a0a0accb2d040a29da0abcdff0c7228ea0a7c5830afe18ba0a4c4cf0731051e221847e809f1c7c02741458c5e00620a1c00702e104fe003800307dd04f63328661158104ee25783a6823f0b3408f4137810e3bca098c4d31dc1024e26e80930b963a5a087c3c5021e1352094c01903ee011c6ee411f89ca0e7a08ac2ed0a96) (ReplayFast.packedGroup 6 0x134a4e8059014601e43f64059802e007428b8577293a117400980250a32008400293ff08ea138c284871f088613cc02c843700c20b441ae84230bbe19643668f451faa4f7c49e8f8c80c310942b7948480b3013400e85170aee004c00b93ff000e1c7c002801107fa306c0b983310115013600e85170aee004c0128021000a005c9ff8475000e1c7c008824302e6058c06785db0cb1007638f8017000a004c00893ff003a0164026849f02ba0082026c021009a381c2d4814b02b500760108521002e4ffc38f80050026004422180612952156c05c83ff003a1002030c0210a42110c030849f09010186010804d06720bd4703404d89320ffc02640598226149a02bc3cd2a51001600980050083008402b40058e3e016400280130082004400b864d1cb20284001800906ae046430192a31b6a092202cc5210026010408d405780320282002c013000a000c050400580b20184002804700261c7c04e805700c601bcb0186c880c7011c3268019013a08e49a18017265a15d472c93ff01d901860c5805980260282002c01100261c7c02080a10c9a006405a80210a42001487d806f0e3a4e3c29586870ca217f41dc93b113e2383c35d838f06ae0ec403140058026028400c80210a42004438f8041016a19342218005008a02741018059044a19442fe88030901016605084770aca0162020c007014100b600b80188057010404e4013802600ac92880a927fd00ae008801300be00cc38f89cd008a009e06080751bb9004e38f80330022004c013800d0a322732013c01300be00cc03a84f48027004401380750182089c019805109e6019c03f806f013a004c01680470a9203a413882d301fe1a542a3835f0442020c19c812d25720bcc14f8d6902da029405e88411092018443b823f0dba1b4c7ff802b04ca374a03fc011004e01d406080330252016e02d80e880cf004401380750182017c0198129239e042a02dc0ff04e6425c8488d792119009e0288033001a273428b805b025a017c676843d0832009c019800d00a20ce417882f5139a1424221822f089a205c90e81f12486161c55f405b8066273402f805100160b34029c3651541009e019800d139a145c02f8051294e04c49688ea10a3a002c0968ced087a1104013805f00a252a41568a3a804f017c028813a803b04b48dc833880230044221805b0d15004600e80530e3e004499180270006001c02f8019016a008429085d704ae38ac03e809307fd014e03880450139009e00e871f00224c8ca7f8053004e00cc4fb84c30792126405d84751471009e008871f003a014c03394ff004e01fc03d860d245501fe0fa815a80cf53fc0334053803a53fc38f801100a6019ea3d93c9004203840134053803a53fc38f801102b600cc0d2811507f20234a68401d8e3e4c8c256801d00a600cc4fb84c300fe027c0488c1b07fe019c08084d511ee0224750851d067238f204fc5d7098600cc290932300061b241ff840104ae024e0358077872601dc082407f80a6016e4fb862280a7004438f801d0a424c8c2568443003202442ad94a90a96529c03f805b0542014c229829501264d643114093a646142c00a850d19ee0a941cf405380a24c8c25680910202014a048c0f3014101fe00c80110e3e007429093230886156ca54854b294e009c048807f0bd2095c32b850d2902056a048c54b08861c449ac84eb0a1600ac37987cf00320fe41b8837b08b602440bc80d480ff0064290931f07c1019e0d2845700cd009e00c8339048e0a8200ed32327de51eca19801d0042006403f8dfe804300cc010401d80a20084028857b27de4c8c1ef94a68037028406480d080234d4c04f932308860044003805f003203ac28881c68023027c99184430036004438693c901de148400e80272952024c05880b988de1202058c4430a5a4c8ca54855b277201ec9e48493068e0d0417780330501024e04f93d32646156c9e485210886195c2ee82c0804f1bc49ff8d631b3100769dc800f2792148404f9323003a4ffc29484fb19222114300401d8a324ee403d93c90a42027c99184430ab652a405880f10126016c676843d19d20fe2008c01b013e4c8c221801d0a2e009c2ad80b1002251eca19807f0b890046991809f0ab602c4a5485190a2e14242218521012618ac02d801107261ad408e40938682016e237847e80a7064426a4027803a142400d93ff0de2014c12680171ad200ac38880270a420d249988164804f005c28b809f0886171401380510af602243078ef2804f038419c401d8036007401386f127fe358c00b8628804f4c8c04f801d2952009c237805b0066056a02dc09f26460f1422194a7020e110c290847c804f4c8c2218093004e50cc261805a812751ec4fb805b8a4211ea013c3c50886016ca5382bb004d016e019801702bd007699184430a1e007401980ea803b027c99180b9078a52a439a805b26ba529c032801d1d5e51ec087809314f1007604f806526ba143c2219359063e2c343a9801c80cb0844a19401d8856110c0498a3b0a42066c41c80650b4d006e04f932300361cd428b850f0dd2016c00e805324a209349ff8eb5235a005c1a4871105160aaca198a3b0126039a00ed323013e1f6200dc01b003a0922083d47b2866009e04985c4803b009c04f93231c56110c49d801d27fe014c6488845131a))) (q (ReplayFast.packedGroup 6 0xf3422184c900f64fa42f4922b277218347038817067a107c01582ab0cae14241504003879a00fc003845d004e004438f800f00121324a19807b0bd2205c02b925b0826107420f802b00064ffc0328ae480570004068905280130004030803f000e1a2422e871f004e056c1f0818900560024a43916680c3004438f947b00c1003e00083cd002200fc9e493b900f6001c344845d00c6200c158800f0e3e009c221815b07c20624015800922ce0e0455f40638016132403d93b9090d004638f83cd000e1a24013803f088600442478067003a0034284806280cf0004003845d02b6000401f800708ba089c02a40118002001c22e8027007e00444e680d102b5018e32b857900bb000422e846114fa0f8458040278e3e0004013800708ba00fc02e8a7902d201861e6800114f200fc757943306de11642d781f30f8a511c541405f8002056a02ec3cd000218842c6933102924ee40278817083e0ba2013c001000e11740138789000a02b2013c05d0e3e009a02ed47b0992186c005849b25c9009e000800708ba056c000803f0c82009c000803f000e11744e6801d05d201560b48a7880a70004925404b879a00fc08d40498002184c52e4041800229d201fc001006600e6003845d02b500861e6871f0b5e0dbc0a940078002001c0108a6e806316bc260815280431a0422180210d15001e01883cd093e110c003847e806b273400e93fc800f127c0038623093e1794005401787ba005a018c00114dd00be0a4804e805b0334011402b80961a3a012c0511735008e26781e68033133c01f40098066002200bc20108063752009cb9d11de23b4472893300322e745b380130ed2005c5d2401988b600641cf865b174a0b6459e40199ad60cdc5d2875f096208ba00bc44711da24cc2b18337073e110431a84b104aa4c14b154013973a29245b34009809607d2003c00100a206bc02c8a792c3e014a001c33905420e2c0008247021a0b5a000c71f0002001c001800902961dfca1085230025002600c805f001201ac03883cb2842027407089fe8013017c1ab8019000e002400080cb036e006402f864d000e005c0008e5901b1004e00380010032002401a805f06ae0374010877f000605340a580a700fa01dc1ff4001800200640038003002e05fa000c02f0032017c30e8001029e001418940018e3e00bc003800100324c6c0018cbd005a02cc0c5805f06ae1adc35a80230da2004c0b391588003017c1ab8003000e0534017802b0e3e0a6c00c805f000227cc9ad805d2b7600e2000c003000e052c02f883b004a0002017c01900be148402a8144805700640038003012a001c0018135016500960398d5a801700bc02f8007004a00ac33b801902e218bc097840d001608642ee84470e3e04fc7aa84c48057009400580710056001c11a400b80be002c29080070c4a006402f8031004a014c30e822d036e1c7c06c9211271d00c6012802f000e00c429086250c3a27f2018c05f001500be017812b0ad100be01280330141009601780330062018435a8041004a24ec32c871f0066001c0244041806200bc0198061000e1c7c1a6870d008245ea030c02f006200cc029871f00c20d341c980630cb2130491584cf2421018e7818f8d022207fc0a04061806200bc38f80070066009432c822d0a32012678183791e8900c6018803b8e3e3c0a018c2590e3e13640178033224a00c411693fb010100c626c9125012e00bc02982411cc2025c29086250bc2175c9ad93ff23020eac7a290692646018c018402f805e00ec129804900c2457426e8f0280c300ec129916b00931c1c290862508f6110c92c402f8e3e45ac38f802f00923c0c96891448093398407d8048805f018438f80490032014c8c085cb00b614842fc931f27fe28742a8802f26463c0c8348f4500c7428c36b82a704bd018638f83df22d5016e6ff805980a215ea029c71f2039013638f8010808b006406d40418ebe148c0ad403da4fa1bb432b85b1053900767298d6d25a2390a009c033011e0d5a008c021139a01040098011007a045c090801d02da029c2a4403d8026273406080e908be0044003805114dd00764e68007022e46440b640138022004c01089cd005203a400e8075008100a60608d86803b0044003801d1bfe008400983cf05a6013489a9113096e12d401e80ff005221c4425810300420044003801d1bfe44d425784b7139a004c19c82d5008a416c179854902da029408580f4808b44d402d8a23212d00f6889803d139a4f040229097067204b4a70809d04460b5415e816d00da1524052900d02a20e5c130404d80220074003831080530d7c36e829f025900760108013002227340288d86802700441808475219d004601082708017050c0a240058e3e014c04380110026001400e804d001a273428b8519001600a428480191ada3bcc1a4831080a700440098005003a013400689cd0a2e146400580290a1200640298a5b00b201841a492d31c85018600c828d1bfd01666b68ee106920c2a029c01d003201343a0400b939a00640968053001500a64e693ff003233b421e8441030a01640438e8900521ee477f40299de6273400693ff1d420d8c2c98b0500523c0a02cc185003204247448fcb25a23f02026c0f7003b0014008871f015e004c00e800702b6005c00e93ff08ea004c01285170aee) (q (ReplayFast.packedGroup 5 0xac01383af1e39000e00980028003000402d403f80020d6a01ec405000500e62458002806f02140014035879a0d9a017c00100d100b60928002805700045214029a5e2000a013c00101a5008e6b08002803b0f34935401b840a000a00bc0e30005005600080d68023082c001400f865a000a004c32f0005001e18d8003800229d40018007002200540008003000e03f40288a6d045a298c0c7800f00110056000800314e6001c07e8011027a13a4311849f00a208b43e7874314f219ec55a81090eba06146e38dc50c0e0562008c4b301ca15b2007c0010c461ef40018051045a29b400b8a76800f00040038a6e801b010c1164009800229f2003c0070002000c53980330ace29f4b198961118a298c224800914d600dc5324009800211745318449000629cc019856714fa06cc02980a908c200245368a4514f2031c22540098002000c539866507b227041958a64800f0004001845d0531000e000800708ba00fc00180090022012c006839f001e186c011802d004e01d4733801b0029003e00e800e804f00040174011879a110c008803f08f9004600080090a2e004401382e9000229e40038003073e0c9422e803f008200a422d880b067a030c3b48a688053000401f8041004229e2013c00100060e7c003845d007e00240068c5700371cf453e4011879a00fc0a3400d879a110c31e86190962003428b850901550036000800d003a19f40a4400d801a003e38f83cd139a011422d836e801b19f40274009807e159c001839f000e006c192803f0e3e1174004812d054100260008007000600441cf8027008210ac006801b064a00fc38f845d27fe00240cd82ab20aa005419e82a70c1a3ce4ae6922a8013000401f8011003600240cf800500060e7c28b8099002900361e68011000e006c01f80090e3e17d44e6800d0af2003a013c0010071006e000801b0023000401f8a790022010422d8020803f000405040118002001c22e803f0006004400e80470952180c3598a79061a0cf46da80b7009225c200ed3ef009900461e68003007e001c22e871f00220dbc22d80df008900461e68007007e1c7c221800d003a273428b8509091e195c01e8579018a0172004c71f0002001c22e803f001250cc02a400980020f34001803f000e11741cf832500120044068806d01363874023801f26de4e04343871f0002001c001839f064a00fc22e80f90602174401493250aad007e000800700060e7c192803f08ba1c7c3e782710602125c01480e880230f34003845d007e000c1cf83250012110c008871f0bd600d40064011800e00fc00f85790e3e00344e6800f891e02fc02e40098002) (ReplayFast.packedGroup 4 0x58001164a00040018b332632002401180011652000c599800d08b6001449a893f2326231441f8b2d000e00045958009158a00cc01080a9034a2c841e88b22800b001c000800d08b62cac2158009158a00cc01087810ebe038458d87c7000900360008b2b163e00bc2058007000210ac0018b33158a24cc49a88ed23260834463883f164202a45964003801a12c40038001158a000c594400d800e13cc006400b80b2001e003849f006e00ec0da801e800f06d402f4003806604aa000c011003a10ac00d8017000600542278769000e1e04499893510c2224447691931bc60b9c09c833f031a101c00084ad0016006424f84b1173e51ac5d240038022006c013800f045a00940098002801f004400d800f00b22b42007c02708b6004400e801b002e0144019812b096200a401080350b06003a010c021000100a6019871f01c23e248b28e630b5e075c1138000804f1c7c008801d00361d7c29180e1045e2b442588033004e003e59e8011001e001401240278d821f1c0188000801f01445d286650e760074215800f004652c4219803f01522de200acacb00a22d9a009c5230ebe03f424f801d002e004c1cf80150eb600a401c8bba8007007400b867f00063a1200ec01b15ae014401e4013852e0074311845508723ecc198861f005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40221 : (runProg 6 (evenMask 217) (s40221,get4 s40221 0) p40221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [12] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h52 h56 h60 h64 h78 h79 h80 h84 h100 h103 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s40221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3209 u125 125),Z7357,(R u1 Z3 1)⟩,⟨(R u16 Z731 16),Z4316,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5229 u79 79),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2243,Z6422,Z2243,Z2243⟩⟩,⟨⟨Z141,Z3505,(R Z7582 u52 52),Z141⟩,⟨Z1003,(R Z4770 u79 79),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5388 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),Z6753,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3716,Z7736,(R (R Z350 u79 79) u103 103)⟩,⟨Z1198,Z4980,Z1198,Z1198⟩,⟨Z1946,(R Z5627 u103 103),Z1946,Z1946⟩,⟨(R u49 Z2591 49),(R Z6872 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4115,(R (R Z7842 u52 52) u64 64),(R Z506 u78 78)⟩,⟨Z1349,(R (R Z5120 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u109 Z2116 109),Z6062,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z7151 u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3316 u120 120) u124 124),Z7490,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z5258 u79 79) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2262 60),Z6494,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3570,(R Z7621 u52 52),(R (R Z192 u84 84) u100 100)⟩,⟨Z1107,Z4802,Z1107,Z1107⟩,⟨Z1758,Z5455,Z1758,Z1758⟩,⟨(R Z2483 u80 80),(R Z6800 u52 52),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u16 Z367 16),Z3761,(R Z7756 u52 52),(R u16 Z367 16)⟩,⟨(R u56 Z1214 56),(R (R (R Z5060 u14 14) u78 78) u79 79),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1967,(R Z5712 u100 100),Z1967,Z1967⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z6971,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z546,(R (R Z4143 u14 14) u78 78),Z546,Z546⟩,⟨Z1380,(R (R Z5142 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2166,Z6138,Z2166,Z2166⟩,⟨Z2965,Z7205,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,Z7517,(R u65 Z62 65)⟩,⟨Z926,(R (R Z4559 u100 100) u103 103),Z926,Z926⟩,⟨(R u93 Z1535 93),(R Z5296 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2312 45),Z6570,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3617,Z7668,(R Z273 u14 14)⟩,⟨Z1136,Z4887,Z1136,Z1136⟩,⟨(R (R Z1812 u100 100) u103 103),Z5510,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2512 113),Z6824,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z398,Z3854,(R Z7784 u52 52),Z398⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z5079 u14 14) u78 78) u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2000,(R Z5769 u100 100),Z2000,Z2000⟩,⟨Z2752,(R Z7022 u52 52),Z2752,Z2752⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4164 u14 14) u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1406,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1406,Z1406⟩,⟨Z2188,Z6214,Z2188,Z2188⟩,⟨(R u60 Z3007 60),(R Z7259 u52 52),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,(R Z7552 u52 52),(R u1 Z99 1)⟩,⟨Z962,Z4749,Z962,Z962⟩,⟨(R Z1628 u64 64),(R Z5341 u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z6670 u52 52) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z308,Z3656,(R Z7699 u52 52),Z308⟩,⟨Z1169,(R (R Z4921 u79 79) u84 84),Z1169,Z1169⟩,⟨Z1840,(R Z5561 u103 103),Z1840,Z1840⟩,⟨(R u113 Z2550 113),(R Z6850 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z455,Z3879,(R Z7811 u64 64),Z455⟩,⟨Z1323,(R (R Z5100 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u56 Z2044 56),Z5978,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2790 56),Z7095,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z599,(R Z4202 u79 79),Z599,Z599⟩,⟨(R u60 Z1426 60),(R (R Z5202 u79 79) u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2223,Z6350,Z2223,Z2223⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7314 u52 52),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3245 127),Z7366,(R u1 Z9 1)⟩,⟨(R u16 Z784 16),Z4334,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1473 29),(R Z5238 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,Z6442,Z2247,Z2247⟩⟩,⟨⟨Z161,Z3512,(R Z7587 u64 64),Z161⟩,⟨(R Z1015 u52 52),(R Z4777 u79 79),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5403 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u16 Z2448 16),(R Z6758 u52 52),(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z354,Z3722,Z7741,Z354⟩,⟨Z1202,Z4997,Z1202,Z1202⟩,⟨Z1951,(R Z5653 u100 100),Z1951,Z1951⟩,⟨(R u113 Z2605 113),(R Z6882 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4124 u14 14) u78 78) u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1354,(R (R Z5127 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2133,(R Z6078 u52 52),Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R Z7159 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,Z7496,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4474 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R Z5263 u79 79),Z1500,Z1500⟩,⟨Z2281,Z6514,Z2281,Z2281⟩⟩,⟨⟨(R u65 Z226 65),Z3577,Z7633,(R u65 Z226 65)⟩,⟨Z1116,Z4815,Z1116,Z1116⟩,⟨(R Z1762 u100 100),(R Z5464 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2487 u80 80),Z6808,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u16 Z371 16),Z3769,(R Z7767 u64 64),(R u16 Z371 16)⟩,⟨Z1218,(R (R (R Z5064 u14 14) u78 78) u79 79),Z1218,Z1218⟩,⟨Z1972,Z5719,Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z6977,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z558,(R (R Z4148 u14 14) u78 78),Z558,Z558⟩,⟨Z1384,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z1384,Z1384⟩,⟨Z2175,Z6154,Z2175,Z2175⟩,⟨Z2989,(R Z7221 u52 52),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R Z7525 u52 52),(R u65 Z66 65)⟩,⟨(R Z930 u84 84),Z4616,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1556 29),(R Z5316 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2317 109),(R Z6599 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z285,Z3633,(R Z7674 u52 52),Z285⟩,⟨Z1142,(R (R Z4906 u14 14) u78 78),Z1142,Z1142⟩,⟨(R Z1817 u103 103),Z5527,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2516 113),Z6830,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3861,(R Z7795 u64 64),(R Z403 u80 80)⟩,⟨(R u29 Z1267 29),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2031,Z5797,Z2031,Z2031⟩,⟨Z2769,Z7039,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4169 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1410,(R (R Z5176 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2198,Z6238,Z2198,Z2198⟩,⟨(R u127 Z3038 127),Z7267,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R (R Z7556 u52 52) u64 64),(R u1 Z104 1)⟩,⟨(R Z984 u84 84),(R (R Z4754 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1643,(R Z5352 u84 84),Z1643,Z1643⟩,⟨(R u109 Z2357 109),Z6679,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z315,Z3675,(R Z7712 u52 52),Z315⟩,⟨Z1173,(R (R Z4929 u79 79) u103 103),Z1173,Z1173⟩,⟨(R u45 Z1873 45),(R Z5590 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2554 113),(R Z6855 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z469,(R (R Z3980 u14 14) u78 78),(R Z7821 u52 52),Z469⟩,⟨Z1330,(R (R (R Z5105 u14 14) u78 78) u100 100),Z1330,Z1330⟩,⟨(R u56 Z2050 56),Z5994,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2797 56),(R Z7112 u52 52),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z606,(R Z4234 u79 79),Z606,Z606⟩,⟨Z1430,(R Z5210 u79 79),Z1430,Z1430⟩,⟨Z2230,Z6362,Z2230,Z2230⟩,⟨Z3158,(R Z7326 u52 52),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R Z3259 u125 125) 127),Z7381,(R u65 Z20 65)⟩,⟨(R u16 Z794 16),Z4348,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1483 29),(R Z5242 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2251,Z6458,Z2251,Z2251⟩⟩,⟨⟨Z166,Z3536,(R Z7599 u52 52),Z166⟩,⟨(R u29 Z1057 29),(R Z4786 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1723,(R Z5423 u103 103),Z1723,Z1723⟩,⟨Z2466,Z6770,Z2466,Z2466⟩⟩,⟨⟨(R u16 Z358 16),Z3737,(R Z7747 u64 64),(R u16 Z358 16)⟩,⟨Z1206,Z5022,Z1206,Z1206⟩,⟨Z1957,Z5658,Z1957,Z1957⟩,⟨(R u113 Z2615 113),Z6918,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z519,(R (R Z4131 u14 14) u78 78),Z519,Z519⟩,⟨Z1358,(R (R Z5131 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2151,Z6094,Z2151,Z2151⟩,⟨(R u113 Z2939 113),(R Z7169 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,Z7503,(R u1 Z37 1)⟩,⟨Z883,(R Z4513 u100 100),Z883,Z883⟩,⟨(R u29 Z1505 29),(R Z5278 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6534,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3591,Z7643,(R u65 Z239 65)⟩,⟨Z1121,Z4831,Z1121,Z1121⟩,⟨Z1771,Z5475,Z1771,Z1771⟩,⟨(R u49 Z2498 49),Z6813,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z382,Z3824,Z7773,Z382⟩,⟨Z1229,(R (R (R Z5068 u14 14) u78 78) u79 79),Z1229,Z1229⟩,⟨Z1976,Z5732,Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R Z6995 u52 52),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4154 u14 14) u78 78),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1391,(R (R (R Z5155 u14 14) u78 78) u100 100),Z1391,Z1391⟩,⟨Z2179,Z6182,Z2179,Z2179⟩,⟨(R Z2993 u124 124),Z7240,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3386,Z7535,(R u65 Z70 65)⟩,⟨Z934,Z4736,Z934,Z934⟩,⟨(R u93 Z1580 93),(R Z5325 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),Z6618,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3641,(R Z7681 u64 64),(R Z294 u78 78)⟩,⟨Z1146,(R (R Z4910 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1823,Z5535,Z1823,Z1823⟩,⟨(R u113 Z2521 113),Z6834,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,Z7800,(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,(R Z5830 u103 103),Z2035,Z2035⟩,⟨Z2779,Z7083,Z2779,Z2779⟩⟩,⟨⟨Z580,(R (R Z4182 u14 14) u78 78),Z580,Z580⟩,⟨Z1414,(R (R Z5193 u79 79) u84 84),Z1414,Z1414⟩,⟨Z2211,Z6254,Z2211,Z2211⟩,⟨Z3045,(R Z7280 u52 52),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,Z7570,(R u65 Z118 65)⟩,⟨Z990,(R (R (R Z4758 u14 14) u78 78) u100 100),Z990,Z990⟩,⟨(R Z1653 u80 80),(R (R Z5365 u84 84) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2363 109),Z6726,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z321,Z3683,(R Z7720 u52 52),Z321⟩,⟨Z1179,(R Z4939 u84 84),Z1179,Z1179⟩,⟨(R Z1920 u103 103),(R Z5600 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6862 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4012 u100 100),(R Z7832 u64 64),(R Z485 u14 14)⟩,⟨Z1337,(R (R Z5109 u14 14) u78 78),Z1337,Z1337⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6014,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7124,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4258 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1440,(R Z5215 u79 79),Z1440,Z1440⟩,⟨Z2235,Z6386,Z2235,Z2235⟩,⟨(R Z3182 u64 64),Z7341,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3293 127),(R Z7385 u52 52),(R u65 Z24 65)⟩,⟨(R u16 (R Z798 u14 14) 16),Z4378,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u93 Z1487 93),(R (R Z5250 u79 79) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2257,Z6474,Z2257,Z2257⟩⟩,⟨⟨(R Z188 u84 84),Z3542,Z7615,(R Z188 u84 84)⟩,⟨(R u93 Z1082 93),(R (R Z4791 u84 84) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1737,Z5438,Z1737,Z1737⟩,⟨Z2473,Z6775,Z2473,Z2473⟩⟩,⟨⟨(R u16 Z362 16),Z3756,Z7752,(R u16 Z362 16)⟩,⟨(R u56 Z1210 56),Z5042,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1963,Z5693,Z1963,Z1963⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6950,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z534,(R (R Z4136 u14 14) u78 78),Z534,Z534⟩,⟨Z1369,(R (R (R Z5138 u14 14) u78 78) u100 100),Z1369,Z1369⟩,⟨Z2158,Z6122,Z2158,Z2158⟩,⟨(R u60 Z2958 60),Z7180,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R Z7511 u64 64),(R u1 Z41 1)⟩,⟨Z904,Z4546,Z904,Z904⟩,⟨(R u93 Z1528 93),(R (R Z5287 u79 79) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2299 45),(R Z6547 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3613,(R Z7654 u52 52),(R Z268 u14 14)⟩,⟨Z1128,(R Z4851 u103 103),Z1128,Z1128⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨(R u113 Z2508 113),Z6820,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z389,Z3829,Z7779,Z389⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z5075 u14 14) u78 78) u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1995,(R (R Z5753 u100 100) u103 103),Z1995,Z1995⟩,⟨(R u56 Z2747 56),(R Z7010 u52 52),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z567,(R (R (R Z4159 u14 14) u78 78) u103 103),Z567,Z567⟩,⟨Z1396,(R (R Z5160 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2184,Z6198,Z2184,Z2184⟩,⟨Z2997,Z7245,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,Z7547,(R u1 Z89 1)⟩,⟨Z943,Z4740,Z943,Z943⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5332 u84 84) u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2329,(R Z6654 u52 52),Z2329,Z2329⟩⟩,⟨⟨(R Z298 u78 78),Z3651,Z7690,(R Z298 u78 78)⟩,⟨Z1154,(R (R Z4914 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1831,Z5553,Z1831,Z1831⟩,⟨(R u49 Z2530 49),Z6843,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R Z7805 u52 52),(R u65 Z441 65)⟩,⟨Z1307,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1307,Z1307⟩,⟨(R u56 Z2040 56),Z5958,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z2783 u120 120),Z7088,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z585,(R Z4194 u79 79),Z585,Z585⟩,⟨(R u60 Z1420 60),(R (R (R Z5198 u79 79) u84 84) u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2218,(R Z6270 u52 52),Z2218,Z2218⟩,⟨(R u60 Z3062 60),Z7309,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,Z7574,(R u65 Z128 65)⟩,⟨Z995,(R (R Z4762 u14 14) u78 78),Z995,Z995⟩,⟨(R Z1657 u80 80),(R (R Z5373 u84 84) u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 Z2386 45),(R Z6742 u52 52),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z329,Z3689,(R Z7726 u64 64),Z329⟩,⟨Z1193,Z4957,Z1193,Z1193⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨(R u49 Z2587 49),(R Z6868 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z499,(R (R Z4050 u14 14) u78 78),(R (R Z7836 u52 52) u64 64),Z499⟩,⟨Z1345,(R (R Z5116 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,⟨(R u56 Z2856 56),Z7138,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4282 u84 84) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5224 u79 79),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2239,Z6406,Z2239,Z2239⟩,⟨(R Z3205 u125 125),(R Z7352 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3242 127),(R Z7361 u64 64),(R u1 Z4 1)⟩,⟨Z750,Z4318,Z750,Z750⟩,⟨(R u29 Z1468 29),(R Z5230 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2244,(R Z6426 u52 52),Z2244,Z2244⟩⟩,⟨⟨Z157,Z3506,Z7583,Z157⟩,⟨Z1006,(R Z4772 u79 79),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5392 u84 84) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6755,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3718,Z7738,(R (R Z351 u79 79) u103 103)⟩,⟨Z1199,(R Z4983 u103 103),Z1199,Z1199⟩,⟨Z1947,Z5633,Z1947,Z1947⟩,⟨(R u113 Z2602 113),(R (R Z6873 u52 52) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4121 u14 14) u78 78) u79 79),(R Z7845 u64 64),(R Z507 u78 78)⟩,⟨Z1350,(R (R Z5121 u14 14) u78 78),Z1350,Z1350⟩,⟨(R u109 Z2121 109),Z6066,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R Z7152 u52 52),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,Z7492,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4438 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5259 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2269,Z6498,Z2269,Z2269⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3572,(R (R Z7622 u52 52) u64 64),(R (R Z193 u84 84) u100 100)⟩,⟨Z1108,Z4804,Z1108,Z1108⟩,⟨(R Z1759 u100 100),(R Z5456 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2484 u80 80),Z6801,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u16 Z368 16),Z3762,(R Z7757 u52 52),(R u16 Z368 16)⟩,⟨Z1215,(R (R (R Z5061 u14 14) u78 78) u79 79),Z1215,Z1215⟩,⟨Z1968,(R Z5715 u100 100),Z1968,Z1968⟩,⟨Z2681,Z6973,Z2681,Z2681⟩⟩,⟨⟨Z547,(R (R Z4145 u14 14) u78 78),Z547,Z547⟩,⟨Z1381,(R (R Z5143 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2170,Z6142,Z2170,Z2170⟩,⟨Z2978,Z7206,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,Z7519,(R u65 Z63 65)⟩,⟨Z927,(R Z4591 u103 103),Z927,Z927⟩,⟨(R Z1552 u78 78),(R Z5298 u79 79),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2313 109),(R Z6578 u52 52),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z276,Z3618,Z7669,Z276⟩,⟨Z1137,Z4896,Z1137,Z1137⟩,⟨(R (R Z1813 u100 100) u103 103),Z5516,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2513 113),Z6826,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3858,(R Z7785 u52 52),(R Z400 u80 80)⟩,⟨Z1254,(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),Z1254,Z1254⟩,⟨Z2001,(R Z5774 u100 100),Z2001,Z2001⟩,⟨Z2754,(R Z7024 u52 52),Z2754,Z2754⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4166 u14 14) u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1407,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1407,Z1407⟩,⟨Z2189,Z6218,Z2189,Z2189⟩,⟨(R u60 Z3008 60),Z7260,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R Z7553 u52 52),(R u1 Z100 1)⟩,⟨Z979,(R (R (R Z4751 u14 14) u78 78) u79 79),Z979,Z979⟩,⟨Z1637,(R Z5345 u84 84),Z1637,Z1637⟩,⟨(R u45 Z2335 45),(R (R Z6671 u52 52) u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z309,Z3671,Z7702,Z309⟩,⟨Z1170,(R Z4922 u79 79),Z1170,Z1170⟩,⟨(R Z1841 u52 52),Z5572,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u113 Z2551 113),Z6851,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z459,Z3881,(R Z7818 u52 52),Z459⟩,⟨Z1327,(R (R Z5102 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u56 Z2046 56),Z5982,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2791 56),Z7096,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z600,(R Z4210 u79 79),Z600,Z600⟩,⟨Z1427,(R (R Z5203 u79 79) u84 84),Z1427,Z1427⟩,⟨Z2224,Z6351,Z2224,Z2224⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7317,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3246 127),(R Z7371 u52 52),(R u1 Z12 1)⟩,⟨(R u16 Z785 16),Z4336,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1474 29),(R (R Z5239 u79 79) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2248 60),(R Z6447 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z162,Z3527,Z7588,Z162⟩,⟨Z1042,(R Z4782 u79 79),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5410 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u16 Z2450 16),Z6759,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u16 Z355 16),Z3724,(R Z7742 u52 52),(R u16 Z355 16)⟩,⟨Z1203,(R Z5004 u103 103),Z1203,Z1203⟩,⟨Z1953,Z5654,Z1953,Z1953⟩,⟨(R u113 Z2612 113),Z6887,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4126 u14 14) u78 78) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1355,(R (R (R Z5128 u14 14) u78 78) u100 100),Z1355,Z1355⟩,⟨Z2136,Z6082,Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R Z7160 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,Z7498,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4486,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R (R (R Z5269 u79 79) u100 100) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6518,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3578,(R Z7637 u52 52),(R u65 Z227 65)⟩,⟨Z1117,(R Z4818 u103 103),Z1117,Z1117⟩,⟨Z1763,(R Z5471 u100 100),Z1763,Z1763⟩,⟨(R u49 Z2490 49),Z6810,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z372,Z3773,(R Z7768 u64 64),Z372⟩,⟨(R u56 Z1219 56),(R (R (R (R Z5065 u14 14) u78 78) u79 79) u103 103),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1973,(R Z5725 u103 103),Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6984,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z559 u79 79),(R (R (R Z4150 u14 14) u78 78) u100 100),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1385,(R (R (R Z5150 u14 14) u78 78) u100 100),Z1385,Z1385⟩,⟨Z2176,(R Z6166 u64 64),Z2176,Z2176⟩,⟨Z2990,(R Z7232 u52 52),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,Z7532,(R u65 Z67 65)⟩,⟨(R Z931 u84 84),(R (R Z4733 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z5317 u84 84) u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),(R Z6606 u52 52),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z286,Z3635,(R Z7675 u52 52),Z286⟩,⟨Z1143,(R (R Z4907 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1819,(R Z5532 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2517 113),Z6831,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3862,(R Z7796 u64 64),(R Z404 u80 80)⟩,⟨(R u93 Z1281 93),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z5802,Z2032,Z2032⟩,⟨Z2770,Z7054,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4170 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1411,(R (R Z5178 u14 14) u78 78),Z1411,Z1411⟩,⟨Z2199,Z6242,Z2199,Z2199⟩,⟨(R u127 Z3042 127),(R Z7272 u52 52),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3469,(R Z7560 u64 64),(R u65 Z115 65)⟩,⟨(R Z985 u84 84),(R (R Z4755 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1645,(R Z5358 u84 84),Z1645,Z1645⟩,⟨(R u109 Z2358 109),Z6690,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z317,Z3677,Z7713,Z317⟩,⟨Z1175,(R Z4931 u79 79),Z1175,Z1175⟩,⟨(R u109 Z1905 109),Z5593,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2555 113),(R Z6857 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z475,Z3992,(R (R Z7822 u52 52) u64 64),Z475⟩,⟨Z1333,(R (R Z5106 u14 14) u78 78),Z1333,Z1333⟩,⟨Z2052,Z5998,Z2052,Z2052⟩,⟨(R Z2813 u63 63),Z7115,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z607,(R Z4247 u79 79),Z607,Z607⟩,⟨(R u60 Z1431 60),(R Z5211 u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2231,Z6366,Z2231,Z2231⟩,⟨(R Z3179 u64 64),(R Z7331 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R Z3260 u125 125) 127),(R Z7382 u64 64),(R u65 Z21 65)⟩,⟨(R u16 Z795 16),Z4349,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1484 93),(R Z5245 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2252 60),Z6462,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z167,Z3538,(R Z7606 u52 52),Z167⟩,⟨(R u93 Z1070 93),(R Z4787 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1734,Z5426,Z1734,Z1734⟩,⟨Z2467,Z6771,Z2467,Z2467⟩⟩,⟨⟨Z359,Z3738,(R Z7748 u52 52),Z359⟩,⟨Z1207,Z5027,Z1207,Z1207⟩,⟨Z1960,(R Z5667 u100 100),Z1960,Z1960⟩,⟨(R u113 Z2616 113),(R Z6926 u52 52),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z522,(R (R Z4132 u14 14) u78 78),Z522,Z522⟩,⟨Z1359,(R (R Z5132 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2152,Z6106,Z2152,Z2152⟩,⟨(R Z2942 u125 125),(R Z7171 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,Z7505,(R u1 Z38 1)⟩,⟨Z894,Z4518,Z894,Z894⟩,⟨(R u29 Z1507 29),(R Z5280 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6538,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩⟩,⟨⟨Z244,Z3593,Z7645,Z244⟩,⟨Z1122,Z4833,Z1122,Z1122⟩,⟨Z1772,Z5476,Z1772,Z1772⟩,⟨(R u49 Z2505 49),Z6815,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z383,Z3826,(R Z7775 u64 64),Z383⟩,⟨Z1230,(R (R (R Z5071 u14 14) u78 78) u79 79),Z1230,Z1230⟩,⟨Z1983,Z5733,Z1983,Z1983⟩,⟨(R Z2731 u125 125),Z7002,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4155 u14 14) u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1393,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1393,Z1393⟩,⟨Z2180,Z6186,Z2180,Z2180⟩,⟨(R Z2994 u124 124),Z7241,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3388,Z7536,(R u65 Z71 65)⟩,⟨Z936,Z4737,Z936,Z936⟩,⟨(R u93 Z1581 93),(R Z5329 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),(R Z6630 u52 52),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3642,(R Z7684 u64 64),(R Z295 u78 78)⟩,⟨Z1147,(R (R (R Z4911 u14 14) u78 78) u100 100),Z1147,Z1147⟩,⟨Z1825,Z5537,Z1825,Z1825⟩,⟨Z2522,Z6835,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z421 1),Z3868,(R Z7802 u64 64),(R u1 Z421 1)⟩,⟨(R u93 Z1293 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2036 56),Z5838,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2780,Z7084,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4183 u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1415,(R (R Z5194 u79 79) u84 84),Z1415,Z1415⟩,⟨Z2212,Z6258,Z2212,Z2212⟩,⟨(R Z3049 u124 124),(R Z7281 u52 52),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,Z7571,(R u65 Z125 65)⟩,⟨Z991,(R (R Z4759 u14 14) u78 78),Z991,Z991⟩,⟨Z1654,(R Z5366 u84 84),Z1654,Z1654⟩,⟨(R Z2381 u78 78),Z6734,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z322,Z3684,(R Z7721 u52 52),Z322⟩,⟨Z1180,(R Z4940 u84 84),Z1180,Z1180⟩,⟨Z1924,Z5601,Z1924,Z1924⟩,⟨Z2574,(R Z6863 u52 52),Z2574,Z2574⟩⟩,⟨⟨Z488,(R Z4020 u103 103),(R Z7833 u52 52),Z488⟩,⟨Z1341,(R (R Z5110 u14 14) u78 78),Z1341,Z1341⟩,⟨(R (R Z2080 u103 103) u120 120),Z6030,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 Z2843 56),Z7130,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4262 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1442,(R Z5216 u79 79),Z1442,Z1442⟩,⟨Z2236,Z6394,Z2236,Z2236⟩,⟨Z3183,Z7345,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3294 127),(R Z7386 u52 52),(R u65 Z25 65)⟩,⟨(R u16 (R Z799 u14 14) 16),(R Z4382 u100 100),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u93 Z1489 93),(R Z5252 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2258 60),Z6478,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z189 u100 100),Z3543,(R Z7617 u64 64),(R Z189 u100 100)⟩,⟨(R u93 Z1083 93),(R Z4794 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,Z5441,Z1755,Z1755⟩,⟨Z2475,(R Z6778 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u16 Z364 16),Z3758,(R Z7753 u64 64),(R u16 Z364 16)⟩,⟨(R u56 Z1211 56),(R (R (R (R Z5057 u14 14) u78 78) u79 79) u84 84),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1964,Z5700,Z1964,Z1964⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z6952,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z536,(R (R Z4138 u14 14) u78 78),Z536,Z536⟩,⟨Z1370,(R (R Z5139 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2159,Z6126,Z2159,Z2159⟩,⟨(R u60 Z2959 60),Z7181,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,Z7512,(R u1 Z42 1)⟩,⟨Z906,(R Z4555 u100 100),Z906,Z906⟩,⟨(R u93 Z1530 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2303 45),Z6550,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3614,Z7655,(R Z269 u14 14)⟩,⟨Z1131,Z4854,Z1131,Z1131⟩,⟨Z1789,Z5494,Z1789,Z1789⟩,⟨(R u113 Z2509 113),Z6821,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z391,Z3830,(R Z7781 u64 64),Z391⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R (R Z5076 u14 14) u78 78) u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1996,(R Z5754 u100 100),Z1996,Z1996⟩,⟨(R u56 Z2748 56),Z7011,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z568,(R (R (R Z4160 u14 14) u78 78) u103 103),Z568,Z568⟩,⟨Z1400,(R (R Z5163 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2185,Z6202,Z2185,Z2185⟩,⟨(R Z2998 u124 124),(R Z7247 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3422,Z7548,(R u1 Z90 1)⟩,⟨Z957,(R Z4743 u103 103),Z957,Z957⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5335 u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2330 45),(R Z6658 u52 52),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3652,(R Z7691 u52 52),(R Z299 u78 78)⟩,⟨Z1155,(R (R Z4915 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1833,Z5554,Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z6845,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z7806 u52 52),(R u65 Z446 65)⟩,⟨Z1315,(R (R Z5095 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2041,Z5962,Z2041,Z2041⟩,⟨(R Z2784 u120 120),(R Z7089 u52 52),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z593,(R Z4195 u79 79),Z593,Z593⟩,⟨(R u60 Z1422 60),(R (R Z5199 u79 79) u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2219,Z6274,Z2219,Z2219⟩,⟨(R u60 Z3068 60),Z7310,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,Z7575,(R u65 Z129 65)⟩,⟨Z997,(R (R Z4763 u14 14) u78 78),Z997,Z997⟩,⟨(R Z1658 u80 80),(R (R (R Z5374 u84 84) u100 100) u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u45 Z2393 45),Z6743,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z332,Z3708,Z7730,Z332⟩,⟨Z1195,Z4964,Z1195,Z1195⟩,⟨Z1940,(R (R Z5609 u100 100) u103 103),Z1940,Z1940⟩,⟨(R u49 Z2588 49),(R Z6869 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z500,(R (R Z4051 u14 14) u78 78),(R (R Z7839 u52 52) u64 64),Z500⟩,⟨Z1346,(R (R (R Z5117 u14 14) u78 78) u100 100),Z1346,Z1346⟩,⟨(R u45 Z2084 45),Z6050,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R Z7139 u52 52),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4306 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1462 u124 124),(R Z5226 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2240,Z6410,Z2240,Z2240⟩,⟨(R Z3206 u125 125),Z7354,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3243 127),Z7363,(R u1 Z5 1)⟩,⟨(R u16 Z782 16),Z4326,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1469 29),(R Z5235 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2245 60),Z6430,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z159,Z3508,Z7585,Z159⟩,⟨(R Z1011 u52 52),(R Z4773 u79 79),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5395 u84 84) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6756,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3719,Z7739,(R (R Z352 u79 79) u103 103)⟩,⟨Z1200,Z4984,Z1200,Z1200⟩,⟨Z1948,Z5638,Z1948,Z1948⟩,⟨(R u113 Z2603 113),Z6874,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4122 u14 14) u78 78) u79 79),(R Z7847 u64 64),(R Z508 u78 78)⟩,⟨Z1352,(R (R Z5122 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u109 Z2122 109),Z6070,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z7157 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3319,Z7494,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4444,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),(R (R Z5260 u79 79) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2272,Z6502,Z2272,Z2272⟩⟩,⟨⟨(R u1 Z195 1),Z3574,(R Z7626 u64 64),(R u1 Z195 1)⟩,⟨Z1111,Z4808,Z1111,Z1111⟩,⟨(R Z1760 u100 100),Z5458,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2485 u80 80),Z6803,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z369,Z3763,(R (R Z7758 u52 52) u64 64),Z369⟩,⟨(R u56 Z1216 56),(R (R (R Z5062 u14 14) u78 78) u79 79),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1969,(R Z5717 u103 103),Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6975,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z548,(R (R Z4146 u14 14) u78 78),Z548,Z548⟩,⟨Z1382,(R (R Z5146 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2171,(R Z6146 u52 52),Z2171,Z2171⟩,⟨Z2979,Z7208,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,Z7522,(R u65 Z64 65)⟩,⟨Z928,(R Z4592 u103 103),Z928,Z928⟩,⟨(R u29 Z1554 29),(R Z5305 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z6582,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z277,Z3619,Z7670,Z277⟩,⟨Z1140,(R (R (R Z4904 u14 14) u78 78) u79 79),Z1140,Z1140⟩,⟨(R (R Z1814 u100 100) u103 103),Z5523,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2514 113),(R Z6828 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3859,(R (R Z7786 u52 52) u64 64),(R Z401 u80 80)⟩,⟨(R u29 Z1255 29),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2002,(R Z5781 u100 100),Z2002,Z2002⟩,⟨Z2759,(R (R Z7026 u52 52) u64 64),Z2759,Z2759⟩⟩,⟨⟨Z573,(R (R Z4167 u14 14) u78 78),Z573,Z573⟩,⟨Z1408,(R (R Z5172 u14 14) u78 78),Z1408,Z1408⟩,⟨Z2191,Z6221,Z2191,Z2191⟩,⟨(R u60 Z3009 60),Z7261,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,(R Z7554 u52 52),(R u1 Z101 1)⟩,⟨Z980,(R (R (R Z4752 u14 14) u78 78) u84 84),Z980,Z980⟩,⟨Z1639,(R Z5347 u84 84),Z1639,Z1639⟩,⟨(R u45 Z2337 45),Z6674,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z310,Z3672,Z7705,Z310⟩,⟨Z1171,(R Z4923 u79 79),Z1171,Z1171⟩,⟨(R Z1843 u52 52),Z5579,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2552 113),Z6853,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z462,(R (R Z3978 u14 14) u78 78),(R Z7819 u52 52),Z462⟩,⟨Z1328,(R (R Z5103 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u56 Z2047 56),Z5986,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2793 56),(R Z7101 u52 52),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z601,(R Z4217 u79 79),Z601,Z601⟩,⟨(R u60 Z1428 60),(R (R Z5206 u79 79) u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2225,Z6354,Z2225,Z2225⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7318,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3255 127),(R Z7377 u52 52),(R u1 Z18 1)⟩,⟨(R u16 Z786 16),(R Z4338 u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1477 29),(R Z5240 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2249,Z6450,Z2249,Z2249⟩⟩,⟨⟨Z163,Z3528,(R Z7591 u52 52),Z163⟩,⟨(R u29 Z1044 29),(R Z4784 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5420,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u16 Z2453 16),(R Z6763 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z356,Z3733,Z7743,Z356⟩,⟨Z1204,(R (R Z5013 u100 100) u103 103),Z1204,Z1204⟩,⟨Z1954,(R Z5655 u103 103),Z1954,Z1954⟩,⟨(R u113 Z2613 113),(R Z6895 u52 52),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z512,(R (R (R Z4128 u14 14) u78 78) u84 84),Z512,Z512⟩,⟨Z1356,(R (R Z5129 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2145,Z6086,Z2145,Z2145⟩,⟨(R u113 Z2928 113),(R (R Z7162 u52 52) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,Z3327,(R Z7500 u64 64),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4490,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z5270 u79 79) u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2291 u124 124),Z6522,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3579,Z7638,(R u65 Z232 65)⟩,⟨Z1118,Z4819,Z1118,Z1118⟩,⟨Z1765,(R Z5473 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2493 49),Z6811,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3813,(R Z7770 u52 52),(R u16 Z373 16)⟩,⟨(R u56 Z1220 56),(R (R (R Z5066 u14 14) u78 78) u79 79),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1974,(R Z5726 u103 103),Z1974,Z1974⟩,⟨(R u113 Z2719 113),Z6987,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z560 u79 79),(R (R (R Z4151 u14 14) u78 78) u100 100),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1388,(R (R (R Z5151 u14 14) u78 78) u100 100),Z1388,Z1388⟩,⟨Z2177,Z6170,Z2177,Z2177⟩,⟨Z2991,Z7233,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R Z7533 u52 52),(R u65 Z68 65)⟩,⟨(R Z932 u84 84),(R Z4734 u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1565 29),(R Z5318 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2319 109),Z6610,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z289,Z3637,(R Z7676 u52 52),Z289⟩,⟨Z1144,(R (R Z4908 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1820,Z5533,Z1820,Z1820⟩,⟨(R u113 Z2518 113),Z6832,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3863,(R Z7797 u52 52),(R Z405 u80 80)⟩,⟨(R u93 Z1286 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2033 56),Z5809,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2777,(R Z7062 u52 52),Z2777,Z2777⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4171 u14 14) u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1412,(R (R Z5181 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2209,Z6246,Z2209,Z2209⟩,⟨(R u127 Z3043 127),(R Z7278 u52 52),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3470,Z7567,(R u65 Z116 65)⟩,⟨(R Z986 u84 84),(R (R Z4756 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1647,(R (R Z5363 u84 84) u100 100),Z1647,Z1647⟩,⟨(R u109 Z2360 109),Z6720,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z318,Z3680,(R Z7718 u52 52),Z318⟩,⟨Z1177,(R Z4932 u79 79),Z1177,Z1177⟩,⟨(R u109 Z1906 109),(R Z5598 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2556 113),Z6858,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z482 u14 14),Z3994,Z7824,(R Z482 u14 14)⟩,⟨Z1335,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1335,Z1335⟩,⟨Z2071,(R Z6006 u52 52),Z2071,Z2071⟩,⟨(R u127 Z2828 127),(R Z7117 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z611,(R Z4254 u84 84),Z611,Z611⟩,⟨(R u60 Z1432 60),(R Z5213 u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2232,(R Z6378 u52 52),Z2232,Z2232⟩,⟨(R Z3180 u64 64),Z7333,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R Z3261 u125 125) 127),(R Z7383 u52 52),(R u65 Z22 65)⟩,⟨(R u16 Z796 16),Z4362,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1485 93),(R Z5247 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2254 60),Z6466,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z172,Z3539,(R Z7611 u64 64),Z172⟩,⟨(R u93 Z1076 93),(R Z4788 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,Z5434,Z1735,Z1735⟩,⟨Z2469,Z6772,Z2469,Z2469⟩⟩,⟨⟨Z360,Z3739,Z7749,Z360⟩,⟨(R u56 Z1208 56),(R Z5031 u103 103),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1961,Z5675,Z1961,Z1961⟩,⟨(R u113 Z2617 113),Z6948,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z531,(R (R Z4134 u14 14) u78 78),Z531,Z531⟩,⟨Z1360,(R (R Z5133 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2156,Z6114,Z2156,Z2156⟩,⟨Z2946,Z7174,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R Z7506 u52 52),(R u1 Z39 1)⟩,⟨Z896,Z4520,Z896,Z896⟩,⟨(R u29 Z1509 29),(R Z5283 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2297 45),(R Z6545 u52 52),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z247,Z3594,(R Z7646 u52 52),Z247⟩,⟨Z1125,Z4836,Z1125,Z1125⟩,⟨Z1773,(R Z5483 u103 103),Z1773,Z1773⟩,⟨(R u113 Z2506 113),(R Z6817 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z385,Z3827,(R Z7776 u52 52),Z385⟩,⟨Z1235,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1235,Z1235⟩,⟨Z1984,Z5736,Z1984,Z1984⟩,⟨Z2734,(R Z7003 u52 52),Z2734,Z2734⟩⟩,⟨⟨Z565,(R (R Z4156 u14 14) u78 78),Z565,Z565⟩,⟨Z1394,(R (R Z5158 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2182,Z6190,Z2182,Z2182⟩,⟨(R Z2995 u124 124),(R Z7242 u52 52),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3412,(R Z7540 u52 52),Z87⟩,⟨Z941,Z4738,Z941,Z941⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5330 u84 84) u100 100),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2326 109),Z6634,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z296,Z3644,Z7688,Z296⟩,⟨Z1148,(R (R Z4912 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1827,(R Z5546 u100 100),Z1827,Z1827⟩,⟨(R u49 Z2528 49),(R Z6838 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R Z7803 u52 52),(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z5092 u14 14) u78 78) u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2037,Z5845,Z2037,Z2037⟩,⟨(R Z2781 u120 120),Z7085,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4184 u14 14) u78 78),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u60 Z1417 60),(R (R Z5196 u79 79) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2214,Z6262,Z2214,Z2214⟩,⟨(R u60 Z3055 60),(R (R Z7282 u52 52) u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R Z7572 u52 52),(R u65 Z126 65)⟩,⟨Z992,(R (R (R Z4760 u14 14) u78 78) u103 103),Z992,Z992⟩,⟨(R Z1655 u80 80),(R Z5367 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2383 45),Z6735,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z323,Z3686,(R (R Z7722 u52 52) u64 64),Z323⟩,⟨Z1181,(R Z4941 u84 84),Z1181,Z1181⟩,⟨Z1925,Z5602,Z1925,Z1925⟩,⟨Z2575,Z6864,Z2575,Z2575⟩⟩,⟨⟨Z489,Z4030,(R Z7834 u52 52),Z489⟩,⟨Z1342,(R (R Z5113 u14 14) u78 78),Z1342,Z1342⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6034,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u56 Z2844 56),(R Z7131 u52 52),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4270 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,(R Z5217 u79 79),Z1445,Z1445⟩,⟨Z2237,(R Z6399 u64 64),Z2237,Z2237⟩,⟨Z3195,(R Z7347 u52 52),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3300 127),(R (R Z7387 u52 52) u64 64),(R u65 Z26 65)⟩,⟨(R u16 Z802 16),(R Z4390 u103 103),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u93 Z1490 93),(R Z5253 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2259 60),Z6482,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3564,(R Z7618 u52 52),(R (R Z190 u84 84) u100 100)⟩,⟨Z1091,(R Z4797 u84 84),Z1091,Z1091⟩,⟨Z1756,Z5449,Z1756,Z1756⟩,⟨Z2478,Z6797,Z2478,Z2478⟩⟩,⟨⟨Z365,Z3759,(R Z7754 u52 52),Z365⟩,⟨Z1212,(R (R (R Z5058 u14 14) u78 78) u79 79),Z1212,Z1212⟩,⟨Z1965,(R Z5708 u100 100),Z1965,Z1965⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z6953 u52 52),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z541,(R (R Z4139 u14 14) u78 78),Z541,Z541⟩,⟨Z1375,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1375,Z1375⟩,⟨Z2164,Z6130,Z2164,Z2164⟩,⟨(R u60 Z2962 60),(R Z7182 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,Z7513,(R u1 Z44 1)⟩,⟨Z907,(R Z4556 u100 100),Z907,Z907⟩,⟨(R u93 Z1531 93),(R Z5292 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2307 45),Z6554,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z270,Z3615,(R Z7661 u52 52),Z270⟩,⟨Z1133,Z4871,Z1133,Z1133⟩,⟨Z1791,Z5497,Z1791,Z1791⟩,⟨(R u113 Z2510 113),Z6822,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z392,Z3831,(R Z7782 u52 52),Z392⟩,⟨(R Z1251 u120 120),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1998,(R Z5755 u100 100),Z1998,Z1998⟩,⟨(R u56 Z2749 56),(R Z7016 u52 52),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z569,(R (R Z4162 u14 14) u78 78),Z569,Z569⟩,⟨Z1401,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1401,Z1401⟩,⟨Z2186,Z6206,Z2186,Z2186⟩,⟨Z2999,Z7249,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3424,Z7549,(R u1 Z91 1)⟩,⟨Z959,Z4744,Z959,Z959⟩,⟨Z1606,(R Z5338 u84 84),Z1606,Z1606⟩,⟨(R u45 Z2331 45),(R Z6662 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z300,Z3653,Z7697,Z300⟩,⟨Z1158,(R (R Z4916 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1836,Z5557,Z1836,Z1836⟩,⟨(R u49 Z2532 49),Z6846,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R (R Z7807 u52 52) u64 64),(R u65 Z447 65)⟩,⟨Z1316,(R (R Z5096 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u56 Z2042 56),Z5966,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2786 u120 120),Z7091,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z594,(R Z4196 u79 79),Z594,Z594⟩,⟨(R u60 Z1423 60),(R (R (R Z5200 u79 79) u84 84) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2220,Z6278,Z2220,Z2220⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z7311,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R Z7577 u64 64),(R u65 Z130 65)⟩,⟨Z1000,(R (R Z4766 u14 14) u78 78),Z1000,Z1000⟩,⟨Z1659,(R (R Z5377 u84 84) u100 100),Z1659,Z1659⟩,⟨(R u45 Z2395 45),Z6745,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z347 u79 79),Z3710,Z7734,(R Z347 u79 79)⟩,⟨Z1196,(R Z4971 u103 103),Z1196,Z1196⟩,⟨Z1943,Z5620,Z1943,Z1943⟩,⟨(R u49 Z2589 49),(R Z6870 u52 52),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z501,(R (R Z4052 u14 14) u78 78),(R Z7840 u52 52),Z501⟩,⟨Z1347,(R (R Z5118 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u109 Z2110 109),Z6054,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R Z7146 u52 52),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4308 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5227 u79 79) u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨(R Z3207 u125 125),Z7355,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3244 127),(R Z7364 u52 52),(R u1 Z8 1)⟩,⟨(R u16 Z783 16),(R Z4332 u100 100),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1470 29),(R Z5236 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2246,Z6434,Z2246,Z2246⟩⟩,⟨⟨Z160,Z3510,Z7586,Z160⟩,⟨(R Z1014 u52 52),(R (R Z4776 u79 79) u103 103),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5401 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,Z6757,Z2435,Z2435⟩⟩,⟨⟨Z353,Z3721,(R Z7740 u64 64),Z353⟩,⟨Z1201,Z4991,Z1201,Z1201⟩,⟨Z1950,Z5645,Z1950,Z1950⟩,⟨(R u113 Z2604 113),(R Z6877 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z509,(R (R (R Z4123 u14 14) u78 78) u79 79),Z509,Z509⟩,⟨Z1353,(R (R Z5125 u14 14) u78 78),Z1353,Z1353⟩,⟨(R u109 Z2128 109),Z6074,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2901 49),(R Z7158 u52 52),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,(R Z7495 u52 52),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4470,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5261 u79 79),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2275,(R Z6510 u52 52),Z2275,Z2275⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R Z7629 u64 64),(R u65 Z221 65)⟩,⟨Z1114,Z4811,Z1114,Z1114⟩,⟨(R Z1761 u100 100),Z5459,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2486 u80 80),(R Z6805 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u16 Z370 16),Z3764,(R Z7762 u64 64),(R u16 Z370 16)⟩,⟨(R u56 Z1217 56),(R (R (R (R Z5063 u14 14) u78 78) u79 79) u100 100),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1971,Z5718,Z1971,Z1971⟩,⟨(R u113 Z2708 113),(R Z6976 u52 52),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z554,(R (R Z4147 u14 14) u78 78),Z554,Z554⟩,⟨Z1383,(R (R (R Z5148 u14 14) u78 78) u100 100),Z1383,Z1383⟩,⟨Z2174,Z6150,Z2174,Z2174⟩,⟨Z2982,(R Z7209 u52 52),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3376,Z7524,(R u65 Z65 65)⟩,⟨Z929,Z4614,Z929,Z929⟩,⟨(R u29 Z1555 29),(R Z5313 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z6586,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z283,Z3620,(R Z7673 u52 52),Z283⟩,⟨Z1141,(R (R (R Z4905 u14 14) u78 78) u84 84),Z1141,Z1141⟩,⟨(R Z1815 u100 100),(R Z5524 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2515 113),Z6829,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z402,Z3860,(R Z7790 u64 64),Z402⟩,⟨(R u29 Z1266 29),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2030,(R Z5791 u103 103),Z2030,Z2030⟩,⟨Z2768,(R Z7030 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z574,(R (R Z4168 u14 14) u78 78),Z574,Z574⟩,⟨Z1409,(R (R Z5173 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2197,Z6223,Z2197,Z2197⟩,⟨(R u127 Z3037 127),(R Z7266 u52 52),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R Z7555 u52 52),(R u1 Z102 1)⟩,⟨(R Z983 u84 84),(R (R Z4753 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1641,(R Z5350 u84 84),Z1641,Z1641⟩,⟨(R u109 Z2356 109),Z6678,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z314,Z3674,(R Z7706 u52 52),Z314⟩,⟨Z1172,(R Z4928 u79 79),Z1172,Z1172⟩,⟨Z1871,Z5587,Z1871,Z1871⟩,⟨(R u113 Z2553 113),Z6854,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z463,(R (R Z3979 u14 14) u78 78),(R Z7820 u52 52),Z463⟩,⟨Z1329,(R (R Z5104 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u56 Z2049 56),Z5990,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u56 Z2794 56),(R Z7106 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z605,(R (R Z4222 u79 79) u103 103),Z605,Z605⟩,⟨(R u60 Z1429 60),(R Z5208 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2229,Z6358,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7321,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R Z3258 u125 125) 127),Z7379,(R u65 Z19 65)⟩,⟨(R u16 Z787 16),(R Z4340 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1481 29),(R Z5241 u79 79),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u60 Z2250 60),Z6454,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z164,Z3531,(R Z7596 u64 64),Z164⟩,⟨(R u29 Z1056 29),(R Z4785 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1712,Z5422,Z1712,Z1712⟩,⟨(R Z2456 u64 64),Z6768,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z357,Z3735,Z7745,Z357⟩,⟨(R u56 Z1205 56),(R Z5021 u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1956,Z5656,Z1956,Z1956⟩,⟨(R u113 Z2614 113),Z6896,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z518,(R (R Z4130 u14 14) u78 78),Z518,Z518⟩,⟨Z1357,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1357,Z1357⟩,⟨Z2150,Z6090,Z2150,Z2150⟩,⟨(R u113 Z2934 113),(R Z7166 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3331,Z7501,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4494,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),(R (R Z5272 u79 79) u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6531 u64 64),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,Z7640,(R u65 Z233 65)⟩,⟨Z1119,(R Z4830 u103 103),Z1119,Z1119⟩,⟨Z1770,Z5474,Z1770,Z1770⟩,⟨(R u49 Z2494 49),(R Z6812 u52 52),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z380,Z3823,Z7771,Z380⟩,⟨(R u56 Z1221 56),(R (R (R Z5067 u14 14) u78 78) u79 79),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1975,(R Z5727 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6994,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z561 u79 79),(R (R (R Z4152 u14 14) u78 78) u100 100),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1390,(R (R (R Z5152 u14 14) u78 78) u100 100),Z1390,Z1390⟩,⟨Z2178,Z6178,Z2178,Z2178⟩,⟨Z2992,Z7239,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,Z7534,(R u65 Z69 65)⟩,⟨(R Z933 u84 84),(R Z4735 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5322 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),Z6614,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z292,Z3639,(R (R Z7677 u52 52) u64 64),Z292⟩,⟨Z1145,(R (R Z4909 u14 14) u78 78),Z1145,Z1145⟩,⟨Z1822,(R Z5534 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2519 113),(R Z6833 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z406,Z3864,Z7798,Z406⟩,⟨(R u93 Z1287 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2034,(R Z5823 u103 103),Z2034,Z2034⟩,⟨Z2778,Z7082,Z2778,Z2778⟩⟩,⟨⟨Z579,(R (R Z4172 u14 14) u78 78),Z579,Z579⟩,⟨Z1413,(R (R Z5185 u14 14) u78 78),Z1413,Z1413⟩,⟨Z2210,Z6250,Z2210,Z2210⟩,⟨(R u127 Z3044 127),(R Z7279 u52 52),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3472,Z7568,(R u65 Z117 65)⟩,⟨Z988,(R (R Z4757 u14 14) u78 78),Z988,Z988⟩,⟨Z1650,(R Z5364 u84 84),Z1650,Z1650⟩,⟨(R u109 Z2361 109),(R Z6725 u52 52),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z320,Z3682,(R Z7719 u52 52),Z320⟩,⟨Z1178,(R Z4935 u79 79),Z1178,Z1178⟩,⟨(R u109 Z1917 109),Z5599,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2557 113),Z6860,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z483,Z4006,(R Z7826 u64 64),Z483⟩,⟨Z1336,(R (R Z5108 u14 14) u78 78),Z1336,Z1336⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6010,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u127 Z2831 127),(R Z7122 u52 52),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4256 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1433 60),(R (R Z5214 u79 79) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2233,Z6382,Z2233,Z2233⟩,⟨(R Z3181 u64 64),(R Z7337 u52 52),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3263 u125 125) 127),(R Z7384 u52 52),(R u65 Z23 65)⟩,⟨(R u16 Z797 16),Z4364,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1486 93),(R Z5249 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2256 60),(R Z6470 u52 52),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z178,Z3540,(R Z7612 u52 52),Z178⟩,⟨(R u93 Z1077 93),(R Z4790 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,Z5436,Z1736,Z1736⟩,⟨Z2472,(R Z6773 u52 52),Z2472,Z2472⟩⟩,⟨⟨(R u16 Z361 16),Z3741,Z7751,(R u16 Z361 16)⟩,⟨Z1209,Z5036,Z1209,Z1209⟩,⟨Z1962,(R Z5682 u103 103),Z1962,Z1962⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6949,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z533,(R (R Z4135 u14 14) u78 78),Z533,Z533⟩,⟨Z1368,(R (R Z5136 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2157,Z6118,Z2157,Z2157⟩,⟨(R u60 Z2949 60),Z7177,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3341,Z7509,(R u1 Z40 1)⟩,⟨Z900,(R Z4522 u103 103),Z900,Z900⟩,⟨(R u93 Z1527 93),(R (R Z5286 u79 79) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2298 45),(R Z6546 u52 52),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z263,Z3596,Z7653,Z263⟩,⟨Z1127,Z4838,Z1127,Z1127⟩,⟨Z1774,Z5489,Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6819,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z386,Z3828,Z7777,Z386⟩,⟨Z1241,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1241,Z1241⟩,⟨Z1987,Z5738,Z1987,Z1987⟩,⟨(R u56 Z2738 56),Z7004,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1395,(R (R Z5159 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2183,Z6194,Z2183,Z2183⟩,⟨(R Z2996 u124 124),Z7243,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3413,(R Z7546 u52 52),Z88⟩,⟨Z942,Z4739,Z942,Z942⟩,⟨(R u93 Z1590 93),(R Z5331 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6651 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z297 u78 78),Z3645,Z7689,(R Z297 u78 78)⟩,⟨Z1149,(R (R (R Z4913 u14 14) u78 78) u103 103),Z1149,Z1149⟩,⟨Z1829,Z5552,Z1829,Z1829⟩,⟨(R u49 Z2529 49),(R Z6842 u52 52),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R Z7804 u52 52),(R u65 Z440 65)⟩,⟨Z1304,(R (R Z5093 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u56 Z2038 56),Z5954,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z2782 u120 120),Z7086,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4190 u79 79) u84 84),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1418,(R (R Z5197 u79 79) u84 84),Z1418,Z1418⟩,⟨Z2217,Z6266,Z2217,Z2217⟩,⟨(R u60 Z3056 60),(R Z7286 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,Z7573,(R u65 Z127 65)⟩,⟨Z994,(R (R Z4761 u14 14) u78 78),Z994,Z994⟩,⟨(R Z1656 u80 80),(R Z5368 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2384 45),Z6736,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z325,Z3688,Z7724,Z325⟩,⟨Z1184,Z4955,Z1184,Z1184⟩,⟨Z1936,Z5603,Z1936,Z1936⟩,⟨(R u49 Z2586 49),Z6865,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z495,Z4044,(R Z7835 u52 52),Z495⟩,⟨Z1343,(R (R Z5115 u14 14) u78 78),Z1343,Z1343⟩,⟨(R (R Z2082 u100 100) u120 120),Z6038,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u56 Z2850 56),(R Z7136 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4280 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1451,(R Z5220 u79 79),Z1451,Z1451⟩,⟨Z2238,Z6402,Z2238,Z2238⟩,⟨Z3197,Z7349,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3306,(R Z7391 u64 64),(R u65 Z27 65)⟩,⟨(R u16 (R Z803 u14 14) 16),Z4396,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u93 Z1491 93),(R Z5256 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2261 60),Z6486,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3566,(R Z7620 u52 52),(R (R Z191 u84 84) u100 100)⟩,⟨Z1095,Z4799,Z1095,Z1095⟩,⟨Z1757,(R Z5454 u100 100),Z1757,Z1757⟩,⟨Z2482,Z6799,Z2482,Z2482⟩⟩,⟨⟨Z366,Z3760,(R Z7755 u52 52),Z366⟩,⟨Z1213,(R (R (R Z5059 u14 14) u78 78) u79 79),Z1213,Z1213⟩,⟨Z1966,(R (R Z5709 u100 100) u103 103),Z1966,Z1966⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R Z6965 u52 52),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z542,(R (R Z4142 u14 14) u78 78),Z542,Z542⟩,⟨Z1376,(R (R Z5141 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2165,Z6134,Z2165,Z2165⟩,⟨Z2963,(R Z7187 u64 64),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R Z7516 u52 52),(R u1 Z45 1)⟩,⟨Z908,(R (R Z4557 u100 100) u103 103),Z908,Z908⟩,⟨(R u93 Z1533 93),(R Z5293 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2309 45),(R Z6567 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z271 u14 14),Z3616,(R Z7667 u52 52),(R Z271 u14 14)⟩,⟨Z1134,Z4874,Z1134,Z1134⟩,⟨Z1811,Z5501,Z1811,Z1811⟩,⟨(R u113 Z2511 113),(R Z6823 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z395,Z3832,(R Z7783 u52 52),Z395⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R (R Z5078 u14 14) u78 78) u84 84) u100 100),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1999,(R (R Z5762 u100 100) u103 103),Z1999,Z1999⟩,⟨(R u56 Z2750 56),Z7017,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4163 u14 14) u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1403,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1403,Z1403⟩,⟨Z2187,(R Z6210 u52 52),Z2187,Z2187⟩,⟨(R u60 Z3002 60),(R Z7251 u52 52),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3427,(R Z7551 u64 64),(R u1 Z92 1)⟩,⟨Z960,Z4746,Z960,Z960⟩,⟨(R u16 Z1623 16),(R Z5340 u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2332 45),(R Z6666 u52 52),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z304,Z3654,Z7698,Z304⟩,⟨Z1167,(R (R Z4919 u14 14) u78 78),Z1167,Z1167⟩,⟨(R Z1839 u52 52),(R Z5560 u103 103),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2549 113),(R Z6847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3878,Z7809,(R u65 Z452 65)⟩,⟨Z1321,(R (R Z5097 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2043,Z5974,Z2043,Z2043⟩,⟨Z2787,Z7092,Z2787,Z2787⟩⟩,⟨⟨Z595,(R Z4198 u79 79),Z595,Z595⟩,⟨Z1424,(R (R Z5201 u79 79) u84 84),Z1424,Z1424⟩,⟨Z2222,(R Z6291 u64 64),Z2222,Z2222⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7313,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3503,Z7578,Z139⟩,⟨Z1001,(R Z4769 u79 79),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2397 45),Z6748,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3712,(R Z7735 u52 52),(R (R Z348 u79 79) u103 103)⟩,⟨Z1197,Z4979,Z1197,Z1197⟩,⟨Z1945,Z5623,Z1945,Z1945⟩,⟨(R u49 Z2590 49),(R Z6871 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z505,Z4063,(R (R Z7841 u52 52) u64 64),Z505⟩,⟨Z1348,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2115 109),Z6058,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7147,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4314,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5228 u79 79),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,⟨(R Z3208 u125 125),(R Z7356 u52 52),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40221 ok40221)
