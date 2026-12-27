import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s24353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783720904101576748) (lf 57349) (lf 57349)) (node (lf 103914386137229) (lf 963865983540953134) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047702584) (lf 108862657576996) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132506789388489)) (node (node (lf 13745036271621) (lf 6641602564839673528336) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 698139315498287116) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 7969876235535350530084) (lf 128106595131529) (lf 128106595131529)) (lf 134706416615604)) (node (node (lf 10671497359) (lf 711654508668895260) (lf 10671497359) (lf 10671497359)) (node (lf 16308936883) (lf 16509788278) (lf 16308936883) (lf 16308936883)) (lf 8191327264458147414166) (lf 3375389)) (node (node (lf 47832447000599) (lf 117658348077086) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 108860778528776) (lf 3825655833) (lf 3825655833)) (lf 843877) (lf 3359067))) (node (node (node (lf 1335435) (lf 13087719478) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 117659824472116) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 108863999754296) (lf 1613893) (lf 1613893)) (lf 1941739)) (node (node (lf 684626317392527492) (lf 105562780467216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304812884133) (lf 10403037198) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845455) (lf 8560118003799113007142) (lf 16040845455) (lf 16040845455)) (lf 7986683961)) (node (node (lf 5435957263) (lf 7379508363183486566428) (lf 5435957263) (lf 5435957263)) (node (lf 134702322573477) (lf 91269867634726) (lf 134702322573477) (lf 134702322573477)) (lf 5973385241) (lf 3162407)) (node (node (lf 118209782210711) (lf 1008905279020367912) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532881048) (lf 8560262102494514708488) (lf 105565532881048) (lf 105565532881048)) (lf 8929278100447367282850) (lf 3309933))) (node (node (node (lf 9463472261) (lf 15033172035) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 12885590080) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 135253218738246) (lf 14430036103) (lf 14430036103)) (lf 132507192058031)) (node (node (lf 80999653353768227677749252) (lf 711652309645639704) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458746023) (lf 882790749048438804) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 8560262136579375169606) (lf 16309182611) (lf 16309182611)) (lf 16376496316)) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1071964473856475204) (lf 31339772796967) (lf 31339772796967)) (lf 1007709) (lf 3506491)) (node (node (lf 48932092846089) (lf 14362001448) (lf 48932092846089) (lf 48932092846089)) (node (lf 855787295240175770) (lf 7305649321597894688782) (lf 855787295240175770) (lf 855787295240175770)) (lf 15906676901) (lf 107212047712272))) (node (node (node (lf 2617368583) (lf 711647908646338576) (lf 2617368583) (lf 2617368583)) (node (lf 3825541159) (lf 123159664394326) (lf 3825541159) (lf 3825541159)) (node (lf 57730333745221) (lf 17181769832) (lf 57730333745221) (lf 57730333745221)) (lf 141303419363561)) (node (node (lf 10537246853) (lf 98966247473176) (lf 10537246853) (lf 10537246853)) (node (lf 4362444841) (lf 11141341222) (lf 4362444841) (lf 4362444841)) (lf 65426780905495) (lf 3293449)) (node (node (lf 99516071190675) (lf 8264952079822667284510) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418967) (lf 1044953871208480856) (lf 135801968418967) (lf 135801968418967)) (lf 1843423) (lf 3260743)) (node (node (lf 7969822186296669536392) (lf 963864884029325356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548445) (lf 90170020102166) (lf 1548445) (lf 1548445)) (lf 15638257863) (lf 10469531676)))) (node (node (node (node (lf 548871) (lf 11543273516) (lf 548871) (lf 548871)) (node (lf 846763051944411276) (lf 8855446057362144362542) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151800) (lf 129753378816036) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 128108541542600)) (node (node (lf 79791760533807327459983364) (lf 94567664025616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 747682759690207244) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 1153029267752779812) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 135805995245751)) (node (node (lf 11745222795) (lf 1080949679992406044) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 828752501791981604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 9076798001593970114710) (lf 3522845)) (node (node (lf 87421443301523) (lf 810742494416699432) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639465) (lf 129751499767816) (lf 3825639465) (lf 3825639465)) (lf 1925349) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 12885450816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 105565330604086) (lf 1466531) (lf 1466531)) (node (lf 15369576645) (lf 134152767569976) (lf 15369576645) (lf 15369576645)) (lf 1974509)) (node (node (lf 900803498022609030) (lf 109960827043856) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062944631225090188) (lf 891797947900542990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15973728398) (lf 9076770953051996094502) (lf 15973728398) (lf 15973728398)) (lf 7047159865)) (node (node (lf 5435957257) (lf 100066027552796) (lf 5435957257) (lf 5435957257)) (node (lf 134702859493557) (lf 1098969578946330662) (lf 134702859493557) (lf 134702859493557)) (lf 5973286937) (lf 3326247)) (node (node (lf 7896026202252887867526) (lf 1008906378532012072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1007679) (lf 135249326424076) (lf 1007679) (lf 1007679)) (lf 7047258149) (lf 3309935))) (node (node (node (lf 10000375941) (lf 684626310882066448) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 131954281152576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 15972810832) (lf 48933166964805) (lf 48933166964805)) (lf 1080995317913796782)) (node (node (lf 95117487743115) (lf 900803493189976088) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 1071941933398343700) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 64327403610133) (lf 141303352131776)) (node (node (lf 7748434236364146507923) (lf 864777994169024542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 108862053679174) (lf 65424767508503) (lf 65424767508503)) (lf 104576584825608356753915930) (lf 3440961)) (node (node (lf 84122774184073) (lf 7084333445201925619756) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 82473304375316) (lf 4094074925) (lf 4094074925)) (lf 1892455) (lf 1080953530431176720))) (node (node (node (lf 4765048839) (lf 711647911599128592) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 698136016694919176) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852041) (lf 135256305746036) (lf 48933703852041) (lf 48933703852041)) (lf 140753663525096)) (node (node (lf 1171471) (lf 105563317338136) (lf 1171471) (lf 1171471)) (node (lf 7583834157) (lf 13154345028) (lf 7583834157) (lf 7583834157)) (lf 119311441748167) (lf 3162383)) (node (node (lf 99516071190661) (lf 7379517371482252951582) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 1108016360619688046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826975) (lf 3178833)) (node (node (lf 253979) (lf 117659287601196) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 118757322850326) (lf 4362592287) (lf 4362592287)) (lf 16040911015) (lf 900806791725080606)))) (node (node (node (node (lf 1138821) (lf 1080959579020197934) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 100067638165556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441906360) (lf 17181212708) (lf 140750441906360) (lf 140750441906360)) (lf 16040960235)) (node (node (lf 79791760605869320014209028) (lf 8855220860888101011472) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 85221547048972) (lf 1417261) (lf 1417261)) (node (lf 1933508) (lf 9002902910864219226148) (lf 1933508) (lf 1933508)) (lf 135805928128694)) (node (node (lf 11745353871) (lf 7084324429206577840156) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864357) (lf 972867687720615972) (lf 64325255864357) (lf 64325255864357)) (lf 48934106603545) (lf 3490079)) (node (node (lf 100615985504407) (lf 11543085096) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825541145) (lf 747672310303211528) (lf 3825541145) (lf 3825541145)) (lf 1990887) (lf 3514795))) (node (node (node (lf 2483101701) (lf 13423370312) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 117659958689846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504451858498) (lf 13153992772) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15906676909)) (node (node (lf 9597722763) (lf 117657408552976) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 1071941932995690510) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192721) (lf 1062950674377605176) (lf 62128917192721) (lf 62128917192721)) (lf 1693418338057388088)) (node (node (lf 79724123619464) (lf 105563585773596) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322458773) (lf 972878684984377400) (lf 134702322458773) (lf 134702322458773)) (lf 123709622395033) (lf 3424565)) (node (node (lf 31337759301653) (lf 12885426216) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 6051198666989325418510) (lf 1548459) (lf 1548459)) (lf 7852564517) (lf 3408249))) (node (node (node (lf 13221666949) (lf 5829873768000938803216) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 8265105225299742343240) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874311) (lf 127557845188696) (lf 57729796874311) (lf 57729796874311)) (lf 7584211049)) (node (node (lf 11610988683) (lf 7895981166252251250712) (lf 11610988683) (lf 11610988683)) (node (lf 4362461229) (lf 882790749182656534) (lf 4362461229) (lf 4362461229)) (lf 102762974726248130400632852) (lf 3227907)) (node (node (lf 29139004497941) (lf 10603528222) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 1098987171132375110) (lf 101717107957927) (lf 101717107957927)) (lf 14899888282) (lf 3178821)) (node (node (lf 119307280507017) (lf 810742496564248620) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559213) (lf 9932767252) (lf 12953559213) (lf 12953559213)) (lf 7047274535) (lf 900803493190197272))) (node (node (node (lf 13355786375) (lf 810727101253877776) (lf 13355786375) (lf 13355786375)) (node (lf 7046766629) (lf 882790748243132424) (lf 7046766629) (lf 7046766629)) (node (lf 119310502125765) (lf 7969741127546529169444) (lf 119310502125765) (lf 119310502125765)) (lf 16577880275)) (node (node (lf 9961448981879765196806) (lf 10201235480) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7583637521) (lf 14496784472) (lf 7583637521) (lf 7583637521)) (lf 135804250415303) (lf 3490067)) (node (node (lf 810731505810817156) (lf 8265006123018195828766) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 9076428662987640897544) (lf 1515577) (lf 1515577)) (lf 1585320401457348696) (lf 3391829)) (node (node (lf 1269907) (lf 98967723868206) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 6125057705276382412822) (lf 12953575607) (lf 12953575607)) (lf 9076870068535266164902) (lf 107213926793256)))) (node (node (node (node (lf 1204359) (lf 12080021539) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 900818887158333492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 127554489745446) (lf 680003) (lf 680003)) (lf 1639371844329750628)) (node (node (lf 84122371432581) (lf 8855247882485865283600) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315234829) (lf 1098963530625744908) (lf 7315234829) (lf 7315234829)) (node (lf 15839297676) (lf 8707836070477622345764) (lf 15839297676) (lf 15839297676)) (lf 7986913369)) (node (node (lf 1140973581) (lf 783712102706954268) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 1107975678689460260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 53332287332425) (lf 3227941)) (node (node (lf 100615985488019) (lf 1080959575597105192) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 7969885227341442498568) (lf 106115288703129) (lf 106115288703129)) (lf 1925315) (lf 3309929))) (node (node (node (lf 4630618117) (lf 688195) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631049378) (lf 7896107289032050409536) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430052551) (lf 135253084520516) (lf 14430052551) (lf 14430052551)) (lf 13503521126143666995246)) (node (node (lf 1155085) (lf 6420169582758764707864) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 10403086356) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 9003056050843736145988) (lf 1728595) (lf 1728595)) (lf 17181868268)) (node (node (lf 1204243) (lf 10469670940) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 891820488761327684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1008925627905540248) (lf 3522871)) (node (node (lf 48932092846103) (lf 13422362664) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564827) (lf 118756785979406) (lf 1564827) (lf 1564827)) (lf 15638241477) (lf 3187075))) (node (node (node (lf 1543577607) (lf 6715317483540607893520) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1080981565829988436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 135254426697816) (lf 57729259986953) (lf 57729259986953)) (lf 7584194641)) (node (node (lf 95118293082253) (lf 7895990173451506008088) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154452497) (lf 1071941933532561430) (lf 3154452497) (lf 3154452497)) (lf 48934106587207) (lf 3547567)) (node (node (lf 46731190509573) (lf 7084333437505344225310) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802102669479) (lf 127553751547984) (lf 135802102669479) (lf 135802102669479)) (lf 1826911) (lf 3342661)) (node (node (lf 119309428007061) (lf 8265006130714777223212) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058205) (lf 135249863294996) (lf 12685058205) (lf 12685058205)) (lf 7986798631) (lf 13087473688))) (node (node (node (lf 11208417415) (lf 963849490866176016) (lf 11208417415) (lf 11208417415)) (node (lf 3825541129) (lf 1071941932593037320) (lf 3825541129) (lf 3825541129)) (node (lf 119310502125705) (lf 8560118002699601379364) (lf 119310502125705) (lf 119310502125705)) (lf 2007157)) (node (node (lf 87420906365063) (lf 711654505716105244) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 15838961772) (lf 1466419) (lf 1466419)) (lf 118211661586583) (lf 3277079)) (node (node (lf 17044108140563) (lf 109961766567966) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825655861) (lf 90169080578056) (lf 3825655861) (lf 3825655861)) (lf 141302345490649) (lf 3359063)) (node (node (lf 10478164980977407000588) (lf 8265006131814288850990) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292319) (lf 8560027923010472411158) (lf 12819292319) (lf 12819292319)) (lf 7584161833) (lf 10939433000))))) (node (node (node (node (node (lf 90117) (lf 1080958479508570156) (lf 90117) (lf 90117)) (node (lf 86321998758028) (lf 11677630510) (lf 86321998758028) (lf 86321998758028)) (node (lf 141300197744825) (lf 11006509092) (lf 141300197744825) (lf 141300197744825)) (lf 1080992019110461640)) (node (node (lf 22541666230281) (lf 6715389541134645952528) (lf 22541666230281) (lf 22541666230281)) (node (lf 3154485291) (lf 698140415009931276) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 8560172045895129923620) (lf 128107668906121) (lf 128107668906121)) (lf 2023543)) (node (node (lf 11745239183) (lf 86871887822876) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 2097307) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061571222) (lf 3391773)) (node (node (lf 30238650327047) (lf 123155906297886) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953542169) (lf 9127460872) (lf 35737953542169) (lf 35737953542169)) (lf 843843) (lf 3391835))) (node (node (node (lf 1597579) (lf 963875879145439267) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 123157382692916) (lf 1351843) (lf 1351843)) (node (lf 11953868501719538221060) (lf 12348686392) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15906726061)) (node (node (lf 7379382255801213173892) (lf 900799095949033488) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 738675560569667598) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973728454) (lf 9076626837863919976486) (lf 15973728454) (lf 15973728454)) (lf 7852597337)) (node (node (lf 1140957193) (lf 8855247889082935050268) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573461) (lf 972868789379727398) (lf 134702322573461) (lf 134702322573461)) (lf 6510288969) (lf 3211559)) (node (node (lf 6715326495144419672198) (lf 12080021544) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499739) (lf 78074720927756) (lf 499739) (lf 499739)) (lf 7315726437) (lf 3162479))) (node (node (node (lf 10000343173) (lf 15033983072) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 8855401031261475225664) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 17181491270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194287)) (node (node (lf 9887580933094851559428) (lf 86871619387416) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 891797948303196180) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771729391762) (lf 1044953867785797712) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17248952545)) (node (node (lf 14161191059) (lf 774706000279437342) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 1098986071620747332) (lf 34638441930791) (lf 34638441930791)) (lf 778323) (lf 3350935)) (node (node (lf 10330573028832560988180) (lf 1080987063388209192) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575925) (lf 7969732108252646506510) (lf 4362575925) (lf 4362575925)) (lf 16443547845) (lf 774698305241579536))) (node (node (node (lf 4764852231) (lf 6346391609265000529936) (lf 4764852231) (lf 4764852231)) (node (lf 2751782921) (lf 131955757547606) (lf 2751782921) (lf 2751782921)) (node (lf 48933166948361) (lf 135255768875116) (lf 48933166948361) (lf 48933166948361)) (lf 141303419347177)) (node (node (lf 11610988677) (lf 7084369463003828371480) (lf 11610988677) (lf 11610988677)) (node (lf 3020234769) (lf 11141079078) (lf 3020234769) (lf 3020234769)) (lf 103367511432038939215151174) (lf 3326217)) (node (node (lf 99516339626131) (lf 8855247890182446678046) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 1071975468972752984) (lf 135801968320663) (lf 135801968320663)) (lf 15101321375) (lf 3293511)) (node (node (lf 972878684850667656) (lf 1080958476085788716) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 101165136543766) (lf 1564735) (lf 1564735)) (lf 15638257831) (lf 13087506460)))) (node (node (node (node (lf 548883) (lf 13087637548) (lf 548883) (lf 548883)) (node (lf 1302559) (lf 123156980039726) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 130852890460196) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 131957033582792)) (node (node (lf 79791760605864921497911300) (lf 7084333429808762830864) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452171) (lf 828747552983023628) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258696) (lf 7969885242734605287460) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 135805189939383)) (node (node (lf 96217938911367) (lf 10469310492) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 882795697320525860) (lf 1482805) (lf 1482805)) (lf 1777753) (lf 3359007)) (node (node (lf 100615582834835) (lf 864785690750451752) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639449) (lf 135249057988616) (lf 3825639449) (lf 3825639449)) (lf 1990885) (lf 3408225))) (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 7896107283534492270646) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 135252279214136) (lf 13490495621) (lf 13490495621)) (lf 16175177901)) (node (node (lf 900803498022609028) (lf 963849490866536464) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1062952877763674252) (lf 85221681266702) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783495310) (lf 8560172056890246201400) (lf 130856783495310) (lf 130856783495310)) (lf 1693418338862825560)) (node (node (lf 79724190736521) (lf 864776895999770652) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 1107976778201088038) (lf 101716973625493) (lf 101716973625493)) (lf 123709622509769) (lf 3211569)) (node (node (lf 7896026205551489900678) (lf 12214255656) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94905178124558540946620442) (lf 738667310071709708) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7315693637) (lf 3482023))) (node (node (node (lf 11074117765) (lf 6420151563962208682000) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 963880277192114248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 16375513168) (lf 57729259987013) (lf 57729259987013)) (lf 1974385)) (node (node (lf 9731940491) (lf 963853888912687128) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664260750) (lf 10403102742) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 64327135043605) (lf 3162371)) (node (node (lf 1220629) (lf 900806791724859422) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 972886381565771846) (lf 65424633159703) (lf 65424633159703)) (lf 1827027) (lf 3506497)) (node (node (lf 101715094462613) (lf 8264925065921484406828) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074909) (lf 90169885884436) (lf 4094074909) (lf 4094074909)) (lf 7449944167) (lf 1080971122617221136))) (node (node (node (lf 9597689991) (lf 86871082516496) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 10402988040) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 17181884534) (lf 57729796874249) (lf 57729796874249)) (lf 16577896691)) (node (node (lf 25840603766799) (lf 7896107267041817853976) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583670289) (lf 13288824902) (lf 7583670289) (lf 7583670289)) (lf 119311441748119) (lf 3211535)) (node (node (lf 99516339626117) (lf 8264961087021922041886) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 140753461534830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843297) (lf 3211601)) (node (node (lf 221203) (lf 8855446056262632734764) (lf 221203) (lf 221203)) (node (lf 4228309039) (lf 129752439291926) (lf 4228309039) (lf 4228309039)) (lf 16577781959) (lf 10603749406)))) (node (node (node (node (lf 1204357) (lf 11678277678) (lf 1204357) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 8265006135112823734324) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 101166210285606) (lf 565315) (lf 565315)) (lf 16040943787)) (node (node (lf 84122371432583) (lf 95667175669776) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020251149) (lf 972862741059141644) (lf 3020251149) (lf 3020251149)) (node (lf 1605772) (lf 9076689887159191650340) (lf 1605772) (lf 1605772)) (lf 1112522164304265398)) (node (node (lf 6420178585566483398790) (lf 774704903452196892) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864341) (lf 1044925283906158628) (lf 64325255864341) (lf 64325255864341)) (lf 6510288983) (lf 3522847)) (node (node (lf 118208171548823) (lf 864786790262095912) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 7969741112153366380552) (lf 106115288719541) (lf 106115288719541)) (lf 1892547) (lf 3539297))) (node (node (node (lf 4630585349) (lf 117658683621460) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 123157516910646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027664485213765386246) (lf 118760409858116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1941677)) (node (node (lf 11476770955) (lf 123154966773776) (lf 11476770955) (lf 11476770955)) (node (lf 7449468967) (lf 1098963530759962638) (lf 7449468967) (lf 7449468967)) (node (lf 1513262256791027728) (lf 8707908139066776682552) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1693417238545760312)) (node (node (lf 9731948684) (lf 109961632350236) (lf 9731948684) (lf 9731948684)) (node (lf 6936804533563976614036) (lf 1044936279022436408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123159866687688) (lf 3522869)) (node (node (lf 48929945346069) (lf 109956800512040) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548443) (lf 6051207674188580175886) (lf 1548443) (lf 1548443)) (lf 6778560549) (lf 3424633))) (node (node (node (lf 13221798021) (lf 702640709391581200) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652258) (lf 8855401035659521736776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 129756868477016) (lf 44535120453641) (lf 44535120453641)) (lf 7584211025)) (node (node (lf 86321394720901) (lf 94568200896536) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154485265) (lf 891797948437413910) (lf 3154485265) (lf 3154485265)) (lf 102762974708232082422267924) (lf 3260675)) (node (node (lf 46731190542357) (lf 6420241643651337650206) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091751) (lf 1107994370387132486) (lf 105015777091751) (lf 105015777091751)) (lf 6510321749) (lf 3195205)) (node (node (lf 119309428007063) (lf 98967589650476) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559197) (lf 118757188632596) (lf 12953559197) (lf 12953559197)) (lf 7449927751) (lf 83568521404440))) (node (node (node (lf 10134610055) (lf 864770297587630096) (lf 10134610055) (lf 10134610055)) (node (lf 31338833158153) (lf 891797947497889800) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 8560036937906308562980) (lf 128106595147973) (lf 128106595147973)) (lf 16577880243)) (node (node (lf 87420906365067) (lf 117657945423896) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583834129) (lf 14496522328) (lf 7583834129) (lf 7583834129)) (lf 119311441649815) (lf 3277077)) (node (node (lf 810733704834072708) (lf 8855301933377975222302) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 78074452492296) (lf 35737953558581) (lf 35737953558581)) (lf 1585320401457348688) (lf 3424597)) (node (node (lf 1269899) (lf 7379517380278345973806) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 6789140491931134230550) (lf 12953575599) (lf 12953575599)) (lf 1908841) (lf 95668450738216)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (node (lf 999903581552459918) (lf 8855337974269622157364) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 135251071254566) (lf 1614019) (lf 1614019)) (lf 13429734148749317144620)) (node (node (lf 110510650499205) (lf 98965710602256) (lf 110510650499205) (lf 110510650499205)) (node (lf 95119232770189) (lf 1107970729880502284) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845511) (lf 8781623046772594769956) (lf 16040845511) (lf 16040845511)) (lf 7986913337)) (node (node (lf 44531361898509) (lf 8264925057125391384604) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 140748495478820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510288981) (lf 3260709)) (node (node (lf 118208171532435) (lf 11677319208) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 8560181037701221892104) (lf 864792845495992472) (lf 864792845495992472)) (lf 1925283) (lf 3342697))) (node (node (node (lf 2483200005) (lf 1597524) (lf 2483200005) (lf 2483200005)) (node (lf 1026915284114751620) (lf 109964048269376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 13288210502) (lf 15503794375) (lf 15503794375)) (lf 16175194347)) (node (node (lf 24740957888523) (lf 7895909108658213191704) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384971431) (lf 738675560972320788) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 9076843027138708570180) (lf 5839167571) (lf 5839167571)) (lf 140753864851644)) (node (node (lf 1543675923) (lf 8855401011470265925660) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 107762542051396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123159866572952) (lf 3359035)) (node (node (lf 31337759285257) (lf 131948912214056) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 135249460641806) (lf 1466539) (lf 1466539)) (lf 15638241445) (lf 3219847))) (node (node (node (lf 2617319431) (lf 702640712344371216) (lf 2617319431) (lf 2617319431)) (node (lf 2751782949) (lf 14362001492) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852101) (lf 17181638744) (lf 48933703852101) (lf 48933703852101)) (lf 7584161873)) (node (node (lf 10537279629) (lf 95667712540696) (lf 10537279629) (lf 10537279629)) (node (lf 4362461201) (lf 1098963531296833558) (lf 4362461201) (lf 4362461201)) (lf 65426915254343) (lf 3178761)) (node (node (lf 46732801187861) (lf 783713202218582046) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 130852286480464) (lf 135802102669463) (lf 135802102669463)) (lf 6510338135) (lf 3162439)) (node (node (lf 119309428007049) (lf 8855301941074556616748) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548469) (lf 6789140490831622602772) (lf 1548469) (lf 1548469)) (lf 6912794663) (lf 89620666974236))) (node (node (node (lf 13355901063) (lf 1080943082922639376) (lf 13355901063) (lf 13355901063)) (node (lf 7046897705) (lf 1098963530357309448) (lf 7046897705) (lf 7046897705)) (node (lf 128106595147913) (lf 8707691955289546227748) (lf 128106595147913) (lf 128106595147913)) (lf 7852433461)) (node (node (lf 96216999387271) (lf 6420178592157042720796) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 15973179502) (lf 3691421747) (lf 3691421747)) (lf 135804653068487) (lf 3293463)) (node (node (lf 47830433718291) (lf 963857187447930910) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737953558553) (lf 91268592222216) (lf 35737953558553) (lf 35737953558553)) (lf 15101313240) (lf 3408215)) (node (node (lf 10478164998020038606868) (lf 8855301942174068244526) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 91270471270436) (lf 12819226783) (lf 12819226783)) (lf 7047028777) (lf 123156241842216))))) (node (node (node (node (node (lf 90119) (lf 11543085091) (lf 90119) (lf 90119)) (node (lf 103364630364308) (lf 8855401021365870575662) (lf 103364630364308) (lf 103364630364308)) (node (lf 141300197728441) (lf 118758262374436) (lf 141300197728441) (lf 141300197728441)) (lf 131957033582820)) (node (node (lf 40133852274697) (lf 7084324422609508073488) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745468587) (lf 10403020812) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258756) (lf 8707745998485074772004) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7986667575)) (node (node (lf 96217938911371) (lf 85767544438812) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 2097275) (lf 16308953267) (lf 16308953267)) (lf 9076770979996205891734) (lf 3440925)) (node (node (lf 47832447049751) (lf 131951999451166) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 118756383326216) (lf 4362543157) (lf 4362543157)) (lf 942147) (lf 3490139))) (node (node (node (lf 1335443) (lf 12885426211) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 131953475846196) (lf 1368227) (lf 1368227)) (node (lf 11953940559313576148996) (lf 118759604551736) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175177957)) (node (node (lf 900799099506311300) (lf 7896107262643771342864) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 747682759824424974) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14899789966) (lf 1044926379995037734) (lf 14899789966) (lf 14899789966)) (lf 7852597305)) (node (node (lf 44531361882121) (lf 98966515908636) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447589) (lf 1044926383417786406) (lf 103916265447589) (lf 103916265447589)) (lf 53332287234073) (lf 3227943)) (node (node (lf 7895918115861830975622) (lf 900819985864507432) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1007677) (lf 90169349013516) (lf 1007677) (lf 1007677)) (lf 7852597349) (lf 3244399))) (node (node (node (lf 11074084997) (lf 16107044931) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 117660629778496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 14496235600) (lf 1646665) (lf 1646665)) (lf 16040943791)) (node (node (lf 9887652990688889487364) (lf 810731499300388888) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 85222083919892) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 1099005860212703312) (lf 64327403610181) (lf 64327403610181)) (lf 17248952513)) (node (node (lf 12013723795) (lf 783713199668396062) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1107993270875504708) (lf 31339772698647) (lf 31339772698647)) (lf 1007711) (lf 3375425)) (node (node (lf 84628054252196339615170568) (lf 15033172008) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575917) (lf 8560027918612425900046) (lf 4362575917) (lf 4362575917)) (lf 16443547813) (lf 783715955024183312))) (node (node (node (lf 2617434119) (lf 6420178585559972954128) (lf 2617434119) (lf 2617434119)) (node (lf 7046766631) (lf 131956428636256) (lf 7046766631) (lf 7046766631)) (node (lf 57729259970569) (lf 135255903092846) (lf 57729259970569) (lf 57729259970569)) (lf 132507124990184)) (node (node (lf 11611119757) (lf 100065759117336) (lf 11611119757) (lf 11611119757)) (node (lf 7583670313) (lf 12349300792) (lf 7583670313) (lf 7583670313)) (lf 103366625961301253300994070) (lf 3195149)) (node (node (lf 86321931657349) (lf 98966650126366) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 1071984265065775208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827031) (lf 3342663)) (node (node (lf 972878684850651272) (lf 11543412780) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 108861718052886) (lf 4362592311) (lf 4362592311)) (lf 16577847527) (lf 89620801191966)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900815593925050414) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 131953073193006) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922748) (lf 134151425392676) (lf 140750441922748) (lf 140750441922748)) (lf 131957033566408)) (node (node (lf 79791760605869319544422404) (lf 783705505637187600) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772016811) (lf 882790748511567884) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296242312) (lf 8560181053094384680996) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 135805928259798)) (node (node (lf 10671480967) (lf 6420241642551826022428) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 891802896575283236) (lf 31339638579221) (lf 31339638579221)) (lf 53332287348821) (lf 3408159)) (node (node (lf 118207768879251) (lf 963864884028997672) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543145) (lf 17180983304) (lf 4362543145) (lf 4362543145)) (lf 1876163) (lf 3440993))) (node (node (node (lf 872488965) (lf 963880277192015939) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 109963377180726) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 17181376568) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175177901)) (node (node (lf 1138699) (lf 1080943082922999824) (lf 1138699) (lf 1138699)) (node (lf 1062952877763625100) (lf 972862741193359374) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192777) (lf 8707746009480191049784) (lf 62128917192777) (lf 62128917192777)) (lf 1693418338862825528)) (node (node (lf 79724123619464) (lf 8265006121918684200988) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 140748629696550) (lf 134702591025317) (lf 134702591025317)) (lf 123709622509721) (lf 3244337)) (node (node (lf 1253401) (lf 963875879145439272) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 7969732107153134878732) (lf 1564861) (lf 1564861)) (lf 7315693605) (lf 3252619))) (node (node (node (lf 13221601413) (lf 684626313834856464) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 1080973869248577608) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 16509747280) (lf 40136939708425) (lf 40136939708425)) (lf 7584211053)) (node (node (lf 95118293049483) (lf 1080947480969150488) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 738675561106538518) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 102762974726248130400632900) (lf 3195139)) (node (node (lf 29139004465171) (lf 86867056066590) (lf 29139004465171) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 1044943975603830854) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1826971) (lf 3522881)) (node (node (lf 119307280507029) (lf 8855220876281263800364) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094009373) (lf 101165002326036) (lf 4094009373) (lf 4094009373)) (lf 7986815079) (lf 9664225296))) (node (node (node (lf 10134560903) (lf 774698303698042896) (lf 10134560903) (lf 10134560903)) (node (lf 3825541157) (lf 738675560167014408) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745161) (lf 6789149506826970382372) (lf 57730333745161) (lf 57730333745161)) (lf 16443662547)) (node (node (lf 9961376916589078724614) (lf 109961363914776) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362412049) (lf 13288562758) (lf 4362412049) (lf 4362412049)) (lf 122610110881991) (lf 3244303)) (node (node (lf 702645114753925252) (lf 100066161770526) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 140753998405750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332555800657) (lf 3244369)) (node (node (lf 1286299) (lf 123156845821996) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 135249997512726) (lf 4228309023) (lf 4228309023)) (lf 16577781927) (lf 13087522846)))) (node (node (node (node (lf 1335429) (lf 11677491246) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 8855301945472603127860) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 11140726822) (lf 581699) (lf 581699)) (lf 130857723322538)) (node (node (lf 110510650499207) (lf 7084360451406527102992) (lf 110510650499207) (lf 110510650499207)) (node (lf 3020201997) (lf 1044920335097200652) (lf 3020201997) (lf 3020201997)) (node (lf 15839297676) (lf 1153030367264423972) (lf 15839297676) (lf 15839297676)) (lf 135805122822326)) (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 1071946881670430756) (lf 64324987297813) (lf 64324987297813)) (lf 53332287348761) (lf 3178789)) (node (node (lf 100615582834823) (lf 900815587817930792) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 882780299124572168) (lf 101717107974297) (lf 101717107974297)) (lf 1892515) (lf 3178857))) (node (node (node (lf 1409392645) (lf 117653516222531) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 131953610063926) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 127556503011396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1648379043718709350)) (node (node (lf 11476787339) (lf 131951059927056) (lf 11476787339) (lf 11476787339)) (node (lf 7449468943) (lf 1107970730014720014) (lf 7449468943) (lf 7449468943)) (node (lf 1513271052884049936) (lf 1153056756886061112) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 17248985325)) (node (node (lf 9731948680) (lf 963856087936303132) (lf 9731948680) (lf 9731948680)) (node (lf 9002857885867424759972) (lf 1071957876786708536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123159866687640) (lf 3359031)) (node (node (lf 31337759301641) (lf 963880277192015912) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 90169483231246) (lf 1564851) (lf 1564851)) (lf 15906709733) (lf 3449251))) (node (node (node (lf 1105927) (lf 6420169578360718196752) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 123158724870216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 130856380121176) (lf 57730333745223) (lf 57730333745223)) (lf 62129722695761)) (node (node (lf 95117487743109) (lf 7084333434206809341976) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583686701) (lf 85222218137622) (lf 7583686701) (lf 7583686701)) (lf 102762974726248130400518164) (lf 3350935)) (node (node (lf 46732801155093) (lf 8264916051025648255006) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 140750777180230) (lf 105015777091735) (lf 105015777091735)) (lf 6510321693) (lf 3227973)) (node (node (lf 101715094446217) (lf 100067101294636) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581245) (lf 129752305074196) (lf 1581245) (lf 1581245)) (lf 7449927719) (lf 10200834072))) (node (node (node (lf 11208351879) (lf 900799095143464976) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 85221278613512) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 7305739405685070168100) (lf 110514274869385) (lf 110514274869385)) (lf 16309182643)) (node (node (lf 96216999387275) (lf 123155503644696) (lf 96216999387275) (lf 96216999387275)) (node (lf 11216124825265393434640) (lf 15570526312) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 135804250415255) (lf 3162391)) (node (node (lf 810733705035423876) (lf 105563719991326) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339772813353) (lf 81372987424776) (lf 31339772813353) (lf 31339772813353)) (lf 1585320401457315920) (lf 3473749)) (node (node (lf 1286173) (lf 100067235512366) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 7305649325995941199894) (lf 12953575583) (lf 12953575583)) (lf 7584161895) (lf 105564055535656)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 109963242962996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 17181229094) (lf 1630403) (lf 1630403)) (lf 16175177963)) (node (node (lf 110511187370117) (lf 100065222246416) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 140747891376140) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966907023) (lf 9002983975657512042532) (lf 14966907023) (lf 14966907023)) (lf 7986815065)) (node (node (lf 1140973577) (lf 8855220867485170778140) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593222676) (lf 882796796832153638) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 53332287332377) (lf 3309861)) (node (node (lf 100615985488007) (lf 864790088797028392) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717040857240) (lf 972852292208951304) (lf 101717040857240) (lf 101717040857240)) (lf 1990851) (lf 3195245))) (node (node (node (lf 4630683653) (lf 14362001475) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682161262724) (lf 1008911876090396736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512007) (lf 118760544075846) (lf 13490512007) (lf 13490512007)) (lf 132507192090799)) (node (node (lf 24740957921293) (lf 85772107743256) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971407) (lf 747682760227078164) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 972886377069412422) (lf 16309215443) (lf 16309215443)) (lf 17181868220)) (node (node (lf 82814444134824463330082835) (lf 117658213859356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424645268) (lf 972885282054144068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 778333) (lf 3391803)) (node (node (lf 48929945329673) (lf 688168) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466523) (lf 6125057700878335901710) (lf 1466523) (lf 1466523)) (lf 16443613413) (lf 3416479))) (node (node (node (lf 4764803079) (lf 7895909104260166680592) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 15033172052) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 134155988795496) (lf 57729796874309) (lf 57729796874309)) (lf 132507192107241)) (node (node (lf 11611021453) (lf 6715425574329711493144) (lf 11611021453) (lf 11611021453)) (node (lf 7583834159) (lf 140747891458070) (lf 7583834159) (lf 7583834159)) (lf 48934106488855) (lf 3211529)) (node (node (lf 83418980840614172431630340) (lf 95668115193886) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 134150821412944) (lf 100617327796375) (lf 100617327796375)) (lf 6510338079) (lf 3211591)) (node (node (lf 828746454143238280) (lf 105564659515436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12684992669) (lf 7969732111551181389844) (lf 12684992669) (lf 12684992669)) (lf 16040927463) (lf 783715955829489692))) (node (node (node (lf 13356032135) (lf 9664004112) (lf 13356032135) (lf 13356032135)) (node (lf 7046766601) (lf 140747891343368) (lf 7046766601) (lf 7046766601)) (node (lf 128107668906181) (lf 9002839860469435924516) (lf 128107668906181) (lf 128107668906181)) (lf 16443662517)) (node (node (lf 9731956871) (lf 6641539521041959993372) (lf 9731956871) (lf 9731956871)) (node (lf 12282405043) (lf 16509747227) (lf 12282405043) (lf 12282405043)) (lf 135804116066455) (lf 3408153)) (node (node (lf 30238650343447) (lf 10603888670) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543159) (lf 101164197019656) (lf 4362543159) (lf 4362543159)) (lf 17181712606) (lf 3424599)) (node (node (lf 10478164998020038606860) (lf 105564793733166) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864796144030826654) (lf 101166076067876) (lf 864796144030826654) (lf 864796144030826654)) (lf 108807456308923179341512744) (lf 131952334995496))))) (node (node (node (node (node (lf 155655) (lf 11544059948) (lf 155655) (lf 155655)) (node (lf 103364630364300) (lf 117659421818926) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115624304824) (lf 127554355527716) (lf 106115624304824) (lf 106115624304824)) (lf 1080992019110461640)) (node (node (lf 79790579942186610048679940) (lf 8855211853688846254096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611234443) (lf 738675560435449868) (lf 11611234443) (lf 11611234443)) (node (lf 972888033719779464) (lf 9002893903664964468772) (lf 972888033719779464) (lf 972888033719779464)) (lf 13798700558169410289718)) (node (node (lf 10671480971) (lf 1008892084880736284) (lf 10671480971) (lf 10671480971)) (node (lf 16308920467) (lf 747687708499165220) (lf 16308920467) (lf 16308920467)) (lf 9076798002144061472918) (lf 3490077)) (node (node (lf 84023517546404981246148614) (lf 783720896249823272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638497305) (lf 127552476479496) (lf 31339638497305) (lf 31339638497305)) (lf 1892581) (lf 3318163))) (node (node (node (lf 1597587) (lf 12886237248) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 8265006136212335362102) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 127555697705016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507057823917)) (node (node (lf 900803497552822404) (lf 8265042144118633463824) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062952877763674276) (lf 882790748645785614) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15973531790) (lf 8560262118987189125158) (lf 15973531790) (lf 15973531790)) (lf 7852466233)) (node (node (lf 5435957261) (lf 819740899725983772) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 1071947981182058534) (lf 103916265447573) (lf 103916265447573)) (lf 6510288921) (lf 3309863)) (node (node (lf 7896026205551489900690) (lf 963870381587218472) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516123) (lf 9395896332) (lf 516123) (lf 516123)) (lf 7047258181) (lf 3285391))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 123158187999296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 15570108496) (lf 44535120453701) (lf 44535120453701)) (lf 16040911023)) (node (node (lf 86321394720907) (lf 864774695634141208) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 972862741596012564) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 48933972254741) (lf 17248821441)) (node (node (lf 14161207443) (lf 819741997224230942) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 140750642962500) (lf 65424767508519) (lf 65424767508519)) (lf 778267) (lf 3408193)) (node (node (lf 10330573028832560971784) (lf 16107044904) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575901) (lf 9002749776382260445198) (lf 4362575901) (lf 4362575901)) (lf 15369543845) (lf 878297594512916496))) (node (node (node (lf 4764917767) (lf 6715326490739862650896) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174537) (lf 698134917183275016) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333810761) (lf 17181818990) (lf 57730333810761) (lf 57730333810761)) (lf 140753663541484)) (node (node (lf 6346382602072256233604) (lf 864774696976515096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362444817) (lf 13154607172) (lf 4362444817) (lf 4362444817)) (lf 103367511432038939215151126) (lf 3244301)) (node (node (lf 99516339658901) (lf 7084369466302363254814) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 1099009161364930670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14967038111) (lf 3457353)) (node (node (lf 237595) (lf 8855401020266358947884) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 10066984982) (lf 4362592303) (lf 4362592303)) (lf 16040911047) (lf 900806791724818462)))) (node (node (node (node (lf 1106053) (lf 1008901984982138926) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 7084369478396991160372) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922744) (lf 135250937036836) (lf 140750441922744) (lf 140750441922744)) (lf 7449976939)) (node (node (lf 79791760605869320014209030) (lf 8264925050528321617936) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8633859947400709554314) (lf 891797947766325260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906414733) (lf 8707755005684329529380) (lf 15906414733) (lf 15906414733)) (lf 135805928259766)) (node (node (lf 11745222791) (lf 6641602571436743295004) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 972867689868099620) (lf 31339638464533) (lf 31339638464533)) (lf 5973401685) (lf 3440927)) (node (node (lf 87421443301511) (lf 1008900880973791272) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543129) (lf 7969732104954111623176) (lf 4362543129) (lf 4362543129)) (lf 1876131) (lf 3490145))) (node (node (node (lf 1409359877) (lf 13422362691) (lf 1409359877) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 12214501430) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 108864805060676) (lf 1630279) (lf 1630279)) (lf 1941733)) (node (node (lf 1006739467) (lf 9664364560) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 1044920335231418382) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1044936275599687736) (lf 53331750363153) (lf 53331750363153)) (lf 1693418338862694456)) (node (node (lf 79724123619464) (lf 8855301932278463594524) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 882806692436803640) (lf 134702591025301) (lf 134702591025301)) (lf 119311441666201) (lf 3391797)) (node (node (lf 13745439023113) (lf 1080969471201902632) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 8707836057283482812428) (lf 1548467) (lf 1548467)) (lf 7852564549) (lf 3309943))) (node (node (node (lf 11074183301) (lf 83572547584016) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 13422461000) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 2097232) (lf 48933703852103) (lf 48933703852103)) (lf 62129856913489)) (node (node (lf 10537246859) (lf 10200875032) (lf 10537246859) (lf 10537246859)) (node (lf 3154485289) (lf 747682760361295894) (lf 3154485289) (lf 3154485289)) (lf 102762089264516544363790356) (lf 3219847)) (node (node (lf 46731190509587) (lf 1080950779504033822) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 1071965573368102982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1728667) (lf 3547567)) (node (node (lf 101715094462601) (lf 95669054717996) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 107762072190996) (lf 12953559221) (lf 12953559221)) (lf 7047274567) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 783705503087001616) (lf 11208302727) (lf 11208302727)) (node (lf 2751766537) (lf 747682759421771784) (lf 2751766537) (lf 2751766537)) (node (lf 99135164195684672269221896) (lf 7305658340891777351716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16443662515)) (node (node (lf 9961448974183116652550) (lf 963853888913047576) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7583834153) (lf 1269840) (lf 7583834153) (lf 7583834153)) (lf 122610110881943) (lf 3293455)) (node (node (lf 810733705035423890) (lf 864777995511398430) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653868811560468630) (lf 76974940848136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12986944728738600517712) (lf 3375445)) (node (node (lf 1302683) (lf 131952938975276) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 17181098006) (lf 4228243487) (lf 4228243487)) (lf 15503777959) (lf 94568939094056)))) (node (node (node (node (lf 1597573) (lf 13087653934) (lf 1597573) (lf 1597573)) (node (lf 999886538786652302) (lf 105565196386356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 614467) (lf 118758396592166) (lf 614467) (lf 614467)) (lf 1941613)) (node (node (lf 110511187370119) (lf 7379508356586416799760) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234853) (lf 1071941932861472780) (lf 7315234853) (lf 7315234853)) (node (lf 1933452) (lf 8560262117887677497380) (lf 1933452) (lf 1933452)) (lf 7986913385)) (node (node (lf 9346855575561) (lf 7084333436405832597532) (lf 9346855575561) (lf 9346855575561)) (node (lf 93089501971846011145191444) (lf 1098968479434702884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5973401625) (lf 3195173)) (node (node (lf 118209782161559) (lf 963865983540641832) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 891787498379329544) (lf 106115288719513) (lf 106115288719513)) (lf 1990891) (lf 3211625))) (node (node (node (lf 2483134469) (lf 688163) (lf 2483134469) (lf 2483134469)) (node (lf 810742502000967812) (lf 900825484228100160) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 134153572876356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13503521126143666995246)) (node (node (lf 765696608578928779) (lf 702645107438092312) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 61026049777679) (lf 698140415546802196) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078722576) (lf 1098986069003206724) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 17248919741)) (node (node (lf 9731932296) (lf 1080949679992766492) (lf 9731932296) (lf 9731932296)) (node (lf 9002857885867424759956) (lf 1098979474550980664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311374549144) (lf 3424567)) (node (node (lf 48929945346057) (lf 1080973869248479272) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564843) (lf 9530114062) (lf 1564843) (lf 1564843)) (lf 16443580645) (lf 3539321))) (node (node (node (lf 1006706695) (lf 6641530507245635469328) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981061849222) (lf 131954818023496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 134154915053656) (lf 48933166964745) (lf 48933166964745)) (lf 7584194665)) (node (node (lf 9731940485) (lf 783709903683698712) (lf 9731940485) (lf 9731940485)) (node (lf 4362461225) (lf 1044920335768289302) (lf 4362461225) (lf 4362461225)) (lf 1761367) (lf 3449251)) (node (node (lf 29139004465157) (lf 94568603549726) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107859607) (lf 118757658394704) (lf 101717107859607) (lf 101717107859607)) (lf 6241820701) (lf 3293509)) (node (node (lf 119307280490633) (lf 864785692092792876) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058221) (lf 134150351650836) (lf 12685058221) (lf 12685058221)) (lf 7986798663) (lf 10201096216))) (node (node (node (lf 13355835527) (lf 79170474672144) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 1044920334828765192) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 7969822192339821985828) (lf 128107668906183) (lf 128107668906183)) (lf 1108019665060905138)) (node (node (lf 9731956875) (lf 131951596797976) (lf 9731956875) (lf 9731956875)) (node (lf 11216124835161132302352) (lf 15570264168) (lf 11216124835161132302352) (lf 11216124835161132302352)) (lf 135804116164807) (lf 3211543)) (node (node (lf 1237015) (lf 7896107270340352737310) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 666607517010395144) (lf 31339772813337) (lf 31339772813337)) (lf 1585320401323098192) (lf 3539285)) (node (node (lf 10478020865789331144716) (lf 864786791604420654) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292335) (lf 7969732112650693017622) (lf 12819292335) (lf 12819292335)) (lf 7584161865) (lf 109962102112296)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 12080283700) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 107764488110136) (lf 1728707) (lf 1728707)) (lf 132507057873069)) (node (node (lf 110511187435657) (lf 8855301925681393827856) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460010125) (lf 698140415144149006) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040648847) (lf 9076770951952484466724) (lf 16040648847) (lf 16040648847)) (lf 7986815033)) (node (node (lf 44531361898505) (lf 95667980976156) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740197) (lf 891803996086911014) (lf 101716973740197) (lf 101716973740197)) (lf 5973385289) (lf 3326245)) (node (node (lf 118208171532423) (lf 900818886352863272) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897432) (lf 1044909887320621064) (lf 105565532897432) (lf 105565532897432)) (lf 1990819) (lf 3244397))) (node (node (node (lf 4630814725) (lf 14362894422) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1080969471202066496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 127556637229126) (lf 15503909063) (lf 15503909063)) (lf 16175194343)) (node (node (lf 24740957888517) (lf 7379409281792660979736) (lf 24740957888517) (lf 24740957888517)) (node (lf 105015105872015) (lf 828747553519894548) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1044943972181082182) (lf 14430134419) (lf 14430134419)) (lf 17181802684)) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1044942876092203076) (lf 1499191) (lf 1499191)) (lf 761939) (lf 3440955)) (node (node (lf 48932092846101) (lf 1080981565829988392) (lf 48932092846101) (lf 48932092846101)) (node (lf 1400987) (lf 7231862345302922264590) (lf 1400987) (lf 1400987)) (lf 15906676933) (lf 3383707))) (node (node (node (lf 1543626759) (lf 85771570872336) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241189) (lf 16107044948) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 135255500439656) (lf 44535120437257) (lf 44535120437257)) (lf 141303419363565)) (node (node (lf 95118293049477) (lf 7084360455804573614104) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583686673) (lf 11007123492) (lf 7583686673) (lf 7583686673)) (lf 65426915254295) (lf 3227913)) (node (node (lf 86321931657363) (lf 7379508364282998194206) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418983) (lf 17181139024) (lf 135801968418983) (lf 135801968418983)) (lf 6376054815) (lf 3227975)) (node (node (lf 972878684850667668) (lf 109962706092076) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548461) (lf 972858889278717972) (lf 1548461) (lf 1548461)) (lf 16577798375) (lf 107212853379100))) (node (node (node (lf 1122313) (lf 6420241635954756255760) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 698136016963354636) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502109321) (lf 7305793448880598712356) (lf 119310502109321) (lf 119310502109321)) (lf 16443547829)) (node (node (lf 96217938927759) (lf 7084261378811794538524) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 16510050422) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061571270) (lf 3424537)) (node (node (lf 47830836387863) (lf 8855401012569777553438) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655849) (lf 107761266884616) (lf 3825655849) (lf 3825655849)) (lf 17181712600) (lf 3539287)) (node (node (lf 85837127663780156267462668) (lf 7896107279136445759534) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 107763145932836) (lf 1581121) (lf 1581121)) (lf 132506789404873) (lf 1335336))))))
set_option maxRecDepth 524288 in
private def p24353 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x386e335868c9c33160421a4e178dc61d0c3b28433882a10ca70ac3451bc5375e0348dd71bc5384e1128d169c2307240534dd79bae1ca2707c5df0d25383626388a29c17106c2164e09886a381e07786ed0ebd38162ef86049acb176c0348d64875f0fc41b283af080d37c62f184811be1380e01e84c70276109c0c387510deb1ee437a4e01868a0922193c327074113d627a835b034d37666ec808c81230884048461b8c1e186a6ffc32f02dd37f6339868e8433086434a4db98bc2107423b8db89bf7164c2ca80289b8310541a58dc11bc637466e887629bdf16e46f744f789ee154269bc41d0bbe11dc69b46398c1e19342e986389bf3174c21a4df78b0235b26fac22504ad37ce2f084731be316e43044347865e1a02048c5d9068d023e0478001012137be23986029bdb0d6412b4ddf8836377a6f5c5db1ad937a6381870c9aeb0a341e047539aea1d4a6f3c20102e537960198dca9bbf01446ef4de38442176c1244de18bc634ea6efc47d0859360e11081b5068a360c0474ddd8562091a6edc7631ba2091a6ecc6e31baf1d0c3b28d8c9bab34643ae4d659aca1ca26e9c32f02e137463c3872689df165c32444eb89de13ac2a84dcf9abe1e526e6c2b3048d372e20985af098a109a6b2c7430eca10d2283c41d08ea3592282c5050a96141a6e4c66b0b8616826e1c4c7084d13862098067089613846e08dc3030d371e29d84390a6937162e18d6699bb106c66e47a786961e9a5d5c031005a2eaa6e1c6f90ec137062eb84e1086d36fe04686e18f0e1b826dec1d100da029a1b6c5eb00e2110a1b5c36b076a0db26ddc5b70c11352e10f8d4a8f4f08843d346ed8f5a1bb26dcc4f3088536de009800f034536d61108267048e360404647a78ba2019412446f98f4e1be219ec48301510ce619e83af0671345e03e8d16835715842be41a7835600640d34db39b6636d46038273184d36d613b827f17f936ce5c38b7d04ea2de26d8c223009608da5f1c391071a237a5e4cbc917a630940d88be897932f8c5e681b917912f8e0df81b317c536be00f80cf19c536b6361857c9b57171c11f4da98162039a083c107005109661fc83fb04b1369e1fb83649b4b167c0144da3827e06926d0c5871b3f1624324479b8e861e6a6cec13f02e11a5605881128d231a442c8869499eb07bc67a85509b3708942f682589b330fcc69142198ad2086239bc7b50e6d365e34288e484370fec10d4d958d1e1a341b18500840f07b41034d938ac615ea143c227050e00a26b6c05d1ad90d1e1a382489b230fcc2034d8f803616826c6c5db086b105421a4d8b882a01a421b4d8985fa0f026c3c05102d9361611285e90b41360e1248d818e421b6a6bfc4810c0535f62b084a49af717a403782549af301ac6a44b71824e04a45b84d7781161c5e38b8d758f761b72396c7ad0e5935ce2fe82471ae31c843ca4d6f9abe1da26b6c415086a35ae045875b8eb61ee436d4d69850a0b123b9c7b50ee5359e20d847f1acb011c2164c4b989a1a5c6254d638bba18126b0c78b0ae11ece1e384008daf1b5c3d9442588261092218c4150861357e3dc875a9abb357460c825b180d3576138826517f508c610f82309ab701ac6acc0710949355e2ee86029aab08942f485a1003a095a6a9caff15e21a7457a4d518826169c22e84249a9f1b9c38c4d4d8ac215ea336c66d0aa1352e18785a9007608ca6a4c285016a044a5d1cba3024e04645db4ba3974604845d34d47827e05b266fc3f919bd35160f483ed02fa083a6a1c78f0f221d2a6a0c1ef043134fe27384118efa1c3a0bac6bd0d7e19ac2de85a082df05bc0098174881f088c02285c5065a08f2055c411075a103a054c0ab001e02a2367c6dd0d9b003436786cc9a7b1e3437fc7b50dfd34ee112835704ad34e62d482309a6f13c42214d35816a0ae40894d33860a0f02698c2fd06cd34be20d822300a600a23d1c7b90f452ac655885508eaf1e1c3ab4d258f761c5a349c66b0d251c7e185839a8dab1b5438f40b783e602da36cc7130ae61b643c9470b9a4a1c2a696c22504b134ae0a281a29a5304fc0d14d2782220b2a692c7bf0f11348e14282ca9a43127c61d421b8ad207bc088821a9a3f08942f782589a3b1d54373c7ad0dcd346e1ea840c9a2307b468846f38f4e1bca3cfc7ad0f3d1cce36c87329a331eec3a94d178bde095a68ac7890ef31efc3bc4d138e061e2a3bec6d70ef9341e0f68d069a230f4c1034d0f8eae1e1c38e4d0d87a233ea685c7310f6a1c12684c7530f761e5a683c3e1040d317614282c68c1b183435186a51849183661386a718a1182e30585870c1930a66148c570d523172682c5e50d1d340e1e884069a030e646674cff81c2081a67ec22704520f0267dc285055533e61ef86330d8133de3a387038f7a1c0a67ac147043133ce3a3872f8f7a1cba678c41f0aa133be28784bb09a133b625d84e699d70c7c6734ce985fa339e14283d7078133960a581c282cf0f640b3820499c7081c10183d902e1338617d834e99bf07bc0c8821899bb170c2164cdb8e2a1c863dc87208e9b1b643a64cd9827e00a266bc1ef043533563a28cd38f7e1c2a388c7910e21334605c82aa999f0f3c2034ccd87ae0a9a665c1ed01ca33261ee8206840b07b41024cc783ce15541e381fa8aef07a42ae83e9041d15d62bb853d0ae9) (q (ReplayFast.packedGroup 6 0x2fe41328e24914b300c2538d4d18de22946eb80eb1cee27fc52886430962294a72cc36d18e6024473a4e3187f208526ebce7712ed35ce1a28dd686db01c41b68d731c62076c72c8bfc9c6301c46b9836d1c6139ce321860a98e7300c6398e7e9b2b01bc0524c7398e6398425285610a6531ce7308e570082300c70c8d9498db31cc63c826518d9395e73984928fcf395c6a840ed81da1f9c3684e7f9cfe30042238bfe9cff01c46b98bff08ba301a368c6ed0da139f63a08754978f1a8c5e34e7b84f6196c4db4a3989ba26d451c82ef14a539e6030822117962e945f0813b006a02bc36648a5914a39de6008c0509ba2f8273acbfb17fa39d41a28be09ceb39d41348c069ceb375c6004e73808e382c738c5bf092d39be60386a917f939b663b8c9704d231c2730c04700e23982735c0711ae539a60238e198b72382a6e4cb0d0aa131be2b48216914f38642124091812231ba303c5b50a731974303431380da36d2048c091062601044538c02812301b40488d730626011c0098c031b9207440d281a907f214e466b4e578d961d42048c09118df01b418980131b692866646826518dd024660183130026011c0208091114f074404c88a7176a046c5d248a7914a353445388a30a1a3012048c06d1cae286427e8d831b6a073c0e88c770122325a684cd091cc9286650c8c8d08ba31fa72bc46708b6320a6e0cc8d178231bc6e085d11cce1c843ca85fd1cca168c63f848f191d0c4e189806d1cad399e03082b10ba2091a732c5a70bf9398e2f384429cc3110c2c38e0a9cbf173c32d84351ade12da72bc0a7039e2ff2718cc07180a1a746074dd19ba2378a50cc451088e320a189c06d1806029c6de81c91cae35cc2538e310bba0c4c303866118210c4e5e58c0506e216e42db8bff0672303426383131431395672a8bc31c4a31c272ecbb518022fec72dc0631c49376e6ed8d8c9cb3301c34f8c0e9caf30143548c069c7b152c2524e31980a113c6004e29818e00a2712cd8d0bb60ac46ed4e158ac6335a5e3ce0b0b862f1a6cacd951916114464b4e038836032c0144ddd9b1a176c15882611bb71d94394824698e709ec1308c729ba717a412a4dc99b92322c2238c809b93116c2278c7e812331c413480909b83196c6464d39867e069a048cbc3192e31c464f80611a7202426dac1a503520fe42b48cd69a73174403087270ec634e4645845108693656233844f1919360e2f784429ae717842214d3989fa1a7c64f4ce98366380a671c5ed1b2930a602d8db48f7f099c6c147bd83da338a3ddc5d119d11ee62d18e288f6b179471e47ad8ba6376a306c60d18511eae0ec8dd28f23015c718478f8c9a38923c3c05b1bb91e1620d8dc88f0701a46e0478180d238523b6c21f1a7107ee0f381fa842307a4108422f843e08ba119c21f046507f60f381fc83ff079c0ff41f783ce07da0fcc1e703f1108e2098422842707a4109420f83d2083a106c1e90419092e110824a848b08841224437882a10da123c221048d1d3e2308d728e731d3c39c47138e9e1c4a384c74f0e111cfe3c8873e827b1e4409e47438f221e3a371c7430dc51d8e3c387628df71e1c37d46ef8f0e1bba3b3c7ab0ecd1cc63da87308e7b1ef439e46d38f7a1b4a2a4c7bf0a911cd63df87348e831eb43b646e58f761b92365c7b90d9515263c085488e7f1e142a4473d8f0615221d5c74107551bc639f83aa8da71cf41d5413d8de204f2006c6d300191b46368800c8d971b2c0064df980c637e219ec1db0679378e0348de286db10741b64259844a09626d5c2231b5535ee1128d7a9b1b01a46c64d4b84ea352a681c3f31a0534d603a8d34999307b4664414983e20522147c227051d0956112825484a70894129420383da080a104c1ed041108fe111823e847b088c11e4239844608e211dc22304750946112825088871074221430984520c22261c41f098508de1118236842f07bc10b421d83de087210ac1ef042913f62f584fc9bc301e46f04d1f80fa347a72ac06300d22ef26e1c0290b260952156c0f300510aa615483b1055935ce01e8dc299d309946b945398ac614e2383c3f719d10b0638383ab0f221d0212bc06f044a35ec2f482bb0582095a193c405064d394e18581709ca301bc6f647298e861ca2714c27b1c5138061348e009c9f036c24b425784ae39361a883c09c9715942524e498bca1a326b9c221056619446b94d719ae217f2270c13b09c1391e6e785fc9c8b08941ac85ed04a5390e2b484a29bdb08946f64e41899a38fe3c587718f7a1dc26e1c4130b4e370a719c4151c651a4e2f683590d2538f6277868c884f104c213424984420922700c2210ba238026edc2211bf20adc6ed4e3b822e022a71cc5cf0869345e1128d169c6f00bc0de808c9c6b04240144e3389ba10da6e6c2211b99345e1ab8d169c6317446ee4e2f8b4e172c32885fc9c5b048c04543478cd6170c1a34ded8bda37b23cdc6e30f3617f2715c79b0dc538a632b85fc9c4f04ec0d981869c43075471044fb9b02021a27bc4fb09ed36e603d8db8893b12742a844fd883a01ec27e84428f3b1eec3ce46e98f721ba23d2c7ad0f49389614c85ab0c3513d60e984f49c47075c710c043014d377e2dc8dde885b106c026842c9c3f02b40774e1d820602a239dc7bf0e760eaa6f7c5e11bdd377611082631bb9) (ReplayFast.packedGroup 6 0x2ef25eec5bb04752f2e69287970bf92f1e2dc8506978b00fc2d98bc1061e2f0e3ac86d504652f062638426977f1f4438a446184e211845df429f853e08da5dfc5b30462343c2134bbd8bc616ec365cdf504aa08f4383823a82f305e43654bb58b8e08ea5d9c045046d2e962b284a894a734941bc823294733494119471b80e211ec05246f38de61c6a515c047090202924d3c37106d60d144d349ff87b208124bbc03f0b5225a62fe879711d7346421248bf807e394c11948a78ba222fa3b4c5d104d6091a3b0c56b0d911a862ed80690566376a211c03d08451a7e2f7810304a91a6616185e91a590ab609f82ad1b451a5e1618dd28cab34240bd463980ce38ca2ebc397080d02460488bb486db00e41b644b38ae21cf43c5436d896a1dac3b48d191abe229a193c0631bf20ad4703420b85fa0cca078c28d0b4103b616583bb051600a40a4854b09510246076806f01221114601820b085e018c1b68e5115be303c2eb84350ebe1d843d286f901e2120c2f18de1180a09546fa8e7717c21a64157833f1c4e30346088bcb0b6e0754193860504ae198c6058639181103c60318445180e03c460281db0242294c72f436d841610bc076809117fa0db42418c050d4e1a845d2436d97fa301c34f86a5181e0db460644058a9a1292194cdd51bf10ade21784a6841703b4048820b056e195421085f309662c3424288eb03b639446498697192232542538257065210141d048eb98ea1a7c3528c9319220db62f68e1a816702cc147420b84160db460046558caa32342418c8a8cab11e423d8c96896712cc04840f181e2301a1b6c09108f6301a105c0ed0be603c6737869d1ca2303a076cbb517f6300c090836d01da0244222820b090612045ff8c0500c636343b287290bb60ac4125833f0ebe1bb407880ef00061d7468c8dcb17c20d2c5e0420b812211141b68e5b04ca301a078c20b01e117ae2d580af00720a640628d1d08490db65fd8091177e02441b68968896711e4602436d980602442228a2b1aba301c2e889768417082c69c824a81db2fec60181210122027c22280ed03b60db423d8c01096630122efc5dd0b6a1974302436d81da073c048836d176627fa1b6c0ed03b6301460181210122027c2f58a2b190609945de40ed81221114076848308f628e447540ed80c211146368e2518da01846018121013e11145de82b701da0db421084790bbe31d4646865514a10db61b68bf68967300c25988ab8a26146c4554bc1981e383c6064bbf88f63002529c56b0a6927fe03184451b1a1d943948c0503b627fc6034969980a11e4600436d992e39b463b834506d91eb673e84b4856f0adc23c8a52856f322c23a8c8081db11140e881cf192e31c47368c770d4a1744030869f193a327c0768c9b0f5a0adc3278c8b048e11d43908969190117ae048850b0842121460386a30d3a303c2f58c0c977b21e42878876976710bc603869d0d462e965d284a69457024423a8c8d0d3a1a8c5158c92896736346b784b28847131c2114bb18e06331a5d2cc0f01da30324ffcbfd1c022f82475c06111d6389464548eb9cb631d435386a1192227fc4754a5388fe31fa515cc9113ff03b425345eb8bd6386a4bbc6a30cb6399c39087951cca17f46438c890b461ad464249698f2a3992475c0611c4a324a45fc5a70cb617f43ca87211ccd20b621a864f1c8d1f9e3ca87d19abe363232ac7270e421d8c3ca8d8d18fe399432a86a5192a323c35a8c9086db1a7c64f85d104921a943908c9d0f2a19ac7328e490c9e326a048c09100de0db405480a7008204ca0bdc0391aa103b63358e4881232ed45fd80ed06da02446398be11b1a1d9439485db00c61f44637817b067e1f9a3f4c5af084d1f4647587d1030a1f9e158824a81db03b47358c0082f705ec4bb817d145505ee0c0817f12d103b65da809118e603b44ff836d1aba05ea3e8cc6f117d03b6639836d0122300c0388e630152029c08a802b008e010402180ec82f7294c718894a81db31bc5f0805f0fa21f9c4bb87e902f603b40578ba48fcf017c6038bfb02f205fc5d28bff044220b405787e68fa3017c3e88bfb174a302c73c80af056e1bac077494b919226d40bf894a94a723244da81811349294615882468da31b440774a198c86129a2efc5d10bb63232270c5df0c110db65da84e103b60db46398e57008202445288a190126294c5fe8bfb04c2397250cc1db1b2a300450c8bfd17f609846b94a1983b628646004a5183b629440378bfd1806129c2f48c0704aa190c73d4a5183b639d2452c3d3040913865da84e106da31cc04888a501262944529c5e304aa39cc2534a51812231cc1b684e114a207546008be1180a137425385dd149636ec5e584c9181929466008a5118ee31c41308e5494a3300450c84dd136a2fec51cc26117f928660318bf31bba2fc2270cbb514320244639836d00de229472b8a511ca207541128041035a129c71e85e91af637d4321833f06a20e5c5f081491c06300451c8bdd192e327c2708c8094a32ff45f08c01180a13744da827b180d28661b68c731cae01040488e5903aa28645d98bb1178a2ef45e18bc10ba201a426e84370eba34643a78bc7177d28661b68c731cae02446018a51143127fe4ff8bf094a32fec4ff8a51192e099472a4a5189ba35744da4a19943237024ffc06117ea))) (q (ReplayFast.packedGroup 6 0x23256ecadd16a117d602d824705be022a27ec4970d522d7456d8d190f2e38bc3aa87410d3a1a8c21085f30b9e17d427e4add8a9a153c5a98b1f0cd6338a27ec4971bfe3d4c27e8dcb093e04a40988f11096d13f6285865f091a2db427e8adc96bb00cc34e86a30b4e1b743708d190f32109c717850f1bba173c2e88f53083a2d747ab817b1531377637087991c5e37fc36d8d5f1cca10dc325865b1bba3d4a6ffcb6b0d6a2d9a6eec5e70c22107437087991c5e1b6c39086dd1a322d7402d8247055e192221bc05d086d372e5488b5b1bba127c5554add95ba3d3c54e4adb84fa00cc3a78dcb15ca3d6c0918e57011606b456d805b03da2ca46ff8abc95b72b6c7adc1ed15022a64197816f035a072c046805915052b6e0f681ef0246395c04581ad036e01747ad8d2902de0cbc56d4f5b9586345c55b4f5983e207b4027816c9bcb023c72b812915212d766f28b5d1eaf2cb435a8b6c965b16f433586b516d62cb47aac6111b093d4e5aa86b516a13d460f881ed02d93d3e0db8e569e9b07c40f784f3034936960f881f30b3a36927a5c4451c153d1e02e82731e8d3d261338f47838202326fdc1f103e637ea7a2c54d1e8717742f084a2990316e423e8c809e8309f47894f3f80b206bc0434f3d815e046406247ad8f5a109279dc46b093e2d3279cc4250ea6022a3d0c7a10eae1092395cd250e553cde094812315213cd61ab8db69e672d0422f8b5a9e6307c40f781ad037606bc5848acd06ae068a797ce2b01153cb62ae8eea9e570ad408c82f49e53178c12a4f2788d62cea6e1c2251b852ac655882b505622c9a558c54d0a9e2a941598ab09e4b2c741588aa69e4710742524f1f83e207cc78f4f219b02022a78fc23b044616340144f1d87d2100278dcf1709023c6678c825b04de29ba78ccb0704c629b278bcf1704e209945834f179626096c5924f159a321fa2789c5cf1ad908360bf820c9c4f17bc03e8e2684730cb411c4f118a3622b250cc43902222862787c227044a0b12786c5551d253c2e68380491db5066e0cd819f00513c2629d85049e0f0a2c1654f058836124230ec6250c3a1682781c67d0cfe1682780c3f90ace06846a04eff87f2064410a4efd8ace064c10b4efb8ace064c6a04ef987f2067410a4ef78aaa02f277aceef09213bce2aa80bd1a2615c2778c555017a344c2b94eef8b8635bc7058eed81c20822775c2111dd31c2c2b84ee78aca12aa05ec3cd017a07f2772c55d12e93b8e27684a48a230f8435e42cd8976144426842c9859a0edc1644ee18c52124276fc5bb047d3a9e1c28ea69dbb036c6834edb87c2081276cc0db04053b5e22084a49dab0f5435f4ed380ea0942768ceb70d650c761e4822d07120c72767c3f31a013b3636386be89df16442774ecb849a0e72694c35700f234a20a0c67302813b2636381aa88170f4c2054ec78d8a02aa762c2390b8a17043604ec381b63442760c51b09a13afe1f086be9d7b190c08184a89d77052c2674eb98d8606aa75bc7330f6d3ad61268da68c3f189c30f85a09d43090475045d787e2175a750c103058903561ef8ea08193035406480289d6703dc05b4eb18b7e382a757c0dd026d33266648205009203340af802884270fb42af81850d0a084c1a78ead8e6e1c3a129c5e904a51c2638487769d431b0c7504eab8b8208f2754c3d11d21036606c8d069d4f19ec3574ea58a5a3532751c07500513a8631586be9d3f18b474ec0dd05553a6e2b18cde9d330f547484e8f87f63a3a74bc5130ae93a5633686809d2705440fd4e9187e610320ffc15b03fd3a3e07f8e149d1b178c1294e8b8dae1aca667c3f10726333a744c04f046d3a1e1f8839708153a1602d84570bb602343ad84369d0716cc6044e818392368a73fc045047539ee735847b032e029a735c47b1cd539e602b811d010d1c5e0dd8c010e2e023a66cc07319b139de094808e9ceb176c1234e6f9812048c6bb4e6d8b02091a72fc6e1011d05060a083089cbb08fc072816e9cb300c40918d771c1d395e091808e9cab17442d4865b0bf9394e02581368fd3132c3f4469780ea1a5a6f3c0491bce05cc67e8e28978300bc2318bc09c8f012c11d4e3b84de16c418a80870e2e08ca64dc04f193522fe2d988be9c67159c66b466f8cde0c226f3c0491bcd389e2e380530d9534ee03c8d3a9c4b013c2e28331047938662388e0a9c1f16a46044e038b9e116401885a90f350a3e309828e9c0316a42e58651179630226eec02d00ae38ea6ebc4f308e2360a3cdc79b011537562e380531c1513b627684e90aa105760ae82329ba707040474dcd8b8e0cc406e823e905b172c4164dc18b662f026dec053177935be0288cdc9a7316c46044d1d88e6382a684c5d51b99327e25a87410dbd327614a80c4993716ec649c32b04790c461888c92992b16dc3014c938b6208ca648c30f133d323e2d98424991b174c01681251ad91bce17e836882bb1bcc0ae4c8b827e3502644c04d1c31321e0458d81048d32162f08c8388ee1822640c5e30c1131fe03c8bbc98eb17bc12a429f864a0a7a639c06f014d303632d84510bf9302e3a084b4981300dc14a8230980300f45ffc30f04652fe624180451b792fde2e2823c947328e43cb4bf585fa0fdc1b44bf387ae33ea0c6c5bb08f617843044149831a05225f8c06d039e029a5f0c04500de) (q (ReplayFast.packedGroup 6 0x37dc2a68f2486b715346ad835b00d601bc038806d159e0994793435b9ab607c40f781790082029c6fd8803159a2b2c0d281a306b63c8a566cf171a762b341388ad690070a8c4014f2795ae3c962ef84aa9e4715342a7847b090613fa6adcd5b1aff003c02081789ab7356c6bf4f1b80d610126bfcd7f1e4a05dc2a6854f014e02840bc812b1e363c5c23d84830a023d44791825b01213c6e0f8854d03e608943774d7f9e4a356c0538d7f044a3c6a6adc54d1ab53c962a685c104760a8c6ad81789e47153c2a681770a022c8c58f8b1d157a137426381b311dd3c7e3a98e3682bb16c418a815c848b098c15881b5068a39e46c082449e2307c40f9822500fa00a26bbc5b3007e35dc1184e8383da07cc073804d092139be13f81b5011d383e12e808a9c13114c79d4e038b4609ac2fe4b1994e22c6459d4e0196b634245904dff99aa100263ac07d18e937de57a826515c137ae131827d164937962a684a89bbb0ac44374d6b8d261cae39582f48f7338ac3dc4d5788a632325e5c1b709ba3a125b6c179150a04640918aa100d629aa596c03f16592c3634985a917952a1e228845d16711bbe791802882f305e437782251bb929fe20e84a29007011478f47f18cc618123abcadf04da2b92377c179092e0efc1d983b916da0a943f886ef058e29ec3ab8f170b6a3d1423d86088eaf261c6b58a848ddf1bbc24b817915de2db41d983bf054a2a1c6ab87568fe31bbc54383b3077e2db41528aef02f2125c3f88d570fb91fc63ab87dd95c20acc57d47578a9a153c24f8a8f1b922d3414a86930cb61c743ab817b16722d546bf865f10051bbe1d983bf16da0a945778179092e29fc3778ab10fba3c5c400829515aa1a4c38e87570fe205ec79247f1808e1fc256acaaf05622c92400cb0705622a8a3eec54d0cba124c6f784a48ddf2bbc53f812707720efc1628a8707662db4152849703da15346f288010fba0a5405d8b0d160e2a8c0308493095203bc377872715aa2c1c78b8e67162537960bc8ddd892635fe0f881f30836011c0144a7f950e05e40f881f3151e107453f8029008e124a53fcaef07720efc1628a8914fe048415881330f892a1e21783b3077e2db41528aef02f2125c5438a7b1aae124c78b804715be0a543f84d6b852a2b7a6abc49702f216d47a2865d1afe124a543c42f0a9a2a2454384931aae2a542408adb0945355e12d84511a9f1f9c72a4ce38836124a64fc3bf077207cc0f78113093e0b1a3f8c1f103e61fbc3f8802896bb10bc53d476b84c637aa002c447007212d41b6876b000a1b940624adb8b6a19746ab417982f22b6c5ae8497175715345b1c5df09452d7654a8a7716b22d3479b81f103e62d8c5ae8b1296c70174229802d04de37dc7374adb82f22d8c57a421f88be2b6c10f4b639be6124a563cac7167a117c5ab4ac788c611a459d4abf958e070455f4b47820621d2270c4e10a052cde0458d811a112cce590845f163913ee02d84fb1a112cb67418adb9a1e323a56ac65d1bdd2a36096886e94f309e45994a7395122c9c58f8327154929a601680331519227e2f1860491232244443888505aa227a443c2d105ba221a448c87f11220ba44454a678ba635b23e1cd4f018913f6018802d150d087e1378e8282f329e427e81f103e629c4697817914ce29b453a8295006e09c470784510e3229cc373849f1e7a29a20bcc3b3077e07cc0f884fd14e234bc1528a79088a07bc236827d08d6116479b8b5715222eac6018b49043e0a54707849f1cc61c5438e8131155613cc37087c310c602bc02b8ad502f239e253cc4fd03e207cc53c8d2f14e329c42328f2694e329d422e8a7094f313f40f981ef15b6299c53c8a6d14ea194414a82711c1e049c38c872d1e560bd453482af026e044a56dc1f103e611b413e846508d6116479b8b3b16ae2a445d58b5b18062d2420d8651052a383c38c871d0e5a1b8417a82b3164208946eb802915aa014479f8ac495b32d8c7178b3c886f35ac21b44fd94d609f427e84971e6e2b645498a910cb62b6c5968a870062327c59b4ad996da2b6256ecf4d15a12b665358f3709fa2b746718adf15b22d1a6e5c2c3160d338e13e854d0a9e372472c8e0100b6015c5a78b1f0d2e2aa25b6c1f103e62d766978492968f09f472c8e0100ae2d8c24f8aac95b309f47078e591c021c7402b80590dc2395c0d68f4d15b2127c54f4b379bca022c0d68059166d2cb613e8adb083a07c40f982230b8234bc0148a8d0056013c5408b2d1bca3cfc0d68b379e9a2a0a596c6dd0dc234643cc87e91c5e399454c8a970b9a17443088a9b151219ac6c24adb83e207cc5478adb0b9e01746978a8d00662c667978e6495bb00b47a04adb950e2a3c559c05d1c052a76045805d15d529ee2a684a28d3b01a43dd4327815e0464193469980c63822349c2711c1d145e278869289fb125c27e86990d46145a34cc27d092e07c40f986a90d461a742fa8d2f153a29ec54c8b37162e3964700805b00ae2d9c5948ab306b21a6254ec27d15362c6472c8e0100ba015c5b48b53093e2ad253dc1f303e234bc20d827d0d6a2a7458d8e591c02016c59645f596861ad45a344fd892e1a8c28b827d09f9145e53d86b514f913f624b869d0d461aa4285803316ba2b6c3a88d190e42357c3cb8e2f09fa399432d85f51b962b7402e84370a2e) (ReplayFast.packedGroup 6 0xd6c57c83bf03da0ee42ef8e1318ea0b2c34f887710a6054c0ad8849072a21c22e6c00f02f2012455c45178b6a32121b1c2f7001e05e40268af90b6a32145634347837a0d8c59e42f780fe2be41a382f7091e29c457a4363835a06bc56e43598446012c01442f795ea0d1c57c82f706b200cc34e435985ee1db41a3835906c61e4420e851686c70d1c3b682f706b210741b185179e22013459d43638eda0bdc1ac85cd06b607c40f983631a5e300c5ad8b210b52145a1b1cb1d06c6016c553811d01162ac436a45cd86b6015403e874e86b30bdc3b6835b06b2173402a874f80ee1d3c59045cd86b20bdc3b685cd0f232c8402d835b093e1d3e555811d1e421e422e6c3590b4e108417b876d06b60d8c55885cd00ae1b5438fc11d01151b5636d86e10e421e643b48a768b9b2a945ad851780b61eea1b1c07f193e2d6c08a85cb0ca22c8402d8b1886b30bdc3b6834706b217341ad8af906c6145c3cb45cd893e169608e8aaa86b30d6c3b6834705ee2be41ac86dd0a2f34645364359883a3c44024804b0b4e2a140458359093e0d8e7178b5a86b3015c55542f78eda0d1c1ad87a70b4a003c0268049009629e4094865b06c6127c53e85a7150a38bc7328b151592173438b8b69166a0d646cd82af0a2e1d543ac872d0dc61b5417b808f04660ffc0d6871e8a2f38bc3f4874f16ce145c56c4a85801e07bc3cb87991a32349437084270116023c02c81ad150a2adc79a8f4d157d2a165418f3094fb07bc5858ac10b522d042e585fd0f2e1e6469286e11a96023c79f8b2f035a3cd456843638cb60134094804b009210741ad8af906c62c2c5608aa70b52015c04586dd0dc234943cc82330bfa0c542e685cb16862d1453e8b4086c7196c094835b1aa207bc3ac8d190dc61e5c045808f1cca015c02c81ad0b9a2a7c55a83631b6d2a0e0aa823294fb184433585bd1b0929e609483470b4a012400787a70eda0d6c53c808b011e016c02c81ad157a2b3c7a681bd164529e61a385a50096012402680150f4e1db41ad86e10f3229e453e86e10f321b7468c841d06b62be458e8a77157a196c30885e70fd2399459485cd0b7a2cac33585a094fb0d6c37087991ca929e65858b070b4e196c2e885fc8b4b1e9c3b6841d068e0d6c57c81f103e63c44247812914f229f404586dd0db634643908d5116162c741118791005201dc2d24a7d83e207cc02a805b0052088c5834a79868e1e9c094876d083a3c441ad8a7915f2123c1ad86dd0dc234643cc8d511caa2c7253cc08b0f7f016c57047a7868e1e0c57c476d868e2be453d876d0f0700cc2478ae68edb0d6c57c81ed03e61e9c3df8783022a039c536829105461d643b68c028f071efc3c18b4894db2b7c34e47bf86b604a43df86dd15391efe68c87bf1aa22b9a3dfc48f15f11e9e57c835b001e013402580d70f4e346456f8b390d3a2c2c094865b15651e9e3d3875d1c722baa3d3c1f303de017402d8057163e2aa416181128edb1b543b6478386b63c4a34ec48f167516962478aa6868f0d6c0bc8a6d14f201d43d38a7d068e2a2458f8b27191a2c821a3c35b02f229e403a87a714da29f4542807300aa2db42e88a8d14d200b40178a8f15061e0c54b8a810d3a1efc2d28a8b068e2a62546c17900aa2db41ad808b0db61c843b482b306b617445b68d6d169d2a160bc805516da2a545928b65005a2cda3d3c17914f201d45368b6d15361e9c5a68a95164a00b43b547a794da29e454d817900aa003c5b6835b0f4e1c9c370808b011e00b401781ad1ea22a023d3c35b14da29e45468a9b150a2be4308817900e601d400d801d16da0ecc3d385cf1ada00b43c185e5155e05d23d3c35b14da29e45468a9b150a2be40bc807300ea2c7c56987a716a617945578b54950b05e403a8055055e03ec5488b4d163e2a143b44a9182f201545b68a91152a2c9401685db190d2a460bc805516da2a4432d887a950b05e402a8b6d0e4e1b84542808a95232a44590802d1e421da254dce0916b211645a44783952a2a0c5448a9b08b21e0a546ca8d150b00b45424a8d96da05e45368a7900ea2be432f8b5515ca2a343b58b2495cb173c22c8b6d06b635b256fc5a708492b362ed8786955f184432f864894fb29f422c8a8d88a62d6253ecb4d08d62d2253cca6d080929de5928b271c5e2c72536c17900ee01f45b6807f06b629b456a8a7700ee10f4098887494ef11ac537cb2105622aaa536c3b902f201dc1df807d058a2db403f8a8c86b72be41ad8acd1bd629bc270817900fa0d6c5668a6f09c205e46f58075159a1534255861106b60ef42a78deb14da09f41378b4d155e2c4c02e811d0b8213840bc8a95003a003c01680af1b0a08f411d832d052219dc72282af01de1bac3728f3c94db09f453c435b8a9a3d0c1ad84e102f2003c5ee85b50c5a1812270c04b09c10d6e1ad8f190bc629b43f88a7c94db0d6c78c826f0bc62c6c3f8c5b50fe1200e536880314ed2b361ad8a6a94df2b7c13b8af494db29b4592825d162529b61358277160d200e537825f14d91d5e0e480a089c31704151823a86b71384570806f06b605e4401875689c30d6c1308ae486b70d6c0ed8acd09c237b46a981db0a9a073c2a78ded0a0639ac5b144e186b6073c0ed854d0a9e2eac6fb85b508f613847354bab975637da56bc12b02f12b36035806f00e2)))) (q (q (ReplayFast.packedGroup 6 0xb1422e845b16c22ab4591865d0562203c256881085ef2b9c578844915d505ce04884fd06b605cc6bf81f10a9a07cc37783b9044a3c3c3f98ae105622a820b9c3bf0a9a0ee42a781ef00e20254037806d01260b14280899512961e0a048cd7f06b62be40f881ed03e60bdc222809102f2039c3c8848f052205cc1128029083a1db428b87c082e735fc0f981ed012205e4073829115f2123c3c882f7088a0d6c0f781730d2a327c15785f50b4a19aa0b9c09102f235fc57c879105ee111424781f303da039c148835b077e07c41dc82c50a2e05cc40087c50f8e00a20b9c35b05ee111457c8d7f012205e43c8848f03e607b407382910a2e05cc0f8869d0b4a107423d8b3f167600a432d87c88a2f14e42d2851681230bdc2228d7f09fa0d6c57c854d0a9e01c4037809700d601b428085cd16da1e44247869d012117361dc83bf058a07bc437884910c221e40bf878285ef0d6c27e85cd02f22db41dc806f077e01ac162886f05ee01c456a874f10e91e0e56782b1153d1d3e537845108ce2d2a17bc5cd02f22be456d807105ed1a760f981ed01ce0a441ad85a50f05173657c8d7f0e9d16962d985cc862b16cc01f831489fb169427e8d7f00e211e4052835b09fa16940388479083a35fc78881f303e200a40bc8af9091e1a742a6812b09522b6c57a469d82f235fc052812b15ce0ee41df82c50fee1fcc22e8a6e8b4b015453585a515f235fc78d8179091e1efc3d3817906b62be42a684a3094a040c32187910d391efe0f7854d03e6129456b81128f4f2a1c5a4844b167516962d28af48edb153456b876d09451e460f681f30546039a3c1cb39163a396c553469d83da07cc073829103e215342a781ef0d3a00a43c185a70b9a372460185cf181a196c3ca87cb0a2e1a543e88dcb09451e0e2a681ef16722cec58585cf0cb616a42fe87cb0f2a14e43e88695163a0b0c251469d83de08942028695055e17d42d485cd0cd72ce42ec8b1c8beb15342a78dc9160e1766034866a8b9b00fc2e643158fd20c545e145a580aa16942418a6a8b4b2be456d8a7a8a732cec0908aa68a2f300c0908aa289fb01545354311807e16cc11842f78a9a01ac255417383da07cc31680e680ab2be417b8055088a2b6c53d82f715f215340b9817900ee1e0c254417380aa2be4247841d06223c441df81f1077207cc0b98077093e2ccc7998029058e0acc409417380aa111457c82f70bc216d429c8de480ab01540b98aea80ab13f4188835b15f21074788848f00aa169464f81150f7e2b9c20e8f1103e607c401482230bea00cc04586db0e42342424f85168b4b10741888f110b4a016c02b8aa48b4b0ee420e83111e220efc16285a503e607c402a80290446369427e8af9091e0d6c34e8791154e2c7458582b10062203404584390db61c847248a510bb22d123c8c22315f2123c20e83111e220d6c019808b0dba1b6c68c87210bea323c21288011cd9015627e82f715f2123c20e83111e220d6c02a80770f06138434e47838bc216d432e843d0c051a762d285170d3a2cec70080331e41145e58a851716811a7632985f51a12302c39245f5960e2c7428bc0310be913f627e835b02e605e45b6805515f20bdc547802d01161b6c390840500ea2c7c6848517169d13f60bc82f700ee2be42ef8de482e70c4417b81f103da1a74016802f0f0629a427e8a811bbe326c5498a8b02e60cc43538a988f072be43c1869d8d3a2d723b6c1f303de0b0c03a81128b4b04a42d2469d86221a7457c82f70cba17743a78af90c2210bc2a68649020612923a7c1ed03e618cc07346d5803a363a34ec42f15f20bdc0bc869d0a2f184432e85dd0a2d1a7602e835b16da022c36d872115f20bdc2da869d0daa178c6b685d30c0a198c5b546d5885e29cc5588e748d3b01745b6808b0db61c840bc807515f6342457045178a9a145c32445cd884a343c1184517821e12921a3c6d5037636fc38e4311862229ec17b83470bc60c4457c854d0a2e0b0c2524347868e0c44007817900960134015835b163a2c1c58f805d089a1a74590434780b60c440158af905ee0d6c1a38a7b0bba145c15785cd0cd62d4c5a485d90252321a335c5db1bb5173657c835b06220bdc1a38a7b0bba00542da80170c221684007817900920134015866b0b9a04a457745cd80b6022c3b586dd16722b0c78a8b50868f003c0bc804d068e113422f8b48868f2ce42298b3a8623003c0bc804d05ee2be41df83b90bc20c4412083471a6e36e423b8607058e1734577845f15cd17361de83b904820dbc3ee8aff15960d2c4f9434780b617840258049009a00ac00a800f002e2be42da835b158e0d1c2e68abb158a1a7609485f581161b7468c8c8e8b9b0134563805b00560d6c2e686dd0db634643908d09084a012c1ad8af90b0216cc1238b15055e145a2e6c08b1c6e04a45ab45178c220d8e32e8648868f2b1c02d835b15f22b045858b3b167a0d1c0948e3709f638ec36d8b4116861c8430885a10cd62d142ec8787093e2a9a188c2f70bc22be418881290fe22d7a188caf905ee003c0bc804b06c62b8428b804d00560d6c2e6869d0e9e06f404786dd1a3234941888b2f1b822c22188c00f02f20134025802b15f20c4458587e9162e1ad458d431186b62be436a83110be91d3e59e8b0f16621c5e2d987168dab16cc600469d801e) (q (ReplayFast.packedGroup 6 0x11411e4bb58796155c0ad81fa97570f942004a9187da2a425bcc28105552dce38181fa96db1c143988316869f06142af834f1d5a083a5b5c0b9092910261f9840896d3342c18d4b6785560a9c5b2c04b17ed2cf60258049066518c63428a60846b18c411a8ab5956a291a318cb3d16c608d43184b6387e61e0a5b0c69119692d7e011801701cd2d764f5804506652d6e2228a508f6f0f3c6c847398e721eda5acc28b016d0b1e1138225058d27e61268eb500e60b224f5c33313f208ea4e1c6450c8e16824c7c19d033200a2165c111043a0b2c03c82c48c6318c44c782eb138518c617182f113d50b2e31882ca96af2e1c5bd825f16f10a3e3148496816b02d4147416b87b205aa5aac70301792d4e25f855095c315a46788ae096a31c3c5a7c6ff03852ce67808534956f0f640f6816710c229dc55b89fe957727e4723833293f30ccc2e28336835301ec0d449d9895218ec59c49cb939627644fc4335866a170455d49d985b60b4c4ec4b4d8c521b025a5c07303452d2624b8491009a36a25a2c55702a6148426a4b4398ea129a5a0c56919bd2cf659e82d31415139e34284bb0a1e06142734b3f8bda1a3a367c6cf01192cf611a89ec96770fd46804b39895218fc2d0861d166f170c2484b1396262df4609826b184d2cce31586c8965733dc2004b298d0a12ec3dfc55f0f7d2c9636486be9413155c5044aeb9db60cbc3604a9d831e31ba545c557078e28260a981fa8c63191c6fa82c48c47065475a432187760c841534235846a2a2c5234235938a2cac50483f3050a2b9c31186310c2e3aa4362839306b6339c18f8301046a358c6aa8d5c846b2cac50483f3050a2b9c30b835b153a3aa43628393073204541638d99046a01d45918b3316512b9e1eb8aea941327145738a08863f0f5c18f8b2495cf2b9c3c14b3582a60b32573cb2b076e100c573862b14112b9e1eb8ae70d752cae6818b2a846b0a142f18ab307ae358c2ef8235054d2cce04188f4966317a43244b2f95921922504c2d905e2282230fc61f0c2a1682595c9c505b2282a594cb8719ce09c418f8b78964f0bf41b24b25853a0f0210cc1ef04320852591c04101412c866a4869505552c7e21c8b1a963b2dcc0948bb69637159425142558bda01d412a4b1980d62c540504b1780d6029458ac01102252c4e589826904ce2e1a589cc1904fe2dea587c70905991bbe0c88b0f0ddd2b6e2b48d4115b6335a587c3690bda095403a8214961734d41e046fd8ee21bf2583c2cb058a17a4572c06f1be92a361428ae48c4f189c5464ae587f62b92294c0850a52071a129c253160d2c261298d1f1da63b9a583cd1f1da6129a57dc28507b618ac575c6c115cf0cb41534ae58c86349a570c10719ad2b762b2880c95b706240834ad9851a185256bc439090d2b566788f0295a71ad419b4ad18c521afa567c5690c8604442544acb84522ae20c9c19304392b2614483c0821b01ac0524107821a041a563c3ef04212b160878e34821707c417f8ce6820b042c082416b82d63bb254bc0eb07de2a5a561c07904a9058e0b1816b00512b061f4838f1bfe1e9a55fc19b1a8104160828028957b05840144abb866a0cdc027823a95730bfc0144ab782c600a255ac2ed05ce263a559c2c715520b2a558ce83092d03c667e80f107812abe1f483e512d5272e16d82e713952ab60258bdc955701d46f64aa980ea37d2553c30107812a961e08cfd0512168254dc3d715352a8e6ff8d448f47028424446358f4618d2550c6710b412a7e0378250953b0a141eb805519d60a9254dc2a715330c7c1e04a978abe084254ac3e904212a4e1ee80e505552a460c2855f041d2a3e31d863f0b412a361eb82350c830a14153463d8c7a19042d04a8b85da2712544c0491cb90db6223836c89f7098c27d424580b60912543c5d11c052a1602d8f489503115c7a34a7d8aa63b0253dc2711cb1118601f8460905b11444164a798b9e303232ac45d0ca9229e22e88a694ef00446d7474f8ab61d3a443c2db110d087e018821e841b157c1064a73805e3cfa2f5c1190bd529c61e58e9294df01246e64a6d84ee2aca34fc07d0d3d07ae01b8c8e827b07ac09e4a698ac212a2528c03f191d28de2f28aae93e701a473a42398b8a08e23f4c03d0fd126560e58d28929701b474048bf80a2386214fc04b053d21e603d8dd690ef0994733487187ea385227ec64d0ba60ad427e486183da33fa10ec569043908fe2e0823e90a71074788481180a62ed2407c3d51d99203603e8d829003014c6d547f783da0f84360862f0c42154425e85a08fe30fd477d47dd8aaa0f2c29385711a263c323e5c557017908761fd811104391f2673884928f8f0f7466447c58ab615542b847c1834238c23dfcd3f041d1e9e2af817f041d1e4631984968f071b1468d476d8ad21da60808cd68e9f143467646ef83220fe41b2469d858e0b2c0588ea28a7314e4254466b80a23ac231bc6330d7d17d636c82108b9b146c51b45398d2a01dc251423f80960a8c11f45178b7a3d5227ec60f0c6d112602d876885431704150823a8773349445f43598b72347217bc06d027e07240d4417383e207cc1ac40919ae2091a02ac05514d602440b9806b15ad05ce57c84fd02e60bdc038840485ef35fc0f8854d03e605e4247857b05ee1074788802909522bbc57383b9077e) (ReplayFast.packedGroup 6 0x35c33285b91c1611cc58f8ed310220ce442c4ab9965607f20a4c1610291187e3148491092e1994644866508fa1242180c55d0ab62602109c301042615ac30f8dc71c9614d230fc1670c3e197c31d863f07b6124459b841b0856125c6ed802112f6039a445c0eb1b9921762ae886a8f4f0fa43d347b380f2368a300c3e90f65165e0758ac68603084c2cb83011c122c2a2cbc213094e0c0610985970602190c63a811311162ee460b885d1bb90c062cb83011571165e20e86630bc2165c6dd8dea8b2f2ae41eb866312f6198430082890b2e376a704c48b0cc2129a701c5650a0138062a584aa9bf701ec2214cfd8aba1c043818cd30f160844090857291db149c29188ec963b2e94221411382262c7255cc61f0cc22ae45c9c48b1617197c59b4ab98c3e126c31d863f0cbe2cdc1ed843915622d342a88ab90cfa2c2a30fc21319fa129a144c5a10512187a42ec85d174209945c94ded879a07ea6f5c3db0d81330e16989dc994f0b9c4e74ab987b62ae25eecb130ffd2cde1ed863b0c7e2d342488b371bca382a585c02509852ae656a86c0950f050c0b6490584b609bc5c842138426241432f83d712f6128431d863f0c862a1c33f867d15aa07bc36a4a8787ae2d324bdc223150d241636282130c8622aa20fccc3083e24122ffcab90bfd10b60b18204842725ec1eb82130c562d3424884970cfe10b2552c3c703f92a1e11382a68bff31145c28c5108d617fa51cc61700a9052625f8148922328e448882db121928e617382d3122d25ee10983db16922d343148ef490bb098c13e8ca690b331145c28c3d08a6259a428c9390a3a22f2419c51d140517fe6288b8518a6305c60285a3150e00c451c454d9112224c16888a08643144c28d897a8427084c67e862b0cca0f5c31586c10cfa19fc2ff832109220f5c20d84a30a9a2a941db82a70446187a190c3d70641084e10988331b520a3a419ccfd0ad620cc2458167163e14d2419c21319fa11142b586630bfe2f740b384a3163e15a429a886f1066333c5548966906727fc1ec81ed0d82259c19188ab057e2c2a2f8c5130a3620ca19cc5130a36296a180c62b0cc9084e67e816b002a003c00b8deb0912013402880530d8a084c19c86b50cc9084e1b883db0916142c074866513261ad419d82f905fa0c041cf861d0a5e1a442f882510222084c2aa886b130e2282109c85110ba084c42c4deb99fa198c2ff8deb15b237926f5ce430021379600a80171bb70f6c482cf030d8122de45b851d120933f663886631be6124242dc5550aa6216a638c6290cc91eb62d587ac971f31c45c9825b171d31c6137826318e1330e0f68550997b05dc54c47f58fca261c3fa4c9781ae00a217fc5c11cfd052617f8148822704740908b82802300440078112954b0f5c5524c338ee21332612c70303f909a66288c1704d2309255ec04915792e7665e8cc308b22e724b3cc55182e301461e825b0d41251e4b3838d06fa251a5d3cc3318a60a5c602486f8a4e21ba5b7c071164f01140524a998aba3ba4107486f8a2621ba192c32515312ae655c8b2704be09dc5c94b27971e09ac6384ab9992e2e8412e8ca69327264c5d381231705264e093812916dd262e22185910985254e0398075164d22ae4368872914733f455c83c0911722ac21c88858a36148c451487391162214439898a911727244c982e3111521b6292886c9183149c28d88c0928b0b6c176894490cb036c103486390ca254c16d886290cb0b4417388648beb15741f485f49baf146c43448e78a4e239a6e6c3ef1e59259e4a4837f12cd173629185cc90e70b3c16988729867305c5c28c33180a3114131845f0b49239e28d88e6928737344a282d11285373616b82e112a5261e2ae83e91dd521be28d88ee90db21b443f82e110dd149617382db05da261a237c525010a12bc2374dcb8ab6138a436c2d105ae21b2442c2d9059e22126e4c1011df937061fc876c9b7f0fa44c14d9f9ac617746cf4b698cf62da23b4c56907ea1da20cac195049a0daa69fcdb11d12082258ac3c106a20b121a3c033068d1b5669f86d50b41028e0358b1501452d2e00f8b4a81bf037c0b2820886c30e6c616430986c20c226dbc0450141007e00f801902252a866788aa10aa11b5636a802302250c260a2867306110d3e1f6834e83ff0f2c2ab81fe9b4b05946d24abf8ace2afa6d7c9c505e229926d5c0791a550c6e1e1831a9b4b038410141a18342087254ec107153a00a26cdc15505991b4e14183c90da5363e3168a929b070ddc18d4d7f9db63c2c0b84d718ad207b467e886119ea2b8231bc3df0c6d356e1ef83c09aab051c2a84d538b861a025bcc0b916f12da61e58b69176934fe010801b02252db6342850f0d5d1bc60a883cb03ce2db418b85410de12db61e5815116da29c233ac675097e0c2269dc373175534de1ef8d298c662d9c67c4d278c562d9c35d431985f60c6233bc4c10ced347e5c68129189d346e1bb83169a1f18ac1534cff87062cac5384b6982b62da267bc16f02a62f32676c3f519d70f442064ce78c521ae2664c3e5146532d60bf81c29853115c2ed8c28993f0f542034c8f9a1607da5a4c629169132362878ea6990f0eb466b46f18e621bc25a7cb4f0e0930361c28400816b0af405a4bc38b822f0a605c24d0589300618183c097ef012c2dd823c9787))) (q (ReplayFast.packedGroup 6 0x20c61e68a0890170e4c37947a396aa1e2a242cc6d04da09c412d8ca088371574779420d82060b220ebc90d09b608340eb809f083610742c9858d0f45075e10684db0b26163420e841b121a2d7c1e98205090a075c3d1c60509110836405820d0eb32434423420d94fe210c3ac84b1041a39343e7420d99c6136c5af8c25083a106c1068ea3090d083653f8843184a107428584a3163e390c253855901d21f7c10647598c96136c3d18ce309b61114612858d083a005c20d8c3118763124744811514a200fc3a887591abe1b8c6fc8bb702562e0c02e82e50115136e782861714fe20c402a84db19e215942994ea38256129a749c3d30bad3a2611d8c028f1f16ac3c7420d8ae21e24669820d0fb129fe6128a7e841b1fb4106883e920b24146014e8381fe1f0270cc3971a05384670c86768b4b0a5c2d24c259c2230926d1c0ff1b4539c605c81329c13382402a47a38b26163420e801d002e106c3d14e098cae2bd2612c847184a045473880e505d6202a612c5930b321924704850b083a106c3e78103094a124c2b285610172036c06e8843107e202c3f187c5079a1554612878a9d032084342883e99d333a43b247a38c0a1e8a73fc3cd053207f273ac55d0fd9039620d80e5092539c620d8b5f1cdb18cc2484b5f88362d7c2494e09890a382266ac7a719aa3c723efc5550aa61f7a6a1cd430801399e29a8c5a9ccb15bc68986768e1735143858abe9cbb155c677c67b19dd39661f08ad08d770f7c31586ba9cab2ed438484d09c9b106c06d84929c971b143158ed48c8318ac320420981b60822715c3cf1c5538ee1ed83369c6b11345c3434f85f60de4342834e9c67106c31980dd093138c61cc80aa9c5b027c0f24e2b85fa0e4c19b4e2185fa0e4c1f883649c33344c2ba4e1188363b82707c7ed01d6205a704c4db106135a61fa8e32974f0fcc6b445ad8b5a2e9a5d7c295175d35ce6b98c2a890b16342c9841d083612126d1c3fb19ad29fe2b08a7e987b15842a844db883a136c22285930b1a1822242c605090930de3828773099d109623585a7006610943a98c3686a70d4c726411780de3882043c117010d30de02b811f08d6022a5ebc05917ad2f962d485fc97af00c40da827301192f3e02d8ac70ea613762d58da289b738246288c4508a230f2264c4c917ca137c62044c989ba136c5f644c589922f3c2628bd6899313242638c36902303744084e099c12311c22a8c3a9c13119c2278c3e9bf716a41388a789bd700fc213485380a6214c7134de588fa37525fdc26b0ba204a432d8bfa9bbb076c053475780da1d5a224c2b3089137460318e389b4700e42124d8b80ba00bc0dd808c9927013c6494ce98e52092a652c129096918663ce86189913385c0464c718bda1a32606c7631c712fee2fe8e2b10f51e866e887a097bb00b4092808a977311146ea4bad8b8e141a540c3d515012e9e14b82308123018413282b101212e4e14b8bac964f01bc5934b65888e16ac21a8001084902462e8809096b32d5c13b826b17f52cde0a98b4f14112c761be8baa9617158c1fa8d4095d70cb45b24ad980da010c7084ad581b61252563c02d04c638b24dbc0311c1d21ee02d826301151e862ed8d8a8f1f00e43d0878e810b26dc466808510f52afe293857495770fd455f4ab982fa0fb454c4a818d8e1af253bc3d50d8e10324d3c5f906fe1aca4b3c3d10bad24361ea86c515a118563108614916f0f0c60646638ab6144c2b8465f80ea3ca205acb1d094d009605a83d9004a197c3318aea8cbf02d41ec802518e2197c57544e78abe139a453c0311501216613288a68feb07b453b45b78b6e227a33bc3cb1e1904260848b58860f0c1c33b469d8c8a2b6230fc3bf00aa185c1d982aa8c1b00c460140ed9e1e03b2163c2c70d3917fe2b28ee2855b05dc4d3421380e60ab20b6c41319d1035e6e3816c816b084c757821301ae02d2250c3c7157102d62508213016a1b1409a810301d200941b888e7118215741f4821119a61d1420083c7078a22dc16b890c8943084c05a86c5026a03f408180250c5212842ff86611e52187c42c8df3174d17fe25080e90ad6192c18586650c7e18ec24f86971aba17fc29d84890836376c3ed85550fe912861ed832d1699107e138825b19490a6e14d832482db122429d40d7820204d2012c0251d5e084a012c2130c1a197c330863f0c760f6c01281350942107c1128bdc804b183432f83db0c7618fc05a821312ce03f407b81370922035c20d8ddb159600940b68aba94df13cc6fd48a387ce0f944fa460d8426183409b86290cca124406b83588c1b187c05a82131146198c35a860c914704dc25380fd020619946f585b701ae128c2b2886f1e5208ec42c41a383463c222f8c3cd03f902d62f88661016a259c24f8b9287fb1c0c55240b58be2259c250821301ee03f4080863b0c7e197c537839903b20e5409b83db016a25ec57383bb077e0a6c56a833a816b197c1ed864307fa1a5c31d863f0cc202d46f28491169a106c78188a31bee1ffa55ec0dd0f2129be2f889670d2e1984589863b0c7e197c1ed8491169a106c3ff8f0292cf04d410945f187b6084c30f8137026a02c407e8ac705fa0e540f281e3167a065c3148491169a199420d85b91c1629bc55e844508e608942f88966958f084c09a8103026e187c314849101ba) (q (ReplayFast.packedGroup 6 0x18643ae46358c1e18d43a846a98d5230aa013c7e3004e2ea458e8bd8958f11f42418c39171616ac019805d147304a479c413987c21b02003c0330272001c1dc86dd0119263e0228c7292f709c4586461f83e2032430f48138cee344c58544db87ee3c3c26d4807931e087226dc3f7050a0b1412683df09b603240f88c0089b70f7c1fb82850c3e34cc26d47fd870a18120d9c3c70e8a1d1c66987030aee06cc0fd47fb8c522b52113c3ed044d1a661e1869883f3155c0fc47f982b639723f9c05b158d1fbe02d8b7a8eaf010c3ab45e59aa617923f6c4830fd91f962288dd08e2f0fdc58a42ad83de2b82120c241055910b61ec842c8513267414442cb87f60b2a139c2730e2d1e0e1f887828f87154c4de4649850a363a302cd430ae1166e181818b1b4d16561ef86331d39039e4038b57100e18ac073458f806e1f0c11840e78b1e209c0738b590ffa0ba43f740e7844608940738d5c8b1f16542c782250446166c3ff86050c92100c242464992f600522cdc2250446166c60e825b1821166e74c859b0b2a19241128c1d18ce0acc3f947db86e60bec18d46d98aba335425886d88c830f7c32046818a5635322cfc5631a8111860808db4880b0a5423042298aba3512113c185165104c61e38bdc804315742aa840109421d1405c8cd3042203a4098401b8a3a2aea00ac01507e6201c40982cf0ffd005600a8227003608a41ea8d53078201540108617101e167c3408407080a0e640534405803605e409580550c2e124423a84048d03006c0bc80b903de08941118f190fb61f943fc87fb0fde157428d85570ae2344c2f8459f844e08a41ea83c100aa185c360858f0b3e1a02073c5950b1e1812010c015003600840f680e702f125ee113822907a225ec51c83c096b318cc5abc3df12f509765ac8b57183209746034d718abe05fc6124d6b8972133a67fc3cb19fd354e0f6822704520f841e04d238aca10e42524a7787ea29da670c18506f21a141f68ce09653143c5944a939bfe083a19bc2fd072a0cda30ac63315250a36146861499fb05fc28a8a9898df04046374cf58a362aea678c53b18b5338e28a857090e30f4c1038871040933662ad8aba89a319ec2684b0b8a2a1f12438cb0b163a21c266ac55d0b2d32861fa8d70992f10e47014c6d9c7e134226dc2851a460b1467d84db05492cde290838f166d31761ff87609853334c2bb4c2587d22d465a8820e98170f1c1c78bdd965628225e0c55702b639525dbc45f0fc510de018812908a610da5d8c09d012e00a25bdc2631a112cf6019845f00b63ce258ec0b10092005a231c4631ba51afe66b83ad040d17962b183e1040a081c7858e151a8202c400b41758bca1afc308817495b700ec68c8d25150637aa38fc0570e3d2b2e43b8d811cf1179e30885e70b41021e02b802d010d2b166268bbb023e2e2a55dc5530ae12ade21580e109252ace2298e76802f005c66c4a9d802e2aea216c01708590a2600b8288951f005c6ed4a7f802e2b2a0b1c01702c5263e00b898e94a7005c54e49c3802e270a4ecc01713b126de00b8ab6933b005c5474967802e2b6a463c0171589041e00b8106820b005c08240f1802e03c2163c017058d231600b8f548a2f005c28b47c7802e1f1a3fbc0170fed18f600b863c8337005c0cd461d802e1872423c0171e05210e00b8de68193005c06440ed802e03b2109c01704250a1e00b8286907f005c6c24175802e05d22d0c0170b4100a600b80289077117c52842498ba2016c13980311076092441f8381011920fe2d48a530db920ee02d85a904e600c439187271a4a1b84119838b011920ae08f8d6c9043013c5de481d9e3e2f0240bc12101dd202e0e08c288fdb01bc71147e383d61d4c5ee47df80b626da3ecc12914d91f3e08c868c8eb3050c67a83ad04091b561f483c70aaa33f40fe4699870633520fcc15303f119ae24b866b0925042e00b83f7050a0bf4383810b03e6187c59e802912a6302a346c271052a35aa065c0170196325a069c01701a638a2333c667118e0e14462466787160e3c4ce459d891e354c36044db802e17047aa4173802e05cc0bc40038d32000c6b644a793ca1474469441d883a2e1c1318c18883b09f41328b7a803b0e545fa401789b6005c00e87ed14fe210c612841d1076154c2ce883f0a1a261c07484a68b3b309458f45998e9a0f1c58e45938d9218da00bc017105516362588574868f2ec43c541d787860e0c20040e58ace368a013c273068d005e00b8e3303ad005e3e7801701ca075a00bc01714fe1f7c421401794fe210c00e8e75102e199c00b81d70b32164c2c6859d0fb2211c3f687e30a4e12c455c8e65104220741c98d030daa383c3468bba803b309420e8e42802f164c2cc89670b3a163400b86d50d06205c612841d004e00743ec87590956159474081a500470fc44054017902e1f644b380170d060fd40f7875900463a042b38cf080470e4c6984017804e007400b80231b851d6653f88430eb212c440e87e30a4e38424b3cc2503ae2d7c14283f30cce0f442c9858d003a101c3ac86051bea38241a9481783ae309440b896716bd205e40b866705be211a4b3c1d7184a164c4b383f3050a3864559496783ae164c00e89671a591a366128593083a1674773868c96bf0fcc62e466783ae309431586c50ccd2d56381878b157d) (ReplayFast.packedGroup 6 0xd64607827704be2e2c08b8c1a86b3171c649427584ea03066ea8c0e80ef091c626403b84f61752001c03b181e171c0018d6700ee317c0018c590076303c060840f02410c466c68c1a8183030462f41218d4631a2001c03b181e000c5dd807717b22e2c0178121062231045dc8b8b1836016c62f827d189a04a404586db0e42112405a43119716048460d807718be2f6401784590fce3132090c0031776048415942b58d4a06f663586b518d1048603b8c5f04fa2f64017803b181e2bfc626846b0252299c090403b80062eec03b8c5f17b200ec0de831118c60ad43cb8d250d26123c5d442b598be0d645c58c5f04e20bd424f82b486232e2c01b8c1b18be09c401d86570b5a34943cb82f517ca172c15942f588d631320decc5f0b5206f438c8d250f3e1e5c17a8c630cae0a5c1888359988237ec626431198c6127c30d8c6485eb09c42d485bf189a29e42838c40837b09c432e400380ee317c0018c0f0b5209c40de82f5171611d46208c4d0fca373c53c42f5837a11140018c0f00ee317c02b811d14f60c4427d42b598ca172c3288be4837b000c6078037183601dc62f8bd9007606f415782b518ca0bd46318d7b17160474188c07718be000c607827117b200ec2d6871d0dc2195c01b8c1b0e3e29cc536846d17da310443c8c5885eb000c607807718be09c42d4848f0e462ea20dec1bd171604741288c63091e2ea43e782b78cb63132128c2710cae16b414b872a837b00dc60d8271008e06f45d4848f18c6195c2d682970e321cb417a81151b2906f613885a90e45000e03b8c5f17b2000c0008035005e2ea45c581bd0b8e014c0748aff00de214c27086cb1882318c2f48c6509fa0adc3d484451819000e2e3805301d201dc62f8aff00062e2c128806f10a61b2c62085e900c6319415b84451c720c9c3af8ba90f4a138427e8c62856f2c9c408813284a3000c5c5807718be06f660d88770e4e1d8c5d68c410fca3132001c5c700a601dc62f8bd9023a09f404381bb035e30ac5f68003183621dc39386e11e9621ea001c3571a2e01e41288df518820abc2e484590005021e13e8aff1596306c04381219c4e3102060c6a918b1021e6ea844504fa39e436d8d5f00ae38e203bcbd900ee2eec0908c41010e306c01b84e9181d021e5e38b8b023a015c1ac84e9009a303c5d4826f052a02bc04380ef055e31d2043c0af005e1bac37686e51a4a1b7c060822f02a2021a090cc4d00ee2eec03185b917b2048415b85dd0c1210bc57f8445090211f45c58c59005e1dac0de8c1b01121b7436d8d251abe10d42198581099201e46f08dbd1856303c1368bfe856f01dc15b424788a620aa03bcbd9048e01cc035807700ea2fb45c58c41183600dc607802f04c62f2c3034247848e303c18886079bca31622eacddd18550c461238c0f09d20c4462044e988e63752188c247181e0c445c58aff1b7a306c1318bd9037a00bc02d84571bb10c462408dd4848f313401b8c1b048e320462c4247806e306c123831109d22e2c02380a489d309bc094846910e90c465ec803b088a12042398b8b188209bc0948a6705671a5c63242478206197a030c6a518d100de01b8c41048e2e2c0308c39178e317c626865b06222eec24f8c65056613a408a812b0d1a2ea2274c0611872091c5c580371882011c3f14311848e2e2c01b8c4100c230e45e38c5f189a196c12d82b110ee1f3c090872517521cb424782f5052e318a030cc4d00c22eec01b8c41016a01845dd8247171600dc620825b0baa194c1888b2d17520104095897718be11ec56a431180c22eec01b8c41048e2e2c57f845d08b6317c62c8e6b09d2127205ac49f18c901860308121189901861238b8b117e2ea40208061056200dc620807104b6313442c8c5f0bc211ec05a860706221c5438c86e90e5a205c17a80ad0c96196463180e70b6a32542f383070051181e01b8c41048e2e2c23d85e1052e181c63140b5806e31041238b8b08f601c42f080e9016922fe2d9825b0e470a5408c80af0b1d091e1238c390b66096c62681291679091e02d80371882096c1238c5f0e46342443b8c650fbf127c5dd472380621c8c692865d8d2616b427dcba9091e318a123c03100b6096c27d865d17760ac438f86dd0db6349439085ad048e318c2c0848f18122ea232ec0371882127c62687df18c913ee01b8c4108e616e42f0805b04b613ec5dd849f189a319409484691a12316439388bf14de1b845ec8a7317d913ee27d8c5908d2313227dc11d006e310423985b90bc200c412d88bf14de2f645f68a73035e1b7427d8d2518ca37bc2d6865d18c51d4622f8c4c806f00dc3a88b8b08a631323a8c0370ea230e4570c44718991d4601b84451cd21d4201bcae1006e2e2a570cc4d00621f9e094876a8ea3317c2d487510fce2e2c0188a2b97f631323f3c751006f00dc626475198be1144626403784b600dc6a78c5e8d431f9c53c403784b6396c5dd806b006e2ea43e8812b0ea229445158c38806f096c3508c65165a30e42408bbf006e17742d68d3918c631a432e8c9492f7196c4bd4ad58e362b5403680a495ab310412d8ad5067a31644dac505099226d256acbed04b635ca3f1c07108ea02923efc1290fbe1e6e6c087ee8c6b19442e5812908d6299c3cd8c4100b2345c5f646198d4a30aa307c60f0c9e172c2d3863516ca))))) (q (q (q (ReplayFast.packedGroup 6 0x9c00b8c4108f639cc076401797da017c0018c3915fe2f8460785b30bc62b9419f806f000e2f64217844700c231642418ddd002e029a030c4c902d9005e57f8be1181e001c5ec85e31856077c00b84831b7631a2013c041000630e457f8be1181e178c572806f000e2f646f08c2b1cf63104223806103a2009a030c041000630e40538483004f31641368bc4802f000c61c844704da0c52003c5e3044a2bfc00384d7002e2e2c3f6806f15ca010c7358c591e520fdc264813f03921d5c1ae802904260a2c1e080b70402351a00bcc4d000630e457f807f0066117c00b8bed00b2009c6078c9b10423894615807518d206d456285af00c60222013c26f189a005c5f68027185601640018c3908be00cc2f18aff176e2ea4024806117761a5c32f8aa9057231941a9812914ce08046bb8c4105221a7c6d44061800630e422f8033023e01840454027800630e422f806117ad005e62685e3044a000c61c8aff027e378403c8ac3185620841578279181e005c6208db918b207040138bbb163a087c5d44027800630e422f803300ae047c5db808d17521b6c02486e91c3e00a200bcaff00f220846078de1185609e409f80031872313422f803300fe0894217805d176e009c5d48bbb158a012400b808b090e1b740e683b8800f000c61c80071936303c6f08bed010e2e2c08b844508f6310403384330eba34645284087989a000c61c80071936303c2d9803f1bc22fb402c845f04de28e2031c8eb0db9005e626811f01d2000c61c845f00fe021a003c003187230ac00b8b8b000e018c6268ac508be09e4043c13510e9018e0038017171630ac32f8279189a00b60018c3908be04a45a34007802e2e2c6158225000630e457f8445005a310423b807d1c2631646268821067e09e40e08c0f00c62cb40948ba908c62c7402486db17da078c37a8059000e061a031c00318722e2c6268ac508c6018636e8d19107500b600b8b8b00ba30ac57f8279005a01d434b882118ca303c2e98437189900b66158017171609e42228b8b00ba000c61c8033158a385c0454017844a01bc0218f29055e005c56c813f0eae111423d8029022a03d462080ad1776018c7038432802f01bc79482af0bc62b941fb8aff17c2303c0218c2b044a000c61c8bed17ea0da41818029015a005c222847b189a3104033802d177602c45d4826d165900b6219875f0dda205a00bc043044a01bc2f18ae5060600a41dd8f2907ee2bfc6ca88431d65000e00b8b8b00c2317c0018df11835000e016800300c2317c6ef8c59002e2e2c2408ad9099214145f68037181e326c6158261048101860308c0f002e2e2c0608c4d08fe3164222802d1882173c00180870f2a357c31c87e517da2eec01b8c1b044a2c744bd8ba8810f01846078c4d005a37ec6204061800601847128c6880c3030400b8b8b08fe0d62016c01717162f1c23a80c118bd005e0308c5f010e303c00b84e91881005e001806118be021c6078c9b18562bfc028812317da31fc60d826700b608846ef8c590382088c0a58afd1602105422b811d17762c7400b8ba9015a00b472b86cf10163a1436e86db09b21b943908de306860d0409e8c4d024a030c06283cd05060eaa08ec087181e018462f8aff000601440918bed18fe306c6ef8c5908ae326c615826703822b3408e8e5f0e4d048e001806118be377c62c8087181e326c61581c100fe05dc0f181230a0a132413c88ca8247000c0308c5f1bbe021c6078c9b18b230ac2398d6f020b1a9c63440878006018462f85b900a2021c68e8c40810f09bc001806118be377c62c845700ba10bc018808717da13240db8c88810f00dc60d82250006018462f8ddf18b2115c02e803100fe014409f8de100f230ac01488a7015a1b7436d86df0dca34943748741189a021c5dd8ac5048e03bc25a858105aa08c2043c225163a2ea45b88c9c80c3018460d810518820304222807f000610a46268087181e048c649807500f230ac5dd8ac517da1f943ad8e6e810f018460d81051882196c3ec40618182018436f8741088a313432d8ca480c3018403bc037181d0186030826b0182111400185c706561fcc5d48a89189a06b473b406181821114615800300ee2ea4030802d018211140828c4100ba29ec607812300ea01e45dd8bed036a021a03bc0c1088a000c1248077020b01f408242499856018660d8249181e38940304077988230ac03b812300f2097a03bcc411856094463285cf04fe303c018869700ee2eea091c27d020a31042e782250182111400185c7192630ac12c8ba9005a048c6b642599882096412fcbed036a09f42e780c1088a123c6268c630f722aca12cc00300a204fc014825918b2073413b425980fe03042f9850b0915094613e805d189a20b46ab85a309f504160608c4d04a2319432785cb08e231642f7844504fa04a4082808f0d461b846348c6b0f3217f435a85a318c50416112800300a207040db8c2b17da04fc4ca83570052096469681051e0d0946060847118b20484626800315fe170c128825f18c509460948e2518ea303c157803104a1097e462849b0cd903060018d6f18d21a94060825f185509de3fa8d4684bf09dc5c582f5006e306c112825f000635bc63480511c163ac44d985870b1219ec547899e86b31a8c62c42778006045c13ac0371835097e00182751856) (q (ReplayFast.packedGroup 6 0x306c2e8804f000630e42d386570bfa02443cb8795177634643e88c41189a354400087bb0169009e0278007000a317c0018c3915fe01bc01c85c90b9e310423c8c59004e00ec63185a5181e1b2c2e281208077001462f80070072173c620847918b2001462f86a3037900e60028c5f056e00e402780031872001462f85a712d100e60028c5f000630e401c803d007e2ea45ec8c0f1c4a13846348c6300761862027c05b009e2e2a02dc00504fa317a027c00518be013c02d8c6300c6306c037806118ca001462f8aff09c2170402282ff175208f436582a1053a09ec2f78c2b18820c7c1a98327153e0afc5dd4063800a099462f4061800a317c57f827d04ca09c413d8b8b1836303c61580450542095a02dc00518be000c61c827d04ca09c413d8b8b1836303c615803b175217ac3c782b3177500ee2078c69000e001462f8aff053e095c632803b188211e41ac403b989a001462f80030c1e30e2016c1bb17b1001e0038b8b000630e40028c5f006600b468c8ade805b1e5c36e80031872001c5c58033000a317c2d3827d1c5e1c7c6328bbb093e016c6204007800630e40028c5f0b4e00b4620803b000e1e5c02dca791899001e0018c3900b6001c60d806f1c462f6401d800518be169c3ce8d191a4a1fa463480611856076c20788c915b6303a030c06f000630e40028c5f0b4e2bfc6a58c0f18d601142e2823b0d960a442f48c650d6a194430d8c6280b73164013803b000a317c01689b517e21aa201dc00518be00ec027c271181d00ee0168007183601bc0028c5f0006011413d803b185631642078bf1022e13242628505149500b60038c1b00de001462f802d009e09c401d8045181d013e0038c1b101a00b42798e1318ea013c6078045164e263c08184db003a08da027c02d000e306c0378e2317b231d4709880d09e6013c5d480411bba30ac5fa8c90809f000c5968c38805b316401380071836203426b8add00de08940018c39000a317c2d38aff1c2631d419f83f7014e02940cb801d02062fb42818bbb00be12fc0b6802917b2210c0844027800a317c0018c390082010c0228ba917b2303c2638404800f001462f8265000e31046268017800a317c0018c390b4e1a82003c037181e001462f85d1000630e40138bbb093e31940038651002d009e0018c39000a317c42c8c4c802f2ea432a8c4c800f001462f800318722dbc0958c4d10b22eea002c005183601dc00b80071716000c61c85bb008a0634620802718b2120c0278bd9005a076c20780a70c1231a403585dd0fd22eec1948c64805b001c5c5802718b22fe45f68483002e00140168c1a809f001c5c5802718b22fe45f68483002e001460d8c9b005b30ac1b5834504c22692013c02d17b2326c013402d800e2e2c0c68c41002e001460d8003187236343ae8d190845009e6158e250209005e0018c39002e316422d8c4c802f001460d8077000630e42dd8c8515c23102003c00318721d440028c1b04c6000c61c80051836005c0038bd9004e016c40e85ab0059001e0038c2b000a306c64d8076805b177c6314027800a306c1318c65002e001c61580051836016c0138c0f19362f643cd8e36802f001460d8077002e2fb40038c2b000a306c02d8003187200cc64d8bd9035e098c04686dd0db6346439087e90fde31a46328aeb0bbe2ea45e78c62802f31640028c1b1b72310400b8027181e16ec13187ef18ca17742ef860918c62b1c626401798b236e462080051aca306a003c0051836016c0018c390066099c00b80070e4e1b843b18a85011a31640da8bed1b7200b2003c0051836000c61c803300c22eec003824517d9001e0028c1b00b6099c0018c390066018403f800718822b1404586db0dd231345dd8027181e36e403d8c59009e2f6440e85810f0d013e11180051836013c09f8029015a0ac440b4061800e31040028c1b093e1fbc6324007804e303c11180051836099c02d8003187200cc3c089f31bc62fb4157833f00c21d943718007011a022c5ec81ad022a013c09f8063020e2d2a031c07f158901860028310805b36346204027800a09d200bc0030ea230e2003c44d1b15001600b80051716000c61c800717b200f457f8c4d08be01840138c2b04e6303c13c806300ea1a5c32f8bbd18ca00b40258a67026e3104424847703c9018e626800500c2009c6158b8b04f2001c5ec80031872117c1398c0f0b76005c57f8bbb026a015c43a884903ca077423b8c7f1882227c025864b06da2ea2030cc4d02522e2a013c005171637845f68059000630e422f8017000e2f6401e80890dba34643f48c690b6e009c5d48aeb1076303a013c003187207ac26e8c0f18c618ac11c4017800a2e2c0038bd9037606bc6158de117d900160018c39000e2f6401e8aff17c2303c00b800517762ea4626811b000630e405785b3052a3cf4099858f0dce09b43aa8c2b03d60cf422d8c58800b005c5d48aff17c2303c0378f290bc62b940038bd90d2e31946268295000630e401e81270ca600146208e6b08f6387408181ad032e2fb409d802718b236ec0ed8c691856132c136815c804f116c7064017800630e457f8be1181e16cc0378f290bc62b941fb833f000e2f6402080170d2e0ae409582c70e3636540508c41088a120c0c58c5917da019c0304017977601040378f290bc62b941fb8007189a) (ReplayFast.packedGroup 6 0x1fc441e826b03de016c112855503ce106420a84170a2600dc2598cdf1dfe2bb42a5849c80170924004805b044a1fac3eb883902a608e43b8878b0ed215d43e684b103810026004805b044a15541d48251048d0026128821f044a016c2aa819b082610541238a9915e62ba457684f108e214ec26b8b01082a2bb40058009035a097c12b818684bf105457685850b061bec3d7868704af0cfc1a58e1315c50926124822484a3095c112421f843e08c61128251105208c441e421f844a157402d855504a2091c1d48a9902ee15c43c487790832105441e821f1b961a0c41c881f04be008c40d426b844a156c41e4267865a33320f1c22500b614740f1426181720a3a12fc05b083207aa12cc0f919ad016e02d8224842f07b42b28d23156e154407b80fd097e00a20e3c56703da348c2a88ab7097e019a063c3f50ace031c6b440e187c2085c77781c70405033e06780e100510926293824880b720e428d805a84af146c41c42518a26146c41a42498a361f4a11cc4130832154c267421780a235bc7588138838f123c09c405b8336210402d85531071016e0e387e10832105c02d81c90fd607a42ae84b303da105457984ed15d907262b38d6907ea341c76d80c7820a350202dc829038e1f84063805b071e072202dc4130832105411c85590aba1fac0b3825100b61f5c42287cd042e19e441c84cd0eea1d9c237882f05b6286440a40c7838e1f8412482390a8a151c2ae881b0fd609440638844842f04e431582e71011031e1e183e11db63c0410d814b103e20544518bab05f61d143a3873b0e5e1b4c1408317101208ac687405b8202085c35f8f0b018e016a128c2f3004e1f32124c3851035071e0e3883c848f106420b81e90aba12ca07cc0f901e600a203cc3f500f1087e20c8415043d091676d8d071e160912118c8390ab6104c20c855319ea08c411c878b0d3630ca122c0cf011d090607c8ef88473106420b857104721e241d283a30a9108f633c8cf88473106420b8605074e0ea425941c79072071c3f04231883210546e58d1519b1071e209841907c208942ad8553038e1dc46b04225833621020c5c7710315084e0a58e2a83373b240cd41f78d8e15f20cdc19b105107260b387d6833735340e48845033607dc2bc82018c52084c24b41f7839236b442241c9840217dc32582250336104c20c8415082e07dc6a688390a161f8429b81e7078e155c41e80371d361fac2af81c90e7e152439e874b0ede1dec78e84cd0d36138a0e4c413082a072201bc037107907de11287e11a9a142c41c852d03ed08960cd8225040217dc32581ed0826332c2b08d4d0aa23b746838edb1e16050c0678029046214dc26181d90b16164433686711c16180c6558cb90d3632ea118c64b07fe17fc08782f31121089642282238d86396210fc18515221044272421389221ae40268cdc8403066c417408f82be023a0fbc1e30fad07265748aed1bde2bda0e3cebb0409066e0cd87eb1b26142c29881c9038e1f5a0f5c67b1781071e0e3883903c7104c20c81cd8aae054c61b8a8a839314ac0cd87eb0fc220f42f283f9006f207c3488036838f20a453b819b0fd507064868844837b027c097419b9a9a14c43eb852b0a1606f43b8883d0abe066c3bf87130f4e20e42098829150219e40c58b45029622943f041bd8a5606f42af883c837b1dec285883d0337106420a817f09c9020e0418387038d06361e78d888317134c29f84d482f70bf4723833a82eb0bf471d416d8786054459581f68073188401c416386fa0e041bc88de82bb307c613844b184104fe06d828e827b15d42b9855d0a3625f2094c56900ce04960f687590aa1048e1e98ca082430ff43c5411f8ac2128a08ec06919d2363208dc4b11de1045e0958b22821709c41194015802a187a083c015100d041600a8b1c81eb00545d840ed802a179a073c01502e9035e00a887081a7005408540cb802a034a064c0150195031600a8a9c8187005421640c1802a0a2205ac015151d02b600a8aa0812300540b1408f802a294a046c0151385022600a89d8810f00544db407b802a267203cc01512cd01de00a82ac80df00544634067802a041a031c0150fed018600a863c80b700540cd4059802a187202bc015108d013e00a80c8807b00543e3403b802a1e1201cc0150b4100a60148015802a1ffc07382e1104d00565ac8014806f1a14000402d87b22192013c0db0ad2040435f40178a363cb2003c38917c500162988d4c8007017c05786d08003000c61c800518be000422e8c4c8003013c0008b8b000630e401980270f321b8438f8bbb0f2e346400b8c1b044a001c0028c5f0b4e3134244812902f6127c045808f1752319402c863517da30ac58e802c804f001462f82b7006e318c0138c59002e306c027800518be000c61c8e2f18ca00045c580330b4e2bfc2fe85cf18823134094803901161b7436f8d190e82126c25b856b01ae0ad461581d917b21fa4634866d0a2d00e602b87de806f013c0028c5f000630e47178c6500022e2c2d386570bfa173c6208c4d084a1f7a013c00500060004003850b0919005e0018c3900022e2c019800518be169c5154001989a00046318027183600dc60780450446001462f85d1009e000c61c865b0caa005c42c8ba918822eec09580b1047e0a8c038842d1b5100060028c5f004e))) (q (ReplayFast.packedGroup 6 0xd04037853b083a096e6cf8b1e80df305c212826304b6182c5c2806f18090c0e6ae806f9b6e01ac691401180760044754806e822734cc553839c80df004401d83d1060633b4089806b163201bc5908e311785044e69181128607004468f42a58c561aec5758ccc84ff18442ee836280df35242174011807600440378ecf0491038e127836a80df00ec00883f3050a0f442b58d03043618cc68680e3054a0f04117830300de1c5a117c3f30c660a141528a9b07a20f041178419087209fa152c6331a1a038c1e88285054e1a741f981f102e60b1c0378647174e02d4765422f87822a6c117429192a20bc44c2427f8aca0a440878d2b0a1219cc682827f16bd08be29d822e852315946cc8ba70c8e36ac6fe850884ff34ac59f8508845f159420884190ce60c24347843f0a0102866db8d5c810315942828501063e0d7c2f6854f165d004601d86c5089a0e8c01d8081002201ac21c856507a21fc404e852f1af21a5459084a3054a3aac51b83991a0214141da875715a50046226808100d600ec1e88117014236dc008804305520a9422183bb0d6a0cea040c44d087a00ec1d18445087203a44c980b1018a020420e822f08fa39b2117c99315ae10b413f85b91c09031621c852f0916112456b40819326135c04084b11332233466580e30a4e242406285551b9a253a040c99305222bbc61d8b83182a017421985d90f421d7416f833f1a4a23341c080811846100c1ce829b061608ba21ec565087908be1178c02889b348c1d144498b72358c58f43a38c660e8a221c3f50fe23c041ce8406887b31d434b84a28227044c2b28ba3008235640524437962e1fc4054436b8d160daa217c695054910b66b48993016203140268ad6850f12fc1438418884b31441328c1688473ac4249427f8d2a01cc13f44118aca10441e044198cea0f02208c67509fe140c2208d2a823314bc64b40c1851228a2051c2fb02a2360a041c1550a3a020c2b7403b8c6e028c01d87610c4e33e433e80c081a3146c52040a380761d8401280a3029218ac1478cf90922038c06880f519b9028e3b081190076239c20880a288270db4037435980d636da08cc359023200ec31b84118c5a009467c8dc50921046608c803b19f219f433f80c18aca030403d843f094504662b581190d920ff61a18c5a81472bc467c867f0cfa159402d802500f60ad458f80a2823300ec1eb83fd0aaa0464208841306b218b45f980b915f6034c20b89470941105e1f2896c882b150c67a441388220ff42aa8119128910461ac8a8d05da0b6c4cd44058962297a1fecccb05da242a1dcc51b0c090ea650f8a0911c10e9e2aa8118874b15542a9892a867b290450b8bb5126100ee1ac85650c5a0dec1d28439163e348c321863b0c7e0f7c1478cf909221a542ce803b00e60cf21d2c3590c5a0e8e14a8cf919ba12421bdc05b06b10dce1b9837b089638d21bdcc3f08ca2e021b9cc2f186a11645bf436d83e22d4a1b4c761189d0d7652082db14050d662b5859286a70fa445b416386a6058c1c7838511b90d4e0b188e30716283a1a2c3730c090d0e28d88ae8683146c293884c867b12f4284432986f60e0c5084327893a142218fce011c050c5e0cb801c862b0f0c69d43118f261d3445b42ff8c5633ea14ec2ed119d072e28d852711e105062888b330271037e1c1851d0c09033670c8ecf1a060fcc06f828503da3b6c6838d5b02be072c0ec8141019a00a413fc4410a0909f63c683890bf23a2a112c0eb05620f5413e862b0d76089467d840915d61902112c225116109f607582b11d5209f445840eb84fe0ac436380eb0d8a0a72075c2b105fe03ac6678249850a34da075c2ff050a0ac468183f30d8a0bd41ea88b101d618cc57340eb850a09240f780eb07810bfe15888b10d8a09f2124c301127a15543198cfb01720bfc124857285ff15543c5870303fa0f2c51040eb99f219bc0a2821c802f0fbc075801684ff0ac445886c504fd0bd615882f51c962d8c45889e905a6281a17acccb04fe22c200cc019001e05c2041cd3d010501de2b48c8b00ed0afe28f867b0d6504a62b082451b263b6c7858125025205c215cc3fb0bc90ade00c8442856b19b404442b390de399a123c629027239641f081ed092e15a4248866d0b8601ec2ce82471c850ac652288b105da2702156ccf514b1023e76d8165011e341a151c51b13c100360c386f90019066e290819a8353051c0d442a196aa3bda14fc67b02aa29f214ecdaf11610a56071879085130bec1bc8b6884ff09fc4c682eb137d09fe17882e313cd08961128a0684fb09f44cb82f1140909f616f82d9137d09de1e581fc81bf0f7406f42758bf20e24359427387de03ac796851b14b109ae6098e8d184d097e2cb8de91ded0026214849080070024001400d8012003212bc0090d9909462488551084235aa0b5c421099904a62b1816b010e14dc094843d094909262588a62848f141c012423987ce33fa118c6310001089616c89c0824f0dec55141198daa046409385f4843f147450041e38a4e2ae20e0c5f9063a0e24768408f819a023a0cdc15509a1064e1c7860480b718ac2b481ef19f20a3c248866d0b86038c03d80c11c1610ec721400b850a1852004c009001620a441c823103c61f5c6e481930f9a0b6c40a400980121faa01bc5990f25002e00580090fd6) (q (ReplayFast.packedGroup 6 0x128426d8ca707fe15ac16744db85b61286250889a89b30b7445a44b58a260ac2250c4b51996091c25044b587fe15ac12982cf09430ffc05042538ad207bc02d8252892b18cc26a44558d920a2a167c63300b6135215fc5230a36293a129c3db15a20a3c5a68025056a01046d442438aaa09062a989388267036c099420d99c21ce45b6412f9d6612d409741df973e2e7422a8b96812b026c04a802881e72af4079401589b61c1c07d8014832f077c0ee809f0a6505ae75b82be81e703cc4f6413188421242079c0f309b2243452e8a47071e05ac66481311dba24fa0b5c4d9059e0f6c52e80f3169a19e40b58edd1e0224fc530883102a6155c587416b89b2243452380f3071e29746df8131041a24fa079c0f313d9038e1ed8b4d0cfa19fc314806101c60a3405a40f389b20b3c1ed890d148e23d40b580f3042a0394120416b859e136452e8167127e155c4868a471b7e05ac519837d04c212820b5c2cf07b613643148a5d02ce24fc4868a47169a19e417e839502d629840a48197051e032475a824082d736fc4c1850f097605ac1c689c484830b44505416b8aae128430080b90e8e12543b8816a83a71b14718419184860dfc63782531946074c65440f385fa3bfc0c88241072a03cc0b084e396ba0772106c2d109b20b3c50580910c860832167c9ed14460b3c49f8a5d09c6271226fc565097f0db406442cf89b20f8425f86c51d22282c16789c4897f12fc52344d989be2992118c1030aca13620d4c3fb01fe07bc2b4821d046206a2271c67b02b62ed4685831c89bf27b417289c489bb085c10444d9974a06762a884bd0119042626a803b820215a4254803b0949041e07f87c10ad20874254819d033212940648e630212124c215810689ab0f6c59242318aa213e425241a98ad206a210ac691046228ca0d4c1ef020208542a881a91c79056609d81590005134e1278e1a899b03a4265c56506da13262b28ba5094a00ec22083c0801b053c00643c18192125a10bc0db042e19aa15dc3c105760dba263c62f016913161f08d3e897f27b417089c4896b03f401443358d6a0cd20ffc1ff0e121fe20b4c53303bd05860b08169005112ce25d850f03d5127e35984df0d59126e27784c2891b0b6c4274007800e199a237c37708de29c2243c47b0a7e2ae2242c1a7179111ee1f686850f7d11de3c587031cfd11ce1fc8a3488df05445a743298ab6338a050c0a111210ace1f381d6851715ac15941b9865211245d581b882f70a2c0bd446393360b444c8445b85e6271a226c2a503ad11261e283c313a5110e44482e110f910f64ab82e112a1032e07f80ca886f0b84485443393d20b844e0442f95f6034a216c2e3136101de1fc8076884b1b2473340779e1601dc76d441f8d0a26aa20cc94105d6245220bc515196904b667288a481970fe410a82410332032c3de812d0086080a208cbe9030205fc4b643af81fa0eba201c9fd12ea0ff61f78cfc836312b42ba412787d2049a08cc3c70aaa15741f481190ae218140d88a9887a31e8c2ba43b5878a0f0c44041118ace044421f84aa875f025409a43a985ca233a0dfc88905ca21f20dcc2e713a905ee1fb8d88812f217c1738914812307b41f083f705fa0f041458d75049e093405a8057012e0244312817a82330f1c0df81191e3a1c040dc8c28837f331c1e38119037e3c721d1c39f128e30b2165c667070e2f8a160cd130595079e0f382c101790e7629388da870315ac678436b91ee147452f43639126283417589ce86bf0b54444434792ae0b4e16a898483670b4c16f89ee836306c41a3416d870605b208cc55503650286050811881db0b6c07640a1822a028201dc4ef0075028e1e580a286a3143466c411d8bb60472085c5a9021506361f8818c86930fa420b42ff87be0bfa112c01104490c7e23a8e60822f01ac08b430987d22a4a069c3d701a50b2e2aa856e85570f7c31586c0854b0f9c1f4895c850f344c00d41938a4e064a134c555078e181212dc2dd1309095616b88ce84930b7447b422f8aba1c2a0edc6ff0f1a15d20e7ca710751057605c81f8809f013c099411981da27ec17589c881db0b7c16989da819b330c4fe40a185e6221c17389cc812f0244101406f8aca3a5201dcda101d9004601d806f01423864050806f0076033401d806f1d9e004404b40a1807601bc142856b01421edc1c982cb045d0286124806e813b2ae444e4097915e226c42f8289113901be04b803b00de0f4467580ab076e027431582a50555027604b806f007633ac1db83d11a4d025e01d86c500dd0206050841c80df01bc040801110fa025c29783fc812f182c63085f911690206037803b013a14bc04b83d116120fc40404097813a004412d803b00de21f42978097068609a204bc3d108060e5c1cc8096813b01bc008803b07a2221404e85d7161102760088ccb10b633e443e860b0aca00ec03787f107a2076c589848504d207446e2843716de0ebc255840709de34141f1886b1152000454c815d0692227204bcdf7083a025c04e81cf050e04620edc42503b61072040c197161231d404082550a090c0e2fc86aa84cb107c601406f807601bc63a83d10aca2c241f88f01193e39141ab83510a12153c6ad8ac91a6a2cc45d24263988e099460a406f802215ac1a0887d00de14ec13184830605098e008887d0ad6) (ReplayFast.packedGroup 6 0x2da00bc02500a2062c0b382430022157400b80c7115a027449b40c78db222ba00bc0c7002e22d2063c6d900220d7a04ec25f13c501460128051011224340c581cb1d86133404cc3ef04863cb2028c08903162434028405980b2125a028c56507de15ac0e580990aa6222c796805101d2348c29d8af10312217a04cc3ef013101460f683ef11163cb454c8177018e014204cc099115e15742cb8cd30f1215d425784b1149902662ae8d2301d2084466987890aea10144574051813a213a012c089009e014409e839902920f3c0298e31080e0edc0128099012600a40648eb280a70e641e78149099603f407b80c900520584249809900a607740f28333077a13aa09ec90d0022059c4c2886b12ae240c25885551dee1c0c3c5813c80a302240c5804f121a09ac76189850ad61594265836d01fa03dc06480290926014421588c10a76240c461897d12f2054c2568bde84d700441a341cf85a22792044c089039e0ac41ed81f90c522d3433f867d051e0094248807b063e3a8a12dce4f01b6108a044c1cf00d715941ed81f90c520a3c2488b4d004a0db4026867d011201ac058802884a70a3c06e8942849715542a98900839f073c531818b039e0b74522421f8f161c0c7388aa4839f087c0e7802d0496094c12d851b14bd096e26580e9130e15542a9893684a70b740c5424b8316087c0e7802d0ad624c4125850b09aa239c2e68b1f0872027c13f848a849715541f784cd1e59031604f80c4843f013c0c5825b009e25d210cc5651dad073e1588011014105662ae815919e900361f485550aba146c67a898704d22a643c5805f06fa1c0c006418b80ca27c205bc14b016d05662aa83e90aba1e243c58cd30e0615dc1088cc702b22a92084c52f1c590196032804f039e25740c581d30211082670d86c08213059c084855d0ae21e3436b878919a60e641e785d71a020f8c1078a0d13ea266c2fc837f04d60d2c35840b787320f3c107821102ee03a40ee84e3012602641dd80b714fd073e0c5804f12ba27f403281670aba0fa448f81cf133504262aa8108801b0f342f880bb03f600d400641cf871a09a20c6c18508f5062e28d8a0281cf0f8426e406593e2013c03288db01ce257455e8ec30aba149c48f85550ae21e2c38189cf1062280a073c90d01cd04060bf8527090d039e4ae80e70202004466784da820315741ce81ce81cf332c1b140c781d206340118e210d1213dc7738da10c2620fa032c04f018e019407388db054a04fc0808119123d04064ad8c0b11f5039e03288d50a4e25642ae83db157a2d3433c89f702022aec10487fb0f16052c210818a80cb0f6c2b586c909aa1af41ce862f0c4219f402b85c916060a2c62d84d7087e14ec6218b1b088a13ac21880e7118a2fbc3b28001183a0194394834b049504064ac88d513ee04042ae8286820323544e489f71062245a063c101115633e433e867f0ad6089406380111cce18ac012849100f602a4240866483f30f6c5684101814215ac11280c700221092063c4d7043d013e080804f018e27f43f881919682136a084c5531231031e0278101018e1da44fe40c7820227c40c882190202236c063821f0212332c449821f04a608943c58771123e1554501823d1669042608480c710fe22c4091885516161e2c381883111190426063810903f2094e2ba84b1123a2c2c50241f98f161c0c48f8ef7139d031e4498011018e28340fc89ce818f0f3c063891e843324340c841cf923e224c77989ce8213021c08484da8323040402789fc820304043b482188203064400881cf020208945a0869100021a1450841918322040444d4191843204040e787f10322048c1ea83f5081a03ac492825309622892129c55b1de2274a10cc101009e285a0e7c101009e073c44d8ccb044a057451288e1124a12c455f85550f161dc467c8679166a287a0e7c1010322073c44d8a2511c2274c49281f989620a820e7c101009e073c0918894839f048c0808191009e0b7c50a41918202013c0aec90d142d00666ce801904310406027810102ba1da42748dc90d2229142898a291b922914342819113610576080804f1676228416c89b08203013c080815d0ed200b4498415d8202013c0ae890d0246217c16f894082bb15ac4988247092a0282084c3f50726254c77c40c7914a031c1034101820215ac3b48108820304040e7815d044a06cc458415d839e21bc2aa87c50f161c0c0ae83cd1dee07ec4278153115d05760e7886f0f8a1e2c38181f905be23dc52f815d13dd07e6444884f115e05760ae8790839f15a40f78189802215542a884b9031227bc4f2888911a6129c25881530aea1e2c381877103f2133c05c818f8842124a0c4c18905aa22d20c4c011036504060fa8252809f013c27289f0809f1394167804f09ca0b3c0e784c8809f04046378189031e013c16882d7131113260138924839f13241e3855509ca238451083291a26073a264c2cf0883159c08084a506da110426480c9051d136e348800113ea1a14503410989b6042210fc4f10a2a087a278c8d70a1a2362272c4e5059d13be289851b126913a61fc82fd072a1bba272c4e509b70f6c26d41b18a3206c2272c3ff0ad6042226dcb4d03de04042b482b489530ad45a641bd9b9204042b48c6f0312063c25280c9095206f473144a185ba27ba167c4db13e2)))) (q (q (ReplayFast.packedGroup 6 0x1e4c3a68f1d06e21e2c3818cc7154a00d44c380af0f12334c2bb813b029605dc02f800d035a00dc03584d7003a2752035c1870dee201412b406180ae003476789dc80af03440ce811d0436034412581a300ae086c0d1800d064205241738dd70c52040407d83c080af086c1ed800d0c5202a45a6867d00c20a3402b806b060215c4071878b05fa0e54311809d0122082c12787030b3617c46978b6a81c700340718349128e09a20d1c00d01c625d20cec21b1205047608e821b01a20ba44c2411d81a2086c0068ecf12e903460d180d1086e0034071893081a300340d183cd01a207e40ce8021874e0fa415f88af013e00841c6811c83f303440d1851b033b15540ce401d85fa0fdc19b801d09a60d92068c1a3001a038c06885550aba15c43c5870304c217c2071c3db0732038a0d1c1a305d20b844e341a38346003476789308347068c0fc420f95320fb451741f9801a3b3c52041a38a36068c0068ecf1491068e2aa855d0ae21e2c3818ded029617c405c83db001a3b3c0fc81a314520cdc33c8a45031f063c04641a38aba15542b8878919a63bcc1f68a91034507e60068ecf0aaa15742b8878b0e0637b40a5878d0dae0abc0fc8a29062e0cdc4d886830cf20c0a0fcc5550aba15c43c587031bda053c2f880bf1de60fb47968a99104a000a0d1c78919a6157410782110aaa1e2c3818ded029e17c405f82af1046000a03acecf00e905ee2b284a5087228ea0b0c51b1225044e3c587030225047628d89bc81c71b14204409d85fa188c0b0809183e605ea046c55306a212ec72040758a36275a006c00d0616014403a8085850a165203ac00d00220c2c02880750e0e15ac29a886f15e101d600682250352014e00683d70616014414280530ad601d474f8011050a18b466683d7169a10bc19683310a6a121203ac00d061601442b58285092a33e431982670f6d00360e5809100ea0c2c02883db121a2d340fc8629015219f4030828d00ae038c474800d13fe04fc191832f01d602344fc81a8801b15ac29a830b00a2314c04e8085049e305c110800d117a234c2aa84770f89003646888bb001a23ba071c06b00e9027602988c28123149c08e855d00ea0c2c0288091071e02741ec89ff029635c4612817702fa06742a98b4d145e296c19780e2833b261c0748100813b02441c7811d07d204642ae809d01870904302409d878a2452048c11d018601d41858051033a27fc04e855d157215c43c5877102960f640f68b4d015228a452086790cfa0c8c19783f701220b3407883670d1629120cec0c3074a04742ae85710f161c0c06189dd126220c4520411d8186014c21e89748227240c43580bd12ad030e4868074816b0fb44724085835223ca03ac07511da02141c08075810a01d41858051016a0a2a042c1cb0ad6021466786c8810b030c02981a70ad614d404289c113d20b9453140c38ad601d418580510d920fcc66780a90462040c1df8b07026902d60818d228153161c2c484c681030204691408d8fea030a03ac56b00ea1b2405a8c5b0a761114185805101520cfc14582af011a371c58f8c430586047460e408d8ad61b2405a8c5b011a14ea05ac34111ce0b9c25340a98ad601d4364805318b614ec1d1839f185a02a407480b504f209b45c68359182102d63e18987136102a62b580750d920236691828a810b10440d44075999e01d4437856b0a6a316c03a80eb00a6069c437856b0a6a2fa40d4817f03020a4443340818aca104a03ac56b033a0c2c02880530f6e333c04082c31556384c03a8565163e0db40d14081861601440ce808d01022c7c47640818ad62c7c087853b0152182c0408c5118aa2e143288084811b0c2c02882bd0f6e0fcc1e786470c8a02d430b862f00aa044c046419d999e0c2c028819d0592384c773419d861601441e782130d82185c31780550aca0672109c30b00a219fc33e808c83c72dcc3c541cf88a633020d4c4d70d22365c000418984e2311a09ec3cd0aaa07ea080c3db0c522d3433f867d00c20a3416486650bc6015a063c1070351014e185821b00a3014c6678051004a135c02781a71186135c2b5853510de2fa40c288e481132a440c28cd30f123a5c331853f0ada11ea028c02500a6062c027851501120ff406383f100a2154c2aa88a51271031e04483fd0aa604045174089921a0224125832912061e2c381877112fa20c459a823d12ad0226665834680a7062c029825511d2014e02980250316013c1ed8b4d0cf2031c09e8ccb01120ff408c8240827b031c09e83fd0aa6073a09ec0c704a6218a063c975016f0ff404ec5531481022612583290f161c0c3b8808905ae23e4545894c811323fc59a896e80a7009426b856b08a901460a583ef0ab6135c1fe817f0a7e2d443df83710d061bcc3d98d30804b02244868025157a0892012c04f0316022400b898100a227a402983ef0aba027449d8555016e009415640b78aaa09cc458409d87de157404e85550db222c401283390ae10276029893c80a3013c0c58089002e01444c040539d860bd2028c9e900a21554029839311e6078c5184053879a0fbc2aa855d11e6149c2b88a9915721e2c0bb8a310e060fc417e8365004607ec2f68e1b042501460288ec312790146075828a802f022402881d3011201440298016804b1e2c381878919a60f342f881fb0172) (q (ReplayFast.packedGroup 6 0x2a640748003023b0abc26540af80123b0c057410180d6240a07dc4e7142100d60048ec30012243400483d5003a00d407d810100d60474097c397137a0e241168ec517f904762aa855d0ae21e2439a806b14b63384517410181f600d400483d502020e5c74389390cf6028600e89410142242c1c485f91d8a31e463e8c770c1611f435a8490820324e449e80e3125103ee01a805f120625f44c0867b02b61fe43bb8733063a254201ac00907aa017c00e89650aba24942aa85710f161c0c09e814b006a0e5c07d40358ad636440c583ef153200d40bb809f02d103ee00e8a210112284207ac67b071217ec0b5831c81c719ec1bc820c81a30f2411680d08153154c02b406f80be255a02bc3e90aba02a2010c55b0a261ff2004c0e313ba0074010805701c603d407d83e1169a18a40f6806f00123bd207dc2b10a260f845a686790c522904098808c81eb038c52482eb01c6015c45040e381c603d402f805712ae0fa42ae802103da0f8408e80fb0e8a334c10880e90952159408082b081f715741a980fa823b07b42b586c91d7e1444317801d020201bc158410186a2279207ac0e300be1e4c3a6895701c60fa400e88b713a5038e17380e300ae007407a88af0aba0d0c55d40f58f261d341f488b71135038e02b805f05ce21aa068c3750631015e010886507623b640af8da501b63acc09780f504b5008602b8021003a285c0358a4081230fbc4fe40579262008606880570122157401080e907d208446698745074e038c00e88b71101034604880e300ae15542ae802101d20fa4108870d0e062a9405c83a705d20a3c00e8899176a22b2048c05f12ae017c071805701220b9c06840e3804202bc2ae80e907d2084466987450206038c45b8cd30f12157407dc01d19ea2742071c3e905a222dc0c54057804203a400e805701f615741f4821119a61d1407183c505ce3c741c2885680af008407d855d01d20fa41088cd30e8a0074081805701c722dc487402181c6277402f80e31dca0404010811d1de63bc4257817b0969047601080e31141040649880e381c604041d3805f02270b9c4ab41018042110a071c91505ce008442f40d180d621a2054c38507710286492822d121500860108a410a3600841d2801d00be038a010c0a9015e028401080d101d700744e94021814203ac080806b078e0082080c3c70aaa0fa42ae81e9003a09a454c857106e205dc3c4878b0e0607ec0fe814b061a0c3c14981e10e762ecc58840eb803a0b844d140a19272157467a80a107d20c42068c06b13c902be02f80d1012102a6285805f003a03ac28580af01a21574054850b015e034412083e90aba0f0c3fe40fb80be240a057c50b00be02442ae80a10aaa02ba075c3a501c73b942b8878b0e060cf2054c5550ae21e2c38180a881a3017c48180c180d625f2057c21f0ae102a67388276814300744924091803a259203acacf009d017e122805e80d72ed4381878b0a3610540f5405f80be01ac3f8821b01222902035c06b00be01d452d89e50ab60ce4779409193ca0b44501407580be06f4457406b9272017e0de805f00ea007403587030f160d4410d809101421fc443940a1856203ac0504091803a01ac381878b06a202442a980a90fe20302054c3cb13d2281c07588b114620a0c58282fb07d6079a050c3d51d0d024650b87f1144101d60de821b10d901ae5da889b0f96274a02fcb4100d6017c3f8893080bf15a4035893d12620d441fa87891a821de40bb805f0e9d01ae10d83ff037a244442f406187ce247a02fc6851251015e168891e806f12c44a0401d861600740278057006e00340b3890280af0c2c00e8037001a059c02b806500be0b44498405f806e00340b3891480af007401b800d02ce074c120830b004a01941f7805709ae13bc04c80e9153205dc0118e210f6a2d0a02bc4d709de015c54c81851251015e29f8553031a249a01bc30b003a013c01b806500ae0b444ba830b003a013c01b805700ca00340e982d280af0c2c00e804f12ad00de185801d004a144c185800d00c20e5401b8555003a00943e2878b0e0637b40a581750cf215ac26b805700ca0fbc54c817700be17c405c82d1031e2902030c30b003a009428980370616007403283ef00ae155401284d7001a15ac3e28a990f1605dc0c287031bda0b440a58a2900bf0e640cb403786160074032800d006e074c4ee82d708c500de185800d003a009426b803700be01941f78555153205dc03084a113b901861ca82fd07b63a1c0118e210bda0cd4104405f86160074012806507de155454c818513a9015e2aa81f50616007401284d7009e017c185801d004a135c032805700c2153202bc90d00ad01862aa84b51115015e2aa81f50616007401284d7009e017c00e80a100c2015c185801d00ca0fbc00683950aaa009426b85130cc62a643c581770e0638840118ded0bda052c70d817480c30c2c00e80650aaa009426b80371116222202bc55503ea0c2c00e802509ae013c032805700bf0c8408987c480af15540fa855b00be022402b405f87de135c01b888b153206144414057946a227408d8928806b07940ee850b1979007600681670436015c4ab8057003a00d40b040378a260a8a01ac057055e00d41d389e5100a056201ac057003a01d4006401d80ae245402b83db00c20f1c2ae85550ae2) (ReplayFast.packedGroup 6 0x9c122848d0246023c4744017803e25f400b801f01de01444b285530202007c00b80ef00a225944618ec301ce04cc4c0401f802e007c07788db03162af44e783c90046247c2aa8151106602ba011c0ef11b6062c76180e713fa1a64503401f8046007c00b8025002e01d42ae80ef00a2044451087dd11e500960778051004a01bc07780d10aca132c1b680e901ee03240148099092610ac476406f9442296c43780c4804b155407783fd11c205844784023803e005c0778051124a22f41f7855d0486214449c83fd1e5a008449e80e91262243426540218786037a00fc017003e01d476180ef00a20084011806f02222882011c8e111e20f0c054402180ea0444522401f802e03bc028801f01b6008c012806f00422882037c01701b61574226874b0e86006c0108a5a804b036c077802111e5008e06d8ec3148a008610b8202803f3b0c07780210046287c00f88e080471a641244021816e23a200fc55307f9005e00b801f12b9005e00f801710d6243416d8974803f005c00f8023121a0334121890d0122089400883391116062c48f802113f9008e00b890d003e216c449885f0046228408c884e803f009400b890d02c618a409c86791996002476d814b1afe007c0f6835d02b601bc17a4025802e07b4314813902c619e466580091afe007c76d814b004a22c4037c56505690196004884f115e22842a983b5032500960ad88ae80470fbc00483df044a22bc2868a99030a227443e82d711421b147434017802e261401282250046005c0d9895c804b005c012897d003a18cc67c867902620232012c023002e156c258897d12ca0d4428684bb0f1604ec3b8890302b20a7c461402390d6005e0378065004a005c0118cd519a61e241a88a5e804722d400bc06f00ca00940b4806507de0c2c00b8025115e154c2868a9902ee061444e801d0ad633e424a867d1c4231c4011406f80de05ac5068a030962062c2ae817b044a002446d8083133505ee0c584b10aba154c2b9878b0e062ed448f8ccb0316002408e88da80df05ac0bd806f0aa6297a037c88b14be0dac037850d044905ee0b58cd519a61e2425885751d2e089400481ca82d7224c44d816b116208942b28009109e22bc2ae851d003603143c5885f0ee207b42a884b9053d05ae1f7816b109e33f42a988ae82d70024665816a82eb0bcc4fe416b90be0584457416999aa12c466987891d2d058e665801c82c31434062415b8aa60d4425d850d18d9023e047800882b3332c004414f8a2a076c20b4149979a2f4c59c839a827b0894004413b85822ed208dcb49056902f605e8bb513c901b603681a482230a3c06884de821312ec28981ea81871a1451440618222013c1e18383102614542ad8061018502fe185876900ea135c077810880eb02fc08d805302763b0c50b80bf023601d4029896515822af4224413b921a02fc08d8053142e02fc08d807500a6249408c896480eb046c03a41338a2a156c2b887930e9a1134201412f902604ba08dcedd121a046c05f8813159e04be4988699120504762ad801b0aa619ec71f8d9a8237243476e80bf102602fc2ad8931078601841208192817f2434077800d11c203bc47480ef001a135c2b58629157a234c08d80db098a14d443780be823703bc08888c307d2008445e40ff81fe04ca088c0ef1b8206a2084c56b1b821b241cd81631b2e2d82010c3cb0aaa008207ec06b1405034e1ca80d281eb19b418340ef957a002204ec39501390236286808c818f06f406340cd8a4a0332075c647022102461f48090802f135c00b40d181fa0862029c1ad00a501461858050804b0c2c012406586160192041c553010500d62b28326801300d44f28009121a01be01a89ef0a36034403780350cf6157467a827d1321034601a80ea818b0f2c077406f80de00d601a890d001100d601a80c501a20b8c4dd40d1818a0b944de4035806a22bc062c009121a03142a9803500be007406880f5098a3b6c0a5811b021226142ae851b0cf633d43c5877119de0bd42978c5b180a315c35a829718a5046e1758a2481eb034402f801d01ea0424035894082130bac06840f581ea248c4b1851b083503d625880f50aba046c49240f58aa623f428d83d081a300d445a801d006a034444d851b1db6052c33d81c110f9034601a80d100d6217a068c01d113503160628009121a0b8c17589c6818b00d445480c5006a007444d8edb029603d443e40c58a3600d400480d1121a007402f80c500d624ca068c009121a0342077c55302b602ba068c0d1095e154c1e882eb1281034601a805f003a154c42e85710f161c0c44d8bb510bd03164908a1b112e257c2ae811a817f02fc14c8b92817f2ebc64c40358012243401a80bf018a0afa05fc339006902ee09a8105026d02be2ae81e30ae100d6004890d00123b0c0848035014325040358a5e806b00d4057810900120f5400e80a100d604bc1e485550aba15c43c5870303f605340fe80bf017601ac41b8115041e28bc0c183ed04ae3cb437580e9023a03ba050c10900120f5449c867b01a224a41cb80a11d0d034649c867b1216034475b89a6821302bc0048035003a289450f85530aba24941e685710f161c0c0fd814b027628441cb81091346182c50e85f9095a311a09dc3cd0aa615742b8878b0e0607ec0a781fd017e206408a83ed1e5a))) (q (ReplayFast.packedGroup 6 0x57c1118003148e002e2b08551093614e2004c0031466038c4c14003802e086c001801d001a005c767856b01de00642ad80110012155406984950d220bfc19c8001017215c409080c28013000c0068019003a002c00b890301a6022449440038012005c063800312ca000c00480ef003600940018017001202144e983cd01de23842aa80af02a6287a004c02300122d8c00b40258006002c49240238016000c00b889b124a285c1d3821b12c9006e29388e08013000c44d8a2505e2268a001c0090396000a004c0030a260062001c0030036002400b80230aaa009433b87050e061cc43a3878b0ae2156401a846f01460c540bb8679006e0f546d186c10602185c3178055046100de10e8974806b031c4b640258012000c0778017118602fc07288f28047002c01180168007006c004855d01de045400b82af004a15541e580af0ae205440ab814d0f161f5405a87031e5a2a640018276804b005c042855d03d203bc00588bd1252245417d8377157208a41f6817d07921504387871107560c2439b828112620d341f98ea08037006c0048017079615540778025006a19dc0a88703015e1e2c2b880371d06030201bc107060100d607788f111e6031474188c28037002c00b8009010a245407788bd1272014400d8931121a250433d81c11215008e06389028037002c49c8243002e021448a83c900ae041c48140098046002400d8019044a00d402787030e8e0c5402d88e4806b002c04b401b8786002c121855b00360f941a2400980460ffc0058243001208941588f01012e013c381878b0ae21574089885c8013008c1ff800b0ad600240b78025127222f40aa812f07060522012c8130069002600582430ab615c43c587030046005c00483df050a18cc0128cd104ed009600486370016090c2ad85710f261d3400b8c5d151a0d4c48140238016008c00c822500a6243401d87030f1615d401b806f0049014e0058931114227740298ef2806f00dc42f4053802e086c772403b80460894005833d121a00ec027c2250032002c1218677017a213a01dc00b0832217a011c00b0486005c2ad85710f161c0c19e8061004622f401ac10911e1008e1ea8009050a34a200dc00b12520424517400b9dba008c029801b002e002c324803500760b9c4e9403b8016008c00d805302b900d600d802300a6226a010c2f31449002e00d802300a6005c44d8a2500160bac4e9401b802e00d401083e1004600d45a68679002e006c01d82f501fe260201dc01700762b3c4be40359dba016401180350036018c00b8053009d018e4c282f310d5013e0d0804e80b300d401182f5023a016202fc45b10f9016e02981b91139016652f82f3115d006e02c813f0035016601a8023002e006c34c802105e9006e01a83ff0ad61b24011855d07060f0c78e874b0e86006c1f4869900a606b452f8a5b039618dc2c680e700c900860f686430041013e2b383fb07c207b40e3821d01d60db42a880e1033e018c33780cf097a12642de80f0806b00d44868035002e19244ee842d009d00d60278115002e016401a84b1095e295c55b808105ea017c0114035822a016c17a81c9004600d44c2855d138e020c52f4035822a016c17a8023035a072c2ba878d0dae1bfc3c58771004607b41c582f1137a055433d829f0a52070c35784b9137205dc34180351a45016e011805b00bf047452f405b802e002c02d82eb13c9016e08e802280b3013c52484b106d1013e027813f121a2282027cedd00b2005c45a84ad11522adc02780811161016676e80590046228444e837700b622c40e4822f10d5016e0118515030215d43c686ff0259016676e8059116a08940df4059804606b400b8059009e3b0c065897480b3008c0278ec301b6080c0a5814f070e26c2027c023023a22ba011c1590046005c00588d3009e0b9c474404f8046056400b800b11a6243417588f680473b7401140218aca2e940878020804705644274019801203bc1124017809e01d40118019002e281c00fc111003d013e02c8075009d01660358019002e016408a822500be236a02cc01900b60162035c06b00eb005c1238022809f006400b804f1026047448c406b8032005c26b81910032005c02788b90212235a02dc0ef11b5016600c813d1095008e00b8019009e283401180fd123d008e0138893024605d2010c4a306da10fc2a880cf097a016200fc56903de016c5a48c8709510066011890d0042007c0118017009e0c2c0d68115003207bc2b48551097201ac3c5806f839615d425880a080d7014412181ad0e061dc433b893910a21342030c813023a24e200cc3f507a6344445288610031008e01081150046089406640238042008c00f8017009e204c16d893080a305540a889388047008c1238016807705540ad40238042332c0764021802e00840118769002e013c42f802580d622ba011c0210246005a010c01f002e013c0f780210046090c01280510cee054438287030ee61d1c1598a41148a14742b3811100760942028c017088224f2012c85f04722282011c017004e008400f8017009e228445788b107ce075c0e3874b048e22a43a181b11169008600f8017009e156c40980211dba01844984021914222bc1f385530041007e00f8023117a005c027806b11e1008e011801700120a5403c402380120dec00b401f802e) (q (ReplayFast.packedGroup 6 0x3745564005800a015a004c047004500160088009002e00241e98075022a10341f881ab000a024203ac6c70d8a0042013c56101a212fa011c04d026d006e298800c8017009c00d800b00460042018c03104de0212035c64d1891007600e806a80df200476f849d004901ae52280d90865016e04c83a08033016c00c8b7f00de2e1a00cc059186a01d400c40619806183401f8b9480bf01ac5c1405b80322e0a01bc03700be30d402d8c3e80bf01bc0328c2e806f30ec618805f188d007e09a813700e603242b081f11aa9003600f88d3157a0034474829d109d007e04588db00c20ea447b8037003d022e00682d111d1022624987c91ace04da006cec900c10026004800c802f1e0c00b4019988e00646184017822a005a042c445011501e62228078810311142134077888a10d200cc465003101d622f801880df117400c406b88b20062033c45300310196228801880bf112c00c405b888e006202cc46b0031007e111801e806700cc0424053835a0b2a002c64b0009000e00186c7015501464b9817f1485013e04b8a3e802b26fc00a89ae807b003c0098461034900ee2df8d66806f158475e4035891601d400c402589120dcc00c40238c9601dc0024019803228ec76480348033008c00c82e914ad008e01a89df01aa295c17789b8803f03543148ab10d86339c2b0811a803b3b24001401b9b2615840f685e5007604a200cc0350d86080200bc03d00de002c00c801b05120092002c01d00c2015c08a804f121a00140278057002e00261768008802f00644868016803b015c0468089009e007c00e800d05da0b6c01b802300b100de00c805a80470f9431583df006e08ac0118052806f0f9431586410552014405c816c80470bec1bb83cb0de22de4047401d803a0034173805e803f007c01182e70019007e1558679003e019403580811db600640a580670fb633cc0eb401f803e00da046c90d009d0226027890d00060284044808d035a0d82050c0a1000601bc046800d0016006400d83c307da049c200800b0a7a150c3a380190ee2006c0cd802481431b140274075816a02f405b80bf1731011611b8db1008a04da031ca2502a2028200fc01f038e007c02b80110c520384248401f80ae007c00840578006002a00bc06300ae01d41448016807318bc01c40bf817a11445d040bd816a02dc233844f173502de2358469039d02d60ef8b9d08da115c65f40af88fa182a054cbeb171206bc5ea40a3883e270204ec4ed1315026619d82fd073d025e00a8a58804324bc49d80158042297c00a83c7012e2b0447b4015802a0b5c4e34015812e12cc51282270abe0f6c1e38a35141a0e5417e8015013a138c4e38177071a0c2204bc985037a00b6027898514be045447b8099012e05dc0c084730b3d00860108a25005a2502010c4d706163b7401040a1944a055449b4099916a013c7478941141a036416889ee812f0f1c59b40918022002a02fc21b00bd023e0a88c8f011d01560b983bf0766015430b82a71561023e17d81511a3502360068089070a006a044c0190015021622f87ac810706b40fa8cf68007000c079408180062aba03cc003096d01d60018a2680df000c519406b800625aa033c00312c10196001897080c7000c5094061800623d202fc00312a9016e00189a080b3000c4d44057800624b2029c003120d0146001891a809f000c532403b824a17fc1d6886100cd008600180f300760ba4010403b809e3ae401d404f9d72289201ec003127d008655e80208077298c52f84b3128100864e989e913ca12cc48a4005800a0bd47528ccb004100d60018a548043000c55a800a803b000c4e5400980062712002c1670012007401a803b003a088c01e8005004100f6002889a8077285c002c0050012007401ac8a502be05941f986c71502102c3d5857e800b007475c803b006a007400482b900c60d3c2af8385078628d41848f1d145e1d2433d80050dae28b42fb849e807700d400e8009057225d451480e3148100d600e8e9b007a261401e803b003a3a6c0278edb0296255c4a8803512f9013e00483f71d3607b41ee8285040a052c4be83850cf601443d8872f009e0c6a028c50f0cf609d44a8403d80760e141e1800907ee007426b81ed0abe00f452f867b07c23b6c0a58f1d06121d143a3874902ee334c39786d7152a0c6c64680e905f21a0c002856105760dbc40684aa807b00f401d404f85f2356a01ec2ef00bd00ee520803b0a1e341c76d815f098a3c2c00484d7019e093401e81d903aa2e3c4d8403d87ee188c0ca83bb060a3924163403b801200f412683f7050a043c162401d803a135c01bc00304290076749801c806b19ec28781c0804b000c52e4023800627b200ec00300162ad4001800b00120f741428daf028218ac5b340098012059c4f8801d02ce0024011889b01ae059c7498965152e1c3c3be80fb143d008e004802305b6059c50b402382ce002444d401d8012059c00dc003144500660018234802f000c51e4011800636ba004c245001100360018a468013002400680031415003600680099d720022005c0031165002600480111db6057c1f0820709ae07b40054011800636bc447400980120b6c26c400d8012000c16d88b28013003468888a502be135c0f6890d0016000c52e8e930011003600184d703da0f8452382071db6) (ReplayFast.packedGroup 6 0x45001e26c400182f30122030400088a1000221f405b800105de22d2001c0b7138d00060048091075e00dc018808901920004238843b092200e426080c280030244004803100060ebc04480c9006e02fc0028429000218fc31d807b015a03d2000c091001200c404483af000602fc002848f004e007c21080010a163b7401b80130156030c25c80210152196401140058922177c244400380ea0022000c017001a2e0c05a8003000202840098c2301820e7a000c009004e025c34880010722028a001c009016a028401384830136000c04b8033000a03045f38c4704f60e3c00540058012025c00180b5004e026c0508033000a004455e808d000e0052008c0091846120c0c48c4704c6300c728840f1895001e4c88be705d2002a002c0b501420302001c0051846004c0048005000e026c04b80b500da05140508043004e000c00d8052800f009c05d8028800b002404b800d004a30ec00980070906378400c800500222412002c0130012025c00c8483004a0014008c13700222fda002c009090637845c880690bb611f45ca8c0300c204dc0028135020a2ddc00e875d00ed00762d98d191a4a2a0c0404007801230ec0038c03012e004c00c802b016a11fc050876d034e0cfc1ab826501820e846188c15188e0c2c01f801d1bc500ae0068b82800f00240068025000e04dc05a809b0142031a003c0130012025c00c8006804b00240f981f1012a29d2003c00909c2001c575804b05360c9411d85890166086c27a8c4b188d003603f801f001a2f9a008c29b15590036008800d036a308a008c07f004a09bc6018e53002200941378c0300fe009c0d7802c802300941378c0300fe004401a4025804a00ac306802f00fe00b60098bd1065601ba013c00500110096012800d80260032012c1b7188a01fc09b81af18762f44004805d022a021436e8d25004a001c247823f1862009c601402580120c2c197832b1806042c11985b30b62331423e8cb68013005c0098008804729244a081cd14bd00661aa802d073d003e0488023003237cc00784710061003e00980230032003c0488031004a14dc6ea880309d9009603880468033008c0488493003201c4020804908f200c200cc025001e006412e40258922008c04885e10b6a320c0184023817e004c01284910bbe008a012c0b5017e005c0128661015d009600b80bd00260094007841c804b045c01d8496804702f424981170049003e011807d001e00de0f8817901920152007c0910062008c0078c7508e213b401b400f8122015c04580230bde124401c8091004601f40268031001e124430b835b01860e84043802100ae00f433686b700b50136011804d1be6013401185ef092216d46418016809b00f46d9802300fa011c24980410026005c23c80a6808f11d402380498026029a01ec02310a60062011c0bd0d2e02fa00cc49109c2124a009c017001f023c01e8049011e008c04c8013003202440078aef00b229aa024c08f0046026457a80130092006201bc80d017a0b0c05f40238046023c04c804d006e011c18f810d01790136047803c806f023c01b8071011e008c05280410925008e00b809f0126026401140498122003a022c08b016900f605b860a8043050c5438d870092124a009c0bd017e004c623805f1a41004e010806700b230fa007c04d0aa23ac4009800f013900ce1fc80c51a8100b61fa81a6805301cc5c14021970e01945c0401d99b6042a005c9ad02fe2522004c0090a6d001e04780290066120c00580ab0742001c32b8659195d002e0198483007a142c0478097006601fc00280ab0742001c027800b003a155c76e80208017013c005808300410076512804f02aa00745218051038a1bf4677401d944a05540168d71003a020c49d402d805a25fa019c08f026e033403c81370172023c019809700d6289476d80b1001a018c13c826f01562af41d0804517b502c648489bb03fe26fa035c0290cb204d4019802900d6032c32b8c4680f3023c019800d005201e406780b080f301e409b40cf8cb22e0a058cedb00c62dd2037c13502de05c40a18f5901b201ba03cc08f019900ce019847d007b02343344033807a192c014808f022a01e401980b11d8e001c60f40b181560e8203cc0ab0742001c611407397a206ec611403d815600f4047800716f900f604783a0805301e404b808f000a033c054803d00f204d400280cf015201cc09b80b115f200a40a380c2819f023c03c8137019b036c0b74079811e0454241847f01562af41d08007176632c46568cb318f6196c03c40cb8206367a026c49701860134705858b0b0e0adc26140c783a21544275814700db0c4c07c806c8087252c17b8043018b0fe40cc825880f301e473e8b5a80372af41ed89ea800b006c002401f803e0012061cc3d000903060fb8004817f047c00240bd9afa001205bceb9000902d60d580048157203c00240a18af2001204cc52d0009025e295800481231584002408f8a620012046c6c30009022e363800480af15f400240318af60012013cb5b0ea600c2004c005004e0022011c0051a9a008c24980570256398c5344009800a1a04249849700123ac203ac47f08f2015e0028493025635f2011c005063e35f40958088802f35340024011826e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24353 : (runProg 6 (evenMask 217) (s24353,get4 s24353 0) p24353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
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
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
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
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h84 h88 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s24353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4314,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z714,(R Z5566 u106 106),Z714,Z714⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7402 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2666⟩,⟨⟨Z152,Z4800,Z152,Z152⟩,⟨Z1042,Z6034,Z1042,Z1042⟩,⟨Z1860,Z7524,Z1860,Z1860⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u103 Z335 103),(R Z5066 u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1287 93),(R (R Z6343 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2237,Z3451⟩,⟨⟨Z522,(R (R Z5302 u63 63) u127 127),Z522,Z522⟩,⟨(R u60 Z1423 60),(R (R Z6784 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u49 Z2490 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4512 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5642 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R (R Z7435 u16 16) u80 80),Z1712,Z1712⟩,(R u126 (R u102 Z2768 102) 126)⟩,⟨⟨(R Z188 u84 84),(R (R Z4858 u63 63) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1139,(R (R Z6110 u16 16) u80 80),Z1139,Z1139⟩,⟨(R u103 Z2023 103),Z7582,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u24 Z363 24),Z5117,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1342,(R Z6418 u104 104),Z1342,Z1342⟩,(R u60 Z2258 60),Z3498⟩,⟨⟨Z557,(R Z5347 u84 84),Z557,Z557⟩,⟨(R (R Z1465 u84 84) u124 124),Z6863,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2521 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4707 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R (R (R Z5737 u63 63) u106 106) u127 127),Z936,Z936⟩,⟨(R u103 Z1809 103),(R (R Z7459 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2820⟩,⟨⟨Z268,(R Z4930 u106 106),Z268,Z268⟩,⟨Z1192,Z6194,Z1192,Z1192⟩,⟨(R u109 Z2128 109),Z7776,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z5189 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,Z6554,Z1362,Z1362⟩,(R u45 Z2300 45),Z3595⟩,⟨⟨Z585,(R (R (R Z5407 u63 63) u84 84) u127 127),Z585,Z585⟩,⟨(R (R u93 Z1499 93) u125 125),Z7086,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2555 113),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4768 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z994 24),(R (R Z5856 u63 63) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1832,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1832,Z1832⟩,Z2871⟩,⟨⟨(R u102 Z291 102),(R (R Z4990 u63 63) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1212 24),(R (R Z6298 u16 16) u80 80),(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2209,Z3357⟩,⟨⟨Z488,Z5242,Z488,Z488⟩,⟨Z1402,Z6630,Z1402,Z1402⟩,(R u109 (R u103 Z2410 103) 109),Z3647⟩,⟨⟨Z615,(R Z5488 u106 106),Z615,Z615⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z7293 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2604 113),(R (R Z4187 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4367 u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z722 u110 110),Z5577,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1654 u88 88),(R (R Z7406 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z163,(R (R Z4812 u63 63) u127 127),Z163,Z163⟩,⟨(R u93 Z1077 93),Z6050,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1867 u104 104),(R Z7530 u64 64),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3041⟩,⟨⟨(R u103 Z342 103),(R Z5084 u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1304,Z6358,Z1304,Z1304⟩,Z2241,Z3458⟩,⟨⟨Z539,(R Z5314 u84 84),Z539,Z539⟩,⟨(R u60 Z1428 60),(R (R Z6788 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2507 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4551 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5662 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1750 102),(R (R Z7441 u16 16) u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u126 (R u102 Z2774 102) 126)⟩,⟨⟨(R Z192 u84 84),(R (R Z4867 u63 63) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1144 u88 88),Z6134,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z7616,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u24 Z372 24),(R (R Z5137 u63 63) u127 127),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1346,Z6438,Z1346,Z1346⟩,(R u60 Z2262 60),Z3506⟩,⟨⟨Z562,(R Z5358 u84 84),Z562,Z562⟩,⟨(R u29 Z1476 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2526 49),Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4735 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,(R (R Z5749 u63 63) u127 127),Z960,Z960⟩,⟨Z1820,(R (R (R Z7464 u16 16) u80 80) u104 104),Z1820,Z1820⟩,(R Z2835 u127 127)⟩,⟨⟨Z276,(R Z4942 u84 84),Z276,Z276⟩,⟨(R Z1197 u88 88),Z6218,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2152,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z455,(R Z5197 u84 84),Z455,Z455⟩,⟨Z1370,(R Z6570 u104 104),Z1370,Z1370⟩,(R u45 Z2312 45),Z3616⟩,⟨⟨Z593,Z5420,Z593,Z593⟩,⟨(R u29 Z1505 29),(R (R Z7173 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2575,Z4034⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4777 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z998,Z5958,Z998,Z998⟩,⟨Z1836,(R (R Z7486 u16 16) u80 80),Z1836,Z1836⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z300,(R (R Z5011 u63 63) u127 127),Z300,Z300⟩,⟨(R u24 Z1216 24),(R (R Z6311 u16 16) u80 80),(R u24 Z1216 24),(R u24 Z1216 24)⟩,Z2217,Z3382⟩,⟨⟨Z499,Z5248,Z499,Z499⟩,⟨Z1409,Z6694,Z1409,Z1409⟩,(R u109 (R u103 Z2423 103) 109),Z3689⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5498 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2614 113),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4406,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),(R (R Z5597 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2708 113)⟩,⟨⟨Z167,Z4822,Z167,Z167⟩,⟨Z1095,(R Z6070 u104 104),Z1095,Z1095⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z7536,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u103 Z346 103),Z5091,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1322,Z6375,Z1322,Z1322⟩,Z2246,Z3465⟩,⟨⟨Z544,(R (R (R Z5326 u63 63) u84 84) u127 127),Z544,Z544⟩,⟨(R u60 Z1433 60),(R Z6810 u104 104),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u113 Z2512 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4588 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,(R (R Z5697 u63 63) u127 127),Z906,Z906⟩,⟨(R Z1786 u39 39),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u126 Z2778 126)⟩,⟨⟨(R u65 Z221 65),(R (R Z4893 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1154 24),Z6154,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2050,(R Z7707 u104 104),Z2050,Z2050⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5147 u63 63) u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1353,Z6506,Z1353,Z1353⟩,Z2286,Z3566⟩,⟨⟨Z568,(R (R (R Z5372 u63 63) u84 84) u127 127),Z568,Z568⟩,⟨(R u93 Z1486 93),Z7039,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2531 49),Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4751,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z983 u84 84),Z5774,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1824,(R (R Z7468 u16 16) u80 80),Z1824,Z1824⟩,(R u24 Z2847 24)⟩,⟨⟨(R u102 Z283 102),Z4960,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1203 24),Z6254,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2159,Z3321⟩,⟨⟨Z471,(R (R (R Z5207 u63 63) u84 84) u127 127),Z471,Z471⟩,⟨Z1388,Z6590,Z1388,Z1388⟩,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z3632⟩,⟨⟨Z600,(R Z5436 u106 106),Z600,Z600⟩,⟨(R u93 Z1528 93),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2579 49),Z4083⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4786 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1002 24),Z5990,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1846,Z7494,Z1846,Z1846⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z325 u39 39),(R (R (R Z5041 u63 63) u106 106) u127 127),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1220 24),(R (R Z6322 u16 16) u80 80),(R u24 Z1220 24),(R u24 Z1220 24)⟩,Z2223,Z3408⟩,⟨⟨(R Z509 u106 106),Z5263,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1413,Z6729,Z1413,Z1413⟩,(R (R Z2458 u16 16) u64 64),Z3708⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5520 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z7307,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2626,(R Z4256 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4465 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R Z5610 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7417 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2755 u38 38) u62 62)⟩,⟨⟨Z178,Z4834,Z178,Z178⟩,⟨(R u24 Z1111 24),Z6090,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z7547,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u24 Z356 24),(R Z5108 u106 106),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1329,Z6394,Z1329,Z1329⟩,Z2253,Z3491⟩,⟨⟨Z550,(R Z5336 u84 84),Z550,Z550⟩,⟨Z1451,Z6849,Z1451,Z1451⟩,(R u113 Z2516 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4671 u63 63) u106 106) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z931 u84 84),Z5711,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1796 103),(R (R Z7451 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2810 u39 39)⟩,⟨⟨Z247,Z4907,Z247,Z247⟩,⟨Z1186,(R (R Z6174 u16 16) u80 80),Z1186,Z1186⟩,⟨Z2083,Z7756,Z2083,Z2083⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨Z406,(R (R (R Z5177 u63 63) u106 106) u127 127),Z406,Z406⟩,⟨Z1357,Z6534,Z1357,Z1357⟩,(R Z2293 u124 124),Z3579⟩,⟨⟨Z575,(R (R (R Z5381 u63 63) u84 84) u127 127),Z575,Z575⟩,⟨(R u93 Z1491 93),(R (R Z7075 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2551 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z988,(R Z5839 u106 106),Z988,Z988⟩,⟨Z1828,(R (R Z7472 u16 16) u80 80),Z1828,Z1828⟩,(R u24 Z2856 24)⟩,⟨⟨Z287,Z4973,Z287,Z287⟩,⟨(R u24 Z1207 24),Z6278,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z2191,Z3339⟩,⟨⟨Z477,Z5224,Z477,Z477⟩,⟨Z1395,(R Z6606 u104 104),Z1395,Z1395⟩,Z2382,Z3641⟩,⟨⟨Z607,Z5459,Z607,Z607⟩,⟨(R u93 Z1532 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2590 49),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4793 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1006 24),Z6014,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1853,Z7516,Z1853,Z1853⟩,Z2946⟩,⟨⟨Z331,(R Z5057 u84 84),Z331,Z331⟩,⟨Z1254,(R (R Z6330 u16 16) u80 80),Z1254,Z1254⟩,Z2230,Z3427⟩,⟨⟨Z513,(R (R Z5276 u63 63) u127 127),Z513,Z513⟩,⟨(R u60 Z1417 60),(R (R Z6779 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2467,Z3716⟩,⟨⟨(R Z693 u16 16),Z5537,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1591 93),Z7314,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u60 Z2646 60),(R (R Z4286 u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4354,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z719 u80 80) u110 110),(R (R (R Z5571 u63 63) u106 106) u127 127),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1639,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1639,Z1639⟩,(R Z2675 u124 124)⟩,⟨⟨Z158,Z4801,Z158,Z158⟩,⟨(R u29 Z1044 29),Z6038,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,Z7525,Z1864,Z1864⟩,Z2999⟩,⟨⟨(R u103 Z336 103),(R (R Z5072 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1292 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2238,Z3452⟩,⟨⟨Z529,(R (R Z5306 u63 63) u127 127),Z529,Z529⟩,⟨Z1425,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1425,Z1425⟩,(R u49 Z2497 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4529,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5646 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1734 u38 38),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u126 Z2769 126)⟩,⟨⟨Z189,(R Z4861 u106 106),Z189,Z189⟩,⟨Z1140,Z6114,Z1140,Z1140⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z7586,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u24 Z365 24),Z5123,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1343,Z6422,Z1343,Z1343⟩,(R u60 Z2259 60),Z3500⟩,⟨⟨Z559,(R (R (R Z5351 u63 63) u84 84) u127 127),Z559,Z559⟩,⟨(R u29 Z1471 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2523 49),Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4708 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,Z5739,Z941,Z941⟩,⟨Z1815,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1815,Z1815⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z269 u38 38),(R (R Z4936 u63 63) u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1193,Z6198,Z1193,Z1193⟩,⟨(R Z2133 u106 106),(R Z7797 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z441 65),(R Z5193 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1365,Z6558,Z1365,Z1365⟩,(R u45 Z2302 45),Z3613⟩,⟨⟨(R Z588 u16 16),(R Z5408 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1501 29),Z7088,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2556 113),Z3991⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4769,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z995 24),(R (R Z5859 u63 63) u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1833,(R (R Z7481 u16 16) u80 80),Z1833,Z1833⟩,Z2877⟩,⟨⟨(R u102 Z292 102),Z4991,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1213 24),(R (R Z6299 u16 16) u80 80),(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z2210,Z3359⟩,⟨⟨Z491,Z5243,Z491,Z491⟩,⟨Z1406,Z6638,Z1406,Z1406⟩,(R u109 Z2412 109),Z3649⟩,⟨⟨(R Z616 u80 80),(R Z5490 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,(R (R Z7296 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2605 113),(R (R Z4188 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4368 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z724,(R (R Z5580 u63 63) u127 127),Z724,Z724⟩,⟨(R Z1655 u80 80),(R (R Z7407 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2679 u84 84) u124 124)⟩,⟨⟨Z164,Z4815,Z164,Z164⟩,⟨(R u93 Z1082 93),Z6058,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u104 104),Z7532,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z3045⟩,⟨⟨Z343,(R (R (R Z5087 u63 63) u84 84) u127 127),Z343,Z343⟩,⟨Z1307,Z6362,Z1307,Z1307⟩,Z2242,Z3460⟩,⟨⟨Z541,(R Z5316 u84 84),Z541,Z541⟩,⟨(R u60 Z1429 60),(R (R Z6791 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2508 113),Z3759⟩⟩,⟨⟨⟨Z35,(R (R Z4552 u63 63) u127 127),Z35,Z35⟩,⟨Z883,Z5666,Z883,Z883⟩,⟨(R u102 Z1751 102),(R (R Z7442 u16 16) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u126 Z2775 126)⟩,⟨⟨(R Z193 u84 84),(R Z4883 u106 106),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1145 u88 88),(R Z6138 u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z7691,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z380,(R Z5141 u106 106),Z380,Z380⟩,⟨Z1347,Z6442,Z1347,Z1347⟩,Z2273,Z3546⟩,⟨⟨Z563,(R (R (R Z5362 u63 63) u84 84) u127 127),Z563,Z563⟩,⟨(R u29 Z1483 29),(R Z6951 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2528 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z962,(R Z5768 u106 106),Z962,Z962⟩,⟨Z1821,(R (R (R Z7465 u16 16) u80 80) u104 104),Z1821,Z1821⟩,Z2840⟩,⟨⟨(R u102 Z277 102),(R Z4946 u84 84),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1198 u88 88),(R (R Z6234 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2156,Z3317⟩,⟨⟨Z459,(R Z5198 u84 84),Z459,Z459⟩,⟨Z1380,Z6574,Z1380,Z1380⟩,(R u109 Z2318 109),Z3618⟩,⟨⟨Z594,Z5426,Z594,Z594⟩,⟨(R u29 Z1506 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2576 49),Z4036⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4783 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R (R Z5970 u16 16) u80 80),Z999,Z999⟩,⟨Z1837,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1837,Z1837⟩,(R u113 Z2921 113)⟩,⟨⟨Z308,Z5015,Z308,Z308⟩,⟨(R u24 Z1217 24),(R (R Z6314 u16 16) u80 80),(R u24 Z1217 24),(R u24 Z1217 24)⟩,Z2219,Z3384⟩,⟨⟨Z502,Z5253,Z502,Z502⟩,⟨Z1410,(R Z6698 u64 64),Z1410,Z1410⟩,Z2435,Z3690⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5499,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2615 113),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4418 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z750,Z5603,Z750,Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7412 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2720 113)⟩,⟨⟨Z172,(R (R Z4825 u63 63) u127 127),Z172,Z172⟩,⟨(R u24 Z1098 24),Z6074,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z7537,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,(R Z3049 u124 124)⟩,⟨⟨Z347,(R Z5095 u106 106),Z347,Z347⟩,⟨Z1323,Z6378,Z1323,Z1323⟩,(R u60 Z2248 60),Z3467⟩,⟨⟨Z545,(R Z5329 u84 84),Z545,Z545⟩,⟨Z1440,Z6811,Z1440,Z1440⟩,(R u113 Z2513 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4650 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,(R (R Z5701 u63 63) u127 127),Z907,Z907⟩,⟨(R Z1787 u39 39),(R (R Z7446 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u126 (R u102 Z2780 102) 126)⟩,⟨⟨(R u65 Z226 65),(R (R Z4897 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1155 24),Z6158,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2052 u38 38) u39 39),Z7718,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5156 u63 63) u127 127),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1354,Z6510,Z1354,Z1354⟩,(R (R Z2289 u106 106) u124 124),Z3570⟩,⟨⟨Z569,(R (R Z5375 u84 84) u106 106),Z569,Z569⟩,⟨(R u93 Z1487 93),Z7054,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2532 49),Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4752 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z984 u84 84),Z5775,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1825,(R (R Z7469 u16 16) u80 80),Z1825,Z1825⟩,(R u24 Z2850 24)⟩,⟨⟨Z284,(R (R Z4965 u63 63) u127 127),Z284,Z284⟩,⟨(R u24 Z1204 24),Z6258,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2160,Z3323⟩,⟨⟨Z472,Z5208,Z472,Z472⟩,⟨Z1391,Z6594,Z1391,Z1391⟩,(R u45 Z2330 45),Z3633⟩,⟨⟨Z601,(R (R Z5442 u63 63) u127 127),Z601,Z601⟩,⟨(R u93 Z1529 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2587 49),(R Z4095 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4788 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1003,Z5994,Z1003,Z1003⟩,⟨Z1847,Z7495,Z1847,Z1847⟩,(R u113 Z2934 113)⟩,⟨⟨Z328,(R (R Z5046 u63 63) u127 127),Z328,Z328⟩,⟨(R u24 Z1221 24),(R (R Z6323 u16 16) u80 80),(R u24 Z1221 24),(R u24 Z1221 24)⟩,Z2224,Z3417⟩,⟨⟨(R Z510 u106 106),Z5264,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1414,(R (R Z6733 u16 16) u80 80),Z1414,Z1414⟩,(R (R Z2459 u16 16) u64 64),Z3710⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5522,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z7309,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2628,(R Z4258 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4467 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),Z5613,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7421 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2757 u38 38)⟩,⟨⟨Z180,(R (R Z4837 u63 63) u127 127),Z180,Z180⟩,⟨Z1127,Z6094,Z1127,Z1127⟩,⟨(R u103 Z2020 103),Z7548,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u60 Z3056 60)⟩,⟨⟨Z357,Z5110,Z357,Z357⟩,⟨Z1330,(R Z6398 u64 64),Z1330,Z1330⟩,(R u60 Z2254 60),Z3493⟩,⟨⟨Z551,(R (R (R Z5339 u63 63) u84 84) u127 127),Z551,Z551⟩,⟨(R Z1462 u124 124),Z6850,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2517 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4672 u63 63) u106 106) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z932 u84 84),(R (R Z5716 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1797 103),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u103 Z2816 103)⟩,⟨⟨Z255,Z4915,Z255,Z255⟩,⟨Z1187,Z6178,Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z7757,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u1 Z408 1),Z5179,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,(R Z6538 u104 104),Z1358,Z1358⟩,(R (R Z2294 u106 106) u124 124),Z3589⟩,⟨⟨Z579,(R (R Z5399 u84 84) u106 106),Z579,Z579⟩,⟨(R u93 Z1493 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2552 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4761 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z990 24),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1829,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1829,Z1829⟩,(R u24 Z2859 24)⟩,⟨⟨(R u102 Z288 102),(R (R Z4978 u63 63) u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1209 24),Z6282,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2197,Z3351⟩,⟨⟨Z478,(R Z5228 u106 106),Z478,Z478⟩,⟨Z1396,(R Z6614 u104 104),Z1396,Z1396⟩,(R u45 Z2383 45),Z3642⟩,⟨⟨Z611,Z5460,Z611,Z611⟩,⟨(R u126 (R u93 Z1533 93) 126),Z7204,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2591 49),(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4795 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1007 24),Z6018,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1854,Z7517,Z1854,Z1854⟩,(R u60 Z2962 60)⟩,⟨⟨Z332,Z5059,Z332,Z332⟩,⟨(R u29 Z1255 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2232,Z3428⟩,⟨⟨Z516,(R Z5292 u106 106),Z516,Z516⟩,⟨Z1419,(R (R Z6780 u16 16) u80 80),Z1419,Z1419⟩,(R (R (R Z2483 u80 80) u104 104) u110 110),Z3718⟩,⟨⟨(R Z694 u16 16),Z5538,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u60 Z2648 60),(R Z4294 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4365 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z720 u80 80) u110 110),Z5573,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1645,(R (R Z7404 u16 16) u80 80),Z1645,Z1645⟩,(R (R Z2676 u84 84) u124 124)⟩,⟨⟨Z159,Z4802,Z159,Z159⟩,⟨(R u93 Z1070 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u104 104),Z7526,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u60 Z3009 60)⟩,⟨⟨Z340,(R (R Z5081 u84 84) u106 106),Z340,Z340⟩,⟨(R u93 Z1293 93),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2239,Z3454⟩,⟨⟨Z531,(R (R Z5309 u63 63) u127 127),Z531,Z531⟩,⟨(R u60 Z1426 60),(R (R Z6786 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 Z2502 49),Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4549 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5649 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1735 u38 38),(R (R Z7437 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u126 Z2771 126)⟩,⟨⟨(R Z190 u84 84),Z4862,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1142 u88 88),Z6118,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R Z7606 u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R u60 Z3067 60)⟩,⟨⟨Z366,(R (R Z5126 u63 63) u127 127),Z366,Z366⟩,⟨Z1344,Z6426,Z1344,Z1344⟩,Z2260,Z3501⟩,⟨⟨Z560,(R Z5353 u84 84),Z560,Z560⟩,⟨(R u29 Z1472 29),(R (R Z6932 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2524 49),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4719 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z957,(R (R Z5742 u63 63) u127 127),Z957,Z957⟩,⟨Z1818,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1818,Z1818⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z270 u38 38),(R Z4939 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1195 u88 88),(R Z6202 u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2150,(R Z7805 u104 104),Z2150,Z2150⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z446 65),(R Z5194 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,Z6562,Z1368,Z1368⟩,(R u45 Z2304 45),Z3614⟩,⟨⟨Z589,(R (R (R Z5411 u63 63) u84 84) u127 127),Z589,Z589⟩,⟨(R u29 Z1502 29),Z7089,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2557 113),Z3994⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4770,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z996 24),(R (R Z5865 u63 63) u127 127),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1834,(R (R Z7484 u16 16) u80 80),Z1834,Z1834⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u102 Z293 102),(R (R Z5001 u63 63) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1214 24),(R (R Z6306 u16 16) u80 80),(R u24 Z1214 24),(R u24 Z1214 24)⟩,Z2211,Z3373⟩,⟨⟨Z496,(R (R Z5246 u63 63) u127 127),Z496,Z496⟩,⟨Z1407,Z6658,Z1407,Z1407⟩,(R u109 (R u103 Z2419 103) 109),Z3651⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5493 u63 63) u106 106) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2612 113),(R Z4190 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4382,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),(R (R Z5583 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7408 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R Z2680 u84 84) u124 124)⟩,⟨⟨Z165,(R Z4819 u106 106),Z165,Z165⟩,⟨(R u93 Z1083 93),Z6062,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u104 104),Z7533,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u103 Z344 103),Z5088,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1310,Z6366,Z1310,Z1310⟩,Z2243,Z3462⟩,⟨⟨Z542,(R Z5321 u84 84),Z542,Z542⟩,⟨(R u60 Z1431 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u113 Z2509 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4567,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R (R Z5671 u63 63) u127 127),Z894,Z894⟩,⟨(R Z1762 u106 106),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u102 Z2776 102)⟩,⟨⟨Z194,(R Z4885 u106 106),Z194,Z194⟩,⟨(R Z1147 u88 88),Z6142,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2047,Z7692,Z2047,Z2047⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5143,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,(R Z6446 u64 64),Z1348,Z1348⟩,Z2275,Z3547⟩,⟨⟨Z565,(R Z5367 u84 84),Z565,Z565⟩,⟨(R u93 Z1484 93),Z6952,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2529 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4744 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,(R Z5770 u106 106),Z979,Z979⟩,⟨Z1822,(R (R (R Z7466 u16 16) u80 80) u104 104),Z1822,Z1822⟩,(R u24 Z2844 24)⟩,⟨⟨Z281,(R Z4948 u84 84),Z281,Z281⟩,⟨(R Z1199 u88 88),Z6238,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2157,Z3319⟩,⟨⟨Z465,(R (R Z5201 u84 84) u106 106),Z465,Z465⟩,⟨Z1381,Z6578,Z1381,Z1381⟩,(R u109 Z2321 109),Z3619⟩,⟨⟨Z595,Z5427,Z595,Z595⟩,⟨(R u29 Z1508 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2577 49),(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4784 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1000 24),Z5974,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1838,Z7490,Z1838,Z1838⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z322 u39 39),(R (R Z5020 u63 63) u127 127),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u24 Z1218 24),(R (R Z6315 u16 16) u80 80),(R u24 Z1218 24),(R u24 Z1218 24)⟩,Z2220,Z3385⟩,⟨⟨(R Z507 u106 106),(R (R Z5257 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1411,(R Z6710 u64 64),Z1411,Z1411⟩,Z2446,Z3691⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5502 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2616 113),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4419 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),Z5604,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨Z174,Z4827,Z174,Z174⟩,⟨(R u24 Z1107 24),Z6078,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z7538 u64 64),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z353,(R (R Z5101 u63 63) u127 127),Z353,Z353⟩,⟨Z1327,Z6386,Z1327,Z1327⟩,Z2249,Z3488⟩,⟨⟨Z546,(R Z5330 u84 84),Z546,Z546⟩,⟨Z1442,(R Z6840 u104 104),Z1442,Z1442⟩,(R u113 Z2514 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4651 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,(R (R Z5704 u63 63) u127 127),Z927,Z927⟩,⟨(R Z1788 u39 39),(R (R Z7447 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨(R u65 Z232 65),(R (R Z4900 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1158 24),Z6162,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z7732 u64 64),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5172 u106 106),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1355,Z6518,Z1355,Z1355⟩,(R (R Z2291 u106 106) u124 124),Z3572⟩,⟨⟨Z573,(R Z5376 u84 84),Z573,Z573⟩,⟨(R u93 Z1489 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2549 113),Z3861⟩⟩,⟨⟨⟨Z88,Z4754,Z88,Z88⟩,⟨(R Z985 u84 84),(R (R Z5782 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1826,(R (R Z7470 u16 16) u80 80),Z1826,Z1826⟩,Z2852⟩,⟨⟨Z285,Z4968,Z285,Z285⟩,⟨(R u24 Z1205 24),(R Z6262 u104 104),(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z2162,Z3328⟩,⟨⟨Z475,Z5217,Z475,Z475⟩,⟨Z1392,(R Z6598 u64 64),Z1392,Z1392⟩,(R u45 Z2333 45),Z3635⟩,⟨⟨Z605,(R (R Z5453 u63 63) u127 127),Z605,Z605⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z7197 u16 16) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u49 Z2588 49),(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4789 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,(R Z5998 u104 104),Z1004,Z1004⟩,⟨Z1848,Z7513,Z1848,Z1848⟩,(R u113 Z2939 113)⟩,⟨⟨Z329,(R (R Z5050 u63 63) u127 127),Z329,Z329⟩,⟨(R u24 Z1224 24),(R (R Z6326 u16 16) u80 80),(R u24 Z1224 24),(R u24 Z1224 24)⟩,Z2225,Z3422⟩,⟨⟨(R Z511 u106 106),(R (R Z5267 u63 63) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1415,(R (R Z6749 u16 16) u80 80),Z1415,Z1415⟩,(R (R Z2460 u16 16) u64 64),Z3712⟩,⟨⟨Z671,(R (R Z5531 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1582 93),Z7311,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u60 Z2633 60),(R Z4270 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4468 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,(R (R Z5616 u63 63) u127 127),Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u126 Z2762 126)⟩,⟨⟨Z182,(R (R Z4848 u63 63) u127 127),Z182,Z182⟩,⟨Z1128,(R Z6098 u64 64),Z1128,Z1128⟩,⟨(R u103 Z2021 103),Z7549,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u24 Z359 24),Z5111,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1333,Z6410,Z1333,Z1333⟩,Z2255,Z3495⟩,⟨⟨Z555,(R Z5341 u84 84),Z555,Z555⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6856 u104 104),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2518 113),Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4691 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z933 u84 84),(R Z5733 u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1798 103),(R (R Z7454 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2817⟩,⟨⟨Z261,(R (R Z4920 u63 63) u127 127),Z261,Z261⟩,⟨Z1190,Z6182,Z1190,Z1190⟩,⟨(R u109 Z2121 109),(R Z7769 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨⟨Z429,(R (R Z5182 u63 63) u127 127),Z429,Z429⟩,⟨Z1359,Z6542,Z1359,Z1359⟩,(R u45 Z2297 45),Z3591⟩,⟨⟨Z580,(R (R (R (R Z5402 u63 63) u84 84) u106 106) u127 127),Z580,Z580⟩,⟨(R u93 Z1494 93),Z7082,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2553 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,(R (R (R Z5846 u63 63) u106 106) u127 127),Z992,Z992⟩,⟨Z1830,(R (R Z7476 u16 16) u80 80),Z1830,Z1830⟩,Z2867⟩,⟨⟨(R u102 Z289 102),Z4979,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1210 24),(R Z6290 u64 64),(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z2198,Z3352⟩,⟨⟨Z483,(R (R Z5234 u63 63) u127 127),Z483,Z483⟩,⟨Z1400,(R Z6618 u104 104),Z1400,Z1400⟩,(R u45 Z2386 45),Z3644⟩,⟨⟨(R Z612 u80 80),(R (R Z5463 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1534 93),Z7208,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2602 113),Z4134⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4798 u63 63) u84 84) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1008 24),(R Z6026 u64 64),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1858,Z7519,Z1858,Z1858⟩,(R u126 Z2979 126)⟩,⟨⟨(R u103 Z333 103),Z5060,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1281 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2235,Z3433⟩,⟨⟨Z518,(R (R (R Z5297 u63 63) u106 106) u127 127),Z518,Z518⟩,⟨(R u60 Z1420 60),(R (R Z6782 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R (R Z2485 u80 80) u104 104) u110 110),Z3719⟩,⟨⟨(R Z695 u16 16),(R (R Z5541 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1604 u127 127),(R (R Z7400 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2651,(R Z4298 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4366 u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z5576 u63 63) u127 127),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7405 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2677 u84 84)⟩,⟨⟨Z162,Z4809,Z162,Z162⟩,⟨(R u93 Z1076 93),Z6046,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u104 104),Z7528,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z3025 u63 63)⟩,⟨⟨(R u103 Z341 103),(R Z5083 u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),Z6350,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2240,Z3456⟩,⟨⟨Z536,(R Z5313 u84 84),Z536,Z536⟩,⟨Z1427,(R (R Z6787 u16 16) u80 80),Z1427,Z1427⟩,(R u113 Z2506 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4550 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5658,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R (R Z7438 u16 16) u80 80),Z1736,Z1736⟩,Z2773⟩,⟨⟨(R Z191 u84 84),Z4863,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1143 u88 88),Z6130,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z7612,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u24 Z369 24),(R Z5131 u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1345,Z6434,Z1345,Z1345⟩,(R u60 Z2261 60),Z3505⟩,⟨⟨Z561,(R Z5357 u84 84),Z561,Z561⟩,⟨(R u29 Z1475 29),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2525 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4720 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z959,(R (R Z5746 u63 63) u127 127),Z959,Z959⟩,⟨Z1819,(R (R (R Z7462 u16 16) u80 80) u104 104),Z1819,Z1819⟩,(R u103 Z2832 103)⟩,⟨⟨Z275,(R Z4941 u84 84),Z275,Z275⟩,⟨(R Z1196 u88 88),Z6206,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2151,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z447 65),(R Z5196 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R Z6566 u64 64),Z1369,Z1369⟩,(R u45 Z2305 45),Z3615⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5414 u63 63) u84 84) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1503 29),Z7092,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2558 113),Z3996⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4772,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z997,Z5954,Z997,Z997⟩,⟨Z1835,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1835,Z1835⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z294,(R Z5005 u106 106),Z294,Z294⟩,⟨(R u24 Z1215 24),(R (R Z6310 u16 16) u80 80),(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2212,Z3375⟩,⟨⟨Z497,Z5247,Z497,Z497⟩,⟨Z1408,Z6690,Z1408,Z1408⟩,(R u109 Z2421 109),Z3656⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5495,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2613 113),Z4213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4402,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z5587,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7409 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2682 49)⟩,⟨⟨Z166,Z4821,Z166,Z166⟩,⟨Z1091,Z6066,Z1091,Z1091⟩,⟨(R u102 Z1969 102),Z7534,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u103 Z345 103),Z5089,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1321,Z6374,Z1321,Z1321⟩,(R u60 Z2245 60),Z3463⟩,⟨⟨Z543,(R Z5322 u84 84),Z543,Z543⟩,⟨(R u60 Z1432 60),Z6799,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2510 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4587 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z904,(R (R (R Z5692 u63 63) u106 106) u127 127),Z904,Z904⟩,⟨Z1765,(R (R Z7444 u16 16) u80 80),Z1765,Z1765⟩,(R u126 (R u102 Z2777 102) 126)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4888 u63 63) u106 106) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z6146,Z1148,Z1148⟩,⟨Z2048,(R Z7706 u104 104),Z2048,Z2048⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5144,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1349,Z6494,Z1349,Z1349⟩,Z2277,Z3564⟩,⟨⟨Z567,(R Z5369 u84 84),Z567,Z567⟩,⟨(R u93 Z1485 93),Z7017,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2530 49),Z3856⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4750 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,(R (R (R Z5773 u63 63) u106 106) u127 127),Z980,Z980⟩,⟨Z1823,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z1823,Z1823⟩,Z2846⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4951 u63 63) u84 84) u127 127),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1202 24),Z6242,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2158,Z3320⟩,⟨⟨Z466,(R Z5204 u84 84),Z466,Z466⟩,⟨Z1383,Z6586,Z1383,Z1383⟩,(R u109 Z2324 109),Z3620⟩,⟨⟨Z599,(R (R Z5430 u63 63) u127 127),Z599,Z599⟩,⟨(R u93 Z1527 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2578 49),(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4785 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1001 24),Z5978,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1840,Z7492,Z1840,Z1840⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z323 u39 39),(R Z5036 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1219 24),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z2222,Z3388⟩,⟨⟨(R Z508 u106 106),(R Z5261 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1412,(R (R Z6716 u16 16) u80 80),Z1412,Z1412⟩,(R Z2457 u16 16),Z3707⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5505 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2617 113),(R Z4254 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4420 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z772 u80 80),(R (R Z5607 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7416 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2734⟩,⟨⟨Z176,Z4828,Z176,Z176⟩,⟨(R u24 Z1108 24),Z6086,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z7546,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,(R u60 Z3054 60)⟩,⟨⟨Z354,Z5104,Z354,Z354⟩,⟨Z1328,Z6390,Z1328,Z1328⟩,(R u60 Z2252 60),Z3489⟩,⟨⟨Z548,(R Z5334 u84 84),Z548,Z548⟩,⟨Z1445,(R Z6848 u104 104),Z1445,Z1445⟩,(R u113 Z2515 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4669 u63 63) u106 106) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z930 u84 84),(R Z5710 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1789,(R (R Z7450 u16 16) u80 80),Z1789,Z1789⟩,(R Z2809 u63 63)⟩,⟨⟨(R Z244 u101 101),(R Z4905 u84 84),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1167,Z6170,Z1167,Z1167⟩,⟨(R Z2055 u39 39),(R Z7745 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u126 Z3199 126)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5174 u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1356,Z6522,Z1356,Z1356⟩,(R (R Z2292 u106 106) u124 124),Z3575⟩,⟨⟨Z574,(R Z5378 u84 84),Z574,Z574⟩,⟨(R u93 Z1490 93),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2550 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4755,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z986 u84 84),(R (R Z5785 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1827,(R (R Z7471 u16 16) u80 80),Z1827,Z1827⟩,(R u24 Z2853 24)⟩,⟨⟨(R u102 Z286 102),(R Z4972 u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1206 24),Z6270,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2189,Z3333⟩,⟨⟨Z476,(R (R Z5221 u63 63) u127 127),Z476,Z476⟩,⟨Z1394,(R Z6602 u104 104),Z1394,Z1394⟩,(R u45 Z2336 45),Z3639⟩,⟨⟨Z606,(R Z5457 u106 106),Z606,Z606⟩,⟨(R u93 Z1531 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2589 49),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4792 u84 84) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z6006,Z1005,Z1005⟩,⟨Z1852,Z7515,Z1852,Z1852⟩,(R Z2942 u125 125)⟩,⟨⟨(R u103 Z330 103),(R (R Z5053 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1226 24),(R (R Z6327 u16 16) u80 80),(R u24 Z1226 24),(R u24 Z1226 24)⟩,Z2229,Z3424⟩,⟨⟨Z512,Z5271,Z512,Z512⟩,⟨Z1416,(R Z6756 u104 104),Z1416,Z1416⟩,(R (R Z2461 u16 16) u64 64),Z3715⟩,⟨⟨(R Z692 u16 16),(R Z5535 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1590 93),Z7313,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u60 Z2645 60),(R Z4274 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4511 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7434 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2764⟩,⟨⟨Z185,Z4855,Z185,Z185⟩,⟨Z1138,Z6106,Z1138,Z1138⟩,⟨(R u103 Z2022 103),Z7550,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z3061 60)⟩,⟨⟨Z360,(R (R Z5114 u63 63) u127 127),Z360,Z360⟩,⟨Z1335,Z6414,Z1335,Z1335⟩,(R u60 Z2256 60),Z3496⟩,⟨⟨Z556,(R Z5342 u84 84),Z556,Z556⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6857 u104 104),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u113 Z2519 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4692 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R Z5734 u106 106),Z934,Z934⟩,⟨(R u103 Z1808 103),(R (R Z7455 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2819 103)⟩,⟨⟨Z264,Z4927,Z264,Z264⟩,⟨Z1191,Z6190,Z1191,Z1191⟩,⟨(R u109 Z2122 109),(R Z7770 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z5186 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z6546,Z1360,Z1360⟩,(R u45 Z2298 45),Z3593⟩,⟨⟨Z581,(R Z5404 u84 84),Z581,Z581⟩,⟨(R u93 Z1496 93),Z7085,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2554 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4767 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z993,(R (R (R Z5849 u63 63) u106 106) u127 127),Z993,Z993⟩,⟨Z1831,(R (R Z7477 u16 16) u80 80),Z1831,Z1831⟩,Z2868⟩,⟨⟨Z290,Z4980,Z290,Z290⟩,⟨(R u24 Z1211 24),(R (R Z6294 u16 16) u80 80),(R u24 Z1211 24),(R u24 Z1211 24)⟩,Z2199,Z3353⟩,⟨⟨Z486,Z5237,Z486,Z486⟩,⟨Z1401,(R (R Z6626 u64 64) u104 104),Z1401,Z1401⟩,(R u45 Z2395 45),Z3645⟩,⟨⟨(R Z614 u80 80),(R (R Z5472 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7265 u104 104),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2603 113),(R Z4164 u106 106)⟩⟩,⟨⟨⟨Z141,Z4799,Z141,Z141⟩,⟨Z1009,Z6030,Z1009,Z1009⟩,⟨Z1859,Z7522,Z1859,Z1859⟩,(R u126 Z2990 126)⟩,⟨⟨Z334,Z5062,Z334,Z334⟩,⟨(R u93 Z1286 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2236,Z3434⟩,⟨⟨Z519,Z5299,Z519,Z519⟩,⟨(R u60 Z1422 60),(R (R Z6783 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R (R (R Z2487 u80 80) u104 104) u110 110),Z3724⟩,⟨⟨Z696,Z5545,Z696,Z696⟩,⟨Z1606,(R (R Z7401 u16 16) u80 80),Z1606,Z1606⟩,Z2660,(R (R (R Z4310 u63 63) u84 84) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24353 ok24353)
