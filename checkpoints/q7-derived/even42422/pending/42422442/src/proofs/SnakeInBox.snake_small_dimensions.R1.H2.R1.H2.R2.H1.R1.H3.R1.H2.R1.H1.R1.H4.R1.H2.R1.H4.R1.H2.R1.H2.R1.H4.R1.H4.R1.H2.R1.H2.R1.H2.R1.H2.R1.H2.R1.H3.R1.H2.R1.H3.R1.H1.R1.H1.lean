import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s34662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 134155988795472) (lf 57349)) (node (lf 100617059360903) (lf 8264961079325340647440) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906360) (lf 747682760361295894) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 747675608838094862) (lf 1925315) (lf 1925315))) (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169894) (lf 138550008840236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679563) (lf 138003205521456) (lf 1679563) (lf 1679563)) (node (lf 139104396091627) (lf 1044953870872805398) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5435957263) (lf 1080953530431176720) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 7896107278036934131756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832836805) (lf 129757942603884) (lf 14832836805) (lf 14832836805)) (node (lf 16577896691) (lf 1062977066414997540) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346057) (lf 1080959579020197934) (lf 48929945346057) (lf 48929945346057)) (node (lf 499763) (lf 698139315229851656) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 127552476282888) (lf 1827037) (lf 1827037)) (node (lf 14093884496544365527102) (lf 1107994367903711280) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204363) (lf 3424565) (lf 140753999036534) (lf 1204363)) (node (lf 3825606665) (lf 109961363914776) (lf 3825606665) (lf 3825606665)) (node (lf 15369576645) (lf 828752501791981604) (lf 15369576645) (lf 15369576645)) (node (lf 15906676933) (lf 8707601874500905631764) (lf 15906676933) (lf 15906676933))) (node (node (lf 900803498022609030) (lf 3178861) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941189365777) (lf 117659824472116) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629957) (lf 127555698122808) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 8781397866791225835556) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731948684) (lf 11678277678) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407855638) (lf 8265042160611307880494) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8707493781512778776584) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 1062940778772693030) (lf 8523800663) (lf 8523800663))) (node (node (lf 119309428007063) (lf 1144021519950659638) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466523) (lf 138004279656456) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 7305577262904345001996) (lf 6510321741) (lf 6510321741)) (node (lf 141304358904001) (lf 1108016358136594480) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 7084360455804573614104) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430036103) (lf 1130538757407031332) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 9003074038853966594068) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787531) (lf 3252619) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (node (lf 130855441318030) (lf 1071964473856475204) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194343) (lf 7305739405685070168100) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 13691805772) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 8265042165009354391606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 8707601867903835865096) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913337) (lf 1044943976341749798) (lf 7986913337) (lf 7986913337))) (node (node (lf 204817) (lf 1144037461594194016) (lf 204817) (lf 204817)) (node (lf 12685058221) (lf 828747552983023628) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 1062926485121531916) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 9076861034940148318264) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 9298077831044803428376) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147973) (lf 1062940781927301158) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 9076545764274534137878) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 3359103) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864341) (lf 131955757547606) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078755344) (lf 15570526288) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1657386792662171728) (lf 1044943976207532068) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118209782161559) (lf 783720904101576748) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543157) (lf 8265060189303468556360) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 74772159791112) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347548) (lf 972878680487821360) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351717) (lf 98965710602256) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 828747553117241358) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668568) (lf 1153051256375050252) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326223) (lf 127556637032518) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286731) (lf 3424553) (lf 140753326932048) (lf 286731)) (node (lf 1035923583015338118) (lf 8855337954478412857360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 1130511268676403222) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1107963581577953294) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218744414351) (lf 105564793733166) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663115) (lf 138004547862576) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 140753058840598) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361882121) (lf 10939990040) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857884217955877012) (lf 8855355984270085161004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564237461) (lf 138005085749364) (lf 14564237461) (lf 14564237461)) (node (lf 16309182643) (lf 140753058955300) (lf 16309182643) (lf 16309182643))) (node (node (lf 5972893717) (lf 864790095440904244) (lf 5972893717) (lf 5972893717)) (node (lf 417835) (lf 747682759421771784) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 1044953869933281288) (lf 1810587) (lf 1810587)) (node (lf 141304358953151) (lf 129749620490288) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 1333096279248764936) (lf 131951596797976) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 8412634141899923931268) (lf 891802896575283236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 7305793440084505690132) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3162479) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 139650057355316) (lf 7583703087) (lf 7583703087)) (node (lf 1062970472097464516) (lf 1071957876786708536) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298226494919463764140) (lf 828752495148138532) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 12080144436) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 8855446057362144362542) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003799) (lf 7305577260705321746440) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 7231952430489609371686) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119309428007049) (lf 1080969474624847936) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056347) (lf 1130534357481406472) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 7305586270103599759372) (lf 15101305037) (lf 15101305037)) (node (lf 141304224555201) (lf 7305793459875714990136) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723173) (lf 8264961083723387158552) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166964805) (lf 91269867372582) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 6789140491931134230550) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 112163608428616) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 138001997496390) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 8707691955289546227748) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147957909) (lf 15033720928) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 8265105215404137693238) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 6789149491433807593480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206716105818168) (lf 140748629082150) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 794641) (lf 83572547584016) (lf 794641) (lf 794641)) (node (lf 1564735) (lf 972862741059141644) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 1044936278015410188) (lf 2089183) (lf 2089183)) (node (lf 3482023) (lf 8707755023276515573828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3178833) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674252) (lf 8855446045267516456984) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147913) (lf 1130537658029604902) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 1107967979624464406) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 3473791) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 138553498501216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761491) (lf 130852286480464) (lf 1761491) (lf 1761491)) (node (lf 1657386792527724592) (lf 1153030367264423972) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 963853893275631750) (lf 864785697394393132) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362543129) (lf 9298167929425630068808) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509721) (lf 140746615554056) (lf 123709622509721) (lf 123709622509721)) (node (lf 114852565098911132447113276) (lf 1098979471933243440) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044026257412) (lf 112159850332176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 140754333843470) (lf 17114325167) (lf 17114325167)) (node (lf 843811) (lf 738668407435853838) (lf 843811) (lf 843811)) (node (lf 3277079) (lf 8707836089169320017990) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 9076861052532334362712) (lf 1138821)) (node (lf 3825524773) (lf 8265105194513416765456) (lf 3825524773) (lf 3825524773)) (node (lf 1728707) (lf 1130538756467507222) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1071934784022380558) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (node (lf 855780147877691534) (lf 123156980039726) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388872717) (lf 138005219033136) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 747687701318516772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288473609) (lf 783715955561054232) (lf 3288473609) (lf 3288473609)) (node (lf 31339772698647) (lf 9298167914032467279916) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482261) (lf 1071986464089030764) (lf 16443482261) (lf 16443482261)) (node (lf 16980549875) (lf 9076897052742051069988) (lf 16980549875) (lf 16980549875))) (node (node (lf 5972893705) (lf 1144013272338382900) (lf 5972893705) (lf 5972893705)) (node (lf 1548459) (lf 1130504670667014152) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 140753058725896) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106302) (lf 127557845057584) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 7527046284777389129752) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 127554355945508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 891794095449096212) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3309935) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288702993) (lf 117659958689846) (lf 3288702993) (lf 3288702993)) (node (lf 1062970472097415308) (lf 107762542051396) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856897071) (lf 972867685371478052) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 12885426211) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8264961099116549947444) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 8707538817509052563464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 8707691956389057855526) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7969822186296669536392) (lf 963880282359513160) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575917) (lf 698136016963354636) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 7305649320498383061004) (lf 16980353229) (lf 16980353229)) (node (lf 1157564759124213952) (lf 891813886658396216) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 90673421184014633310388236) (lf 8855301930079440338968) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166964745) (lf 882796796832153638) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 7969732112650693017622) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 138004280164422) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911023) (lf 1153022670682914852) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691192343) (lf 16107044931) (lf 3691192343) (lf 3691192343)) (node (lf 3825655861) (lf 9371954895824997842998) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 1071984265803972646) (lf 1024123) (lf 1024123))) (node (node (lf 6510092313) (lf 7084234350616960499728) (lf 6510092313) (lf 6510092313)) (node (lf 8523358271) (lf 1130533258238197772) (lf 8523358271) (lf 8523358271)) (node (lf 6510288977) (lf 8707745985290935238668) (lf 6510288977) (lf 6510288977)) (node (lf 3227913) (lf 1107993268392165444) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 98967589650476) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906121) (lf 101163324604464) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 1044936278686498838) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 9664225296) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 139654889193596) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 17181139024) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 1071946878650286116) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 963870385950048390) (lf 1080971124496269356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974297) (lf 8855446073854818779212) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564270233) (lf 1044936277746974728) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345131196) (lf 107757508788272) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 810742502000967812) (lf 138548129792016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 85222083657748) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 738668409583337486) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 140753059233862) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 140753327947884) (lf 1138823)) (node (lf 3825524745) (lf 95667712540696) (lf 3825524745) (lf 3825524745)) (node (lf 97926681079912863791333380) (lf 1130494776941264932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1153052356020912142) (lf 16443580645) (lf 16443580645))) (node (node (lf 684626317392527492) (lf 3195235) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1071961176664227982) (lf 100067638165556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947084) (lf 1130511270958104632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 747687703466000420) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79724190736521) (lf 1134996726496591896) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258007) (lf 7084369475098456277038) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269854691476) (lf 140753998405750) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549813) (lf 882796790993518630) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715094462613) (lf 1008906383028650038) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 85221278613512) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 6051171644292049518604) (lf 2056395) (lf 2056395)) (node (lf 141304359002353) (lf 135255500439600) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 6641611576436974796824) (lf 15772016811) (lf 15772016811)) (node (lf 15503794375) (lf 1071946881670430756) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 1062930883168305172) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797105876965343236) (lf 3441009) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583834161) (lf 139650191573046) (lf 7583834161) (lf 7583834161)) (node (lf 16040648847) (lf 127556503429188) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735787) (lf 1098968476816900132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1243006692703223812) (lf 13423108168) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802505322663) (lf 8265060178308352278580) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881991) (lf 7305649318299359805448) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050111280234678) (lf 7305793449980110340134) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1269899) (lf 1080976073842098252) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 747682759690207244) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 747674509326467084) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 1062950674377605176) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 8855337958876459368472) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852041) (lf 137999850012710) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461640) (lf 9002749780780306956310) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 131955086458956) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192721) (lf 1130538759688732742) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 1044942876695887908) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615582834835) (lf 16913031292) (lf 100615582834835) (lf 100615582834835)) (node (lf 466999) (lf 9298077853035035983936) (lf 466999) (lf 466999)) (node (lf 6510288969) (lf 1153012773199069192) (lf 6510288969) (lf 6510288969)) (node (lf 2089211) (lf 9076897053841562697766) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 8855121781696298680336) (lf 1351843) (lf 1351843)) (node (lf 516143) (lf 738675560569667598) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 1071933684510752780) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244301) (lf 1099005865581510724) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 112161729380396) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874296258696) (lf 108862053597232) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 8707754997987748134934) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140973577) (lf 810737552788455440) (lf 1140973577) (lf 1140973577)) (node (lf 101716973625493) (lf 8264952087519248678956) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352149) (lf 1130533263338471512) (lf 14564352149) (lf 14564352149)) (node (lf 140753663541484) (lf 1044953871812329508) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 48929945346069) (lf 810743601377476654) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717040857240) (lf 9372026971011221946454) (lf 101717040857240) (lf 101717040857240)) (node (lf 761939) (lf 9076680864566774104072) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 140750642249776) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113556504708) (lf 8264916043329066860560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 138004279754772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 8781388847497343172622) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 1108004263508508752) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 135255500439632) (lf 90117)) (node (lf 127005875364007) (lf 8265006115321614434320) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 85222217875478) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1153012773601722382) (lf 1925283) (lf 1925283))) (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (node (lf 91277957880799342247591950) (lf 139649520484396) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772262603) (lf 15570526256) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 8707836062781040951318) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44533509398543) (lf 1080971122617221136) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424759972) (lf 8265042159511796252716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482329) (lf 138004548878444) (lf 16443482329) (lf 16443482329)) (node (lf 16443662547) (lf 1071984265669754916) (lf 16443662547) (lf 16443662547))) (node (node (lf 48932092846103) (lf 1135002774548742190) (lf 48932092846103) (lf 48932092846103)) (node (lf 499755) (lf 698140414741495816) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 1062924286098538504) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 140750776483888) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3473717) (lf 9076870070726705397868) (lf 1335435)) (node (lf 1333096279248781348) (lf 112160387203096) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 13490495621) (lf 1130504672546062372) (lf 13490495621) (lf 13490495621)) (node (lf 15906676901) (lf 828743700665794580) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803498022609028) (lf 3195245) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 62125695688749) (lf 123157382692916) (lf 62125695688749) (lf 62125695688749)) (node (lf 121509793800333) (lf 138004280049720) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 9002758795676143108132) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731948680) (lf 11677491246) (lf 9731948680) (lf 9731948680)) (node (lf 93696104703966975552176150) (lf 9371846805035894243374) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254343) (lf 1044913188002447368) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800631) (lf 1098969576328527910) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094446217) (lf 918839888039215168) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 1062934733338279944) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 666609716033650700) (lf 8389402717) (lf 8389402717)) (node (lf 141304358772929) (lf 140753461166128) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 7896017195049270280216) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 140748495478820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 9076861015148939018260) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 3375481) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557187603) (lf 131954281152576) (lf 3557187603) (lf 3557187603)) (node (lf 130856783528078) (lf 1107993270875504708) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192058031) (lf 828752496758816804) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147925139) (lf 14362001475) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 8855337975369133785142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 9002749773083725561864) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986683961) (lf 127554489548838) (lf 7986683961) (lf 7986683961))) (node (node (lf 532505) (lf 1135039060579942512) (lf 532505) (lf 532505)) (node (lf 16980091061) (lf 882790748511567884) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 140746883989516) (lf 17114603743) (lf 17114603743)) (node (lf 3318163) (lf 1153051259327840312) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 9371864807339775852568) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 110514274869385) (lf 1130533259983028262) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261412394) (lf 828744798566744086) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731956875) (lf 3383707) (lf 9731956875) (lf 9731956875)) (node (lf 64324987297813) (lf 138552827412566) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078722576) (lf 16846225488) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1657386792662171696) (lf 8707755005684329529380) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 118209782145171) (lf 878297596391964716) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 8855355999663247949896) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 972852292208689160) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 127555697311792) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3557138469) (lf 100065222246416) (lf 3557138469) (lf 3557138469)) (node (lf 17114341567) (lf 127553751859214) (lf 17114341567) (lf 17114341567)) (node (lf 140752589652184) (lf 6051198666989325418510) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195157) (lf 1062958370958999622) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3457321) (lf 1062977069904658520) (lf 286739)) (node (lf 1035927981061849222) (lf 9371846788543219826704) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 127553751924758) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 140747018207246) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3375457) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384971431) (lf 109962840309806) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 138004682096688) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 9076861016248450646038) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288473613) (lf 10201096216) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 9371864818334892130348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449493) (lf 138005219967094) (lf 16443449493) (lf 16443449493)) (node (lf 9224480056519836713138) (lf 9003074047650059616292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 1008905283517022260) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751533025017898) (lf 85221278351368) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827027) (lf 8707836055084459556872) (lf 1827027) (lf 1827027)) (node (lf 141304358887647) (lf 130849266335792) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 138548666662936) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 90170356006948) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 882786896194338836) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3211631) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446959) (lf 105565330604086) (lf 62126769446959) (lf 62126769446959)) (node (lf 990904631520952460) (lf 140749837656120) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007367613317292) (lf 882795691481890852) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3422740499) (lf 12215148598) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 9298167915131978907694) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 666607517010395144) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 828753596270444582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 828746454143238280) (lf 1135012670153392192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 1107970729612066824) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 675616915288408076) (lf 16980386013) (lf 16980386013)) (node (lf 141303419248833) (lf 882806687403638840) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 9371765728147973521432) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 137999849750566) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 7231862349700968775702) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 117661166649416) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 972886381565771846) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 8781478931584518651940) (lf 17114718443) (lf 17114718443))) (node (node (lf 12147925125) (lf 15033172035) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558581) (lf 8855401025763917086774) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 7231871349203642138632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338862694456) (lf 1044953871946547238) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 794689) (lf 6346364587667236257808) (lf 794689) (lf 794689)) (node (lf 4362592311) (lf 127553751842828) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 8707691942095406694412) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 9076689904751377694788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 9371954879332323426328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 1130538757541249062) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 140747555078166) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3506559) (lf 11745222795) (lf 11745222795)) (node (lf 93091568007182266614972436) (lf 139653010145376) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1990867) (lf 138004682096720) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 972867685371740196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386017198226) (lf 918828892922937388) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 532537) (lf 9371954905720602493000) (lf 532537) (lf 532537)) (node (lf 119311441666201) (lf 7231952413996934955016) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304224719085) (lf 1107986671322202160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517413499013) (lf 117657408552976) (lf 99517413499013) (lf 99517413499013)) (node (lf 1144019871287656622) (lf 698140415546802196) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 106994141370981130044981282) (lf 6789140487533087719438) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 1062977068696698950) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1153051261475323992) (lf 1204357)) (node (lf 2617548809) (lf 8855401004873196158992) (lf 2617548809) (lf 2617548809)) (node (lf 1613893) (lf 140747555692566) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1044953870335934478) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499205) (lf 3490145) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176664260774) (lf 131953073193006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59929625501773) (lf 17181138992) (lf 59929625501773) (lf 59929625501773)) (node (lf 139104396091597) (lf 6789149506826970382372) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5435957257) (lf 810737553325326360) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508519) (lf 9371954890327439704108) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443285653) (lf 1108015261108060268) (lf 16443285653) (lf 16443285653)) (node (lf 16443662517) (lf 1153055656032239652) (lf 16443662517) (lf 16443662517))) (node (node (lf 5973155865) (lf 864791194952532022) (lf 5973155865) (lf 5973155865)) (node (lf 1548443) (lf 882790748243132424) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 9076861008551869251592) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 140751984590896) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 7895981166252251250712) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 138004279885860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 1044943975133790228) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 123157516910646) (lf 7583703085) (lf 7583703085)) (node (lf 13624729743) (lf 138001863278660) (lf 13624729743) (lf 13624729743)) (node (lf 69826572574767) (lf 127554355068964) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 12886237248) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 8265006135112823734324) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 738665108900970504) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310192311) (lf 9002839861568947552294) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878684850667656) (lf 1008916280780783688) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389140541) (lf 698140415009931276) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 738667310071709708) (lf 6510338135) (lf 6510338135)) (node (lf 9482770506746634698944) (lf 1044943977549709368) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 9298023787849274884120) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852101) (lf 1130511269750145062) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789388489) (lf 1044925283570057238) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918828891648401546) (lf 3375485) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308920467) (lf 139651399532616) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418129) (lf 1130533262130511942) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718383) (lf 7305793448880598712356) (lf 17114718383) (lf 17114718383))) (node (node (lf 5838675991) (lf 16107724912) (lf 5838675991) (lf 5838675991)) (node (lf 4362543159) (lf 9372026953419035902006) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 1044926382142177288) (lf 6510288983) (lf 6510288983)) (node (lf 1040507) (lf 140753058971686) (lf 1040507) (lf 1040507))) (node (node (lf 6510092305) (lf 7379382255796850196496) (lf 6510092305) (lf 6510092305)) (node (lf 4228309039) (lf 1071941932861472780) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 8707754992490189996044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 1044953873959813188) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 100067101294636) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874296258756) (lf 138001057775664) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722712141) (lf 1044942875756363798) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1140973581) (lf 13087408144) (lf 1140973581) (lf 1140973581)) (node (lf 134702322573477) (lf 7527055302971760164908) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 17181925456) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731837160) (lf 1098968476817162276) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1253401) (lf 1135001675037114412) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 9298167931624653324364) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622395033) (lf 8707691939896383438856) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445872513900345000124) (lf 972885277557686320) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1026919682631049378) (lf 139647641436176) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197744825) (lf 137998641790996) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 7969732108252646506510) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 9076861042636729712710) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 140753462165614) (lf 1204359)) (node (lf 3825606693) (lf 98966247473176) (lf 3825606693) (lf 3825606693)) (node (lf 11953940559313576148996) (lf 90170355744804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 8707538824106122330132) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3309923) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959233624260750) (lf 105565196386356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 1130512370469748792) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 7969741127546529169444) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724123619464) (lf 1144003925751349272) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633159703) (lf 8264961095818015064110) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070428668052) (lf 140754334695542) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443547829) (lf 91264834207782) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307280507029) (lf 1080963977066709046) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564827) (lf 137997836746760) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 639588116121894924) (lf 1663131) (lf 1663131)) (node (lf 141304359002337) (lf 17181769776) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 7084333434206809341976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512007) (lf 1130534359360454692) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 8707836061681529323540) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703057) (lf 109964048269376) (lf 7583703057) (lf 7583703057)) (node (lf 16040845455) (lf 138004280148036) (lf 16040845455) (lf 16040845455)) (node (lf 16175194347) (lf 1107975676205858852) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182836929063844724740) (lf 13422362691) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 8855446060660679245876) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 738665111048454152) (lf 122610110881943) (lf 122610110881943)) (node (lf 1112522164304265398) (lf 882796791798988838) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 188431) (lf 1135019269370642508) (lf 188431) (lf 188431)) (node (lf 12953559221) (lf 1130494775330652172) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 882782497342357516) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 8781623057767711047736) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125901) (lf 9298059816646293913624) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101460473106039095364) (lf 1130522264866586662) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 128108541542600) (lf 9076536757075279380502) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3154255887) (lf 3473789) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412517) (lf 138552156323916) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716473473078755400) (lf 140754334302278) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946225) (lf 8707745998485074772004) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118207768879251) (lf 17046986878) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655833) (lf 8265105220901695832128) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 828737101985349640) (lf 6510288921) (lf 6510288921)) (node (lf 2056435) (lf 1153056755678101542) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 9297843639466133225488) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 1130493675953225742) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095064) (lf 1044953870201716748) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162383) (lf 1108013064836268100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 117659287601196) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296242312) (lf 138001997414448) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792233005) (lf 127553415806998) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854089) (lf 864780748316999696) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 7527091331768779194412) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443400389) (lf 1108004265991782488) (lf 16443400389) (lf 16443400389)) (node (lf 140753663541480) (lf 8707836070477622345764) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1677910025) (lf 819750800632234030) (lf 1677910025) (lf 1677910025)) (node (lf 105565532897432) (lf 9298240000213807661152) (lf 105565532897432) (lf 105565532897432)) (node (lf 778315) (lf 1044943974328483848) (lf 778315) (lf 778315)) (node (lf 14093884496544902529118) (lf 108857020432432) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1368103) (lf 8264925050528321617936) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 140754333892628) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 9002749776382260445198) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 140751984590928) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 17181769808) (lf 155653)) (node (lf 819750800901554310) (lf 7896107262643771342864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 828747553654112278) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 78070694674446) (lf 1990851) (lf 1990851))) (node (node (lf 40133852274697) (lf 3490139) (lf 40133852274697) (lf 40133852274697)) (node (lf 91277957943850287122169870) (lf 98967723868206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 16846225456) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 1062977065475473430) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140957193) (lf 1134996725959720976) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 7896125292435443646508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832836757) (lf 130857454231662) (lf 14832836757) (lf 14832836757)) (node (lf 16577880275) (lf 1099005863434027044) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677893641) (lf 1144009973803499566) (lf 1677893641) (lf 1677893641)) (node (lf 516147) (lf 738675560167014408) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1071931485487497224) (lf 1810635) (lf 1810635)) (node (lf 141304358953199) (lf 118753162035248) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597579) (lf 3359031) (lf 9076897092324469669996) (lf 1597579)) (node (lf 1333096278577676296) (lf 117657945423896) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 15369609413) (lf 882795697320525860) (lf 15369609413) (lf 15369609413)) (node (lf 16443547845) (lf 1044936278552281108) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 131953475846196) (lf 4362477615) (lf 4362477615)) (node (lf 130305886822541) (lf 1062950677531951160) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 9076545771971115532324) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731932296) (lf 13087653934) (lf 9731932296) (lf 9731932296)) (node (lf 93696104730989123407757334) (lf 8265060175009817395246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 8707502788712033533960) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 1107976775717486630) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307280490633) (lf 963875884313002048) (lf 119307280490633) (lf 119307280490633)) (node (lf 1400987) (lf 1130533257969762312) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 6051207673089068548108) (lf 8389369933) (lf 8389369933)) (node (lf 141304224686305) (lf 140753863868464) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 8264952076524132401176) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 140748495216676) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 6125057705276382412822) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (node (lf 7717953587) (lf 138551351017536) (lf 7717953587) (lf 7717953587)) (node (lf 130856783495310) (lf 140750642962500) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114734831) (lf 7969822192339821985828) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516071190661) (lf 14362894422) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 7896125297933001785398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1153011673687425032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852466233) (lf 1071947978161913894) (lf 7852466233) (lf 7852466233))) (node (node (lf 794649) (lf 1144046257687216240) (lf 794649) (lf 794649)) (node (lf 16980091053) (lf 85221547048972) (lf 16980091053) (lf 16980091053)) (node (lf 1827031) (lf 7231952416195958210572) (lf 1827031) (lf 1827031)) (node (lf 3416479) (lf 1153052358839484472) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 3539273) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674276) (lf 8855401009271242670104) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906183) (lf 1071947981182058534) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 882787994900496406) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 139652339056726) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 101553901350691461164236816) (lf 129752774836304) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 9002902910864219226148) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782145159) (lf 810742501865848876) (lf 118209782145159) (lf 118209782145159)) (node (lf 466997) (lf 8265105225299742343240) (lf 466997) (lf 466997)) (node (lf 14564384921) (lf 127552476020744) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675216444) (lf 1062950674377408560) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 29140078338053) (lf 105562780467216) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292335) (lf 138004279705614) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 6051207674188580175886) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 1107994367903793222) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522857) (lf 1108013066178445400) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 7896125277042280857616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 138004279771158) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1044943974731137038) (lf 7852630117) (lf 7852630117))) (node (node (lf 110510650499207) (lf 3408225) (lf 110510650499207) (lf 110510650499207)) (node (lf 131404458746023) (lf 112161863598126) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162635) (lf 134150821412912) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091621) (lf 1153051257046138902) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435957261) (lf 13087473688) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 16443482309) (lf 17181769883) (lf 16443482309) (lf 16443482309)) (node (lf 2007157) (lf 9076861023945032040484) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 1080962877555081268) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564861) (lf 137997836484616) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1062977064535949320) (lf 1827019) (lf 1827019)) (node (lf 141304358887615) (lf 135247849717808) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1089541) (lf 3506487) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 139648178307096) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858498) (lf 972867689868099620) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892455) (lf 1044942875622146068) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3244399) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688721) (lf 109963377180726) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062970472097464460) (lf 140754334187576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 891802890870849572) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 9371954891426951331886) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 1044916486537379848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421687) (lf 7969822193439333613606) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 972861642219094152) (lf 1144019869408149568) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 140747891343368) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 738667307924226060) (lf 1810637) (lf 1810637)) (node (lf 1157564759124345056) (lf 1044942878038065208) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 7527136356769936703512) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852103) (lf 828753601303609382) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 7305649325995941199894) (lf 15503777959) (lf 15503777959))) (node (node (lf 774698310208405636) (lf 3539321) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308936883) (lf 123158724870216) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 1130522267014070342) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943791) (lf 9002839860469435924516) (lf 16040943791) (lf 16040943791))) (node (node (lf 810731505810817156) (lf 15033983072) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655861) (lf 8855446061760190873654) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 7305658325498614562824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206716105588792) (lf 9076770953051996094502) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 4362280977) (lf 6420151563962208682000) (lf 4362280977) (lf 4362280977)) (node (lf 4362592303) (lf 138004279689228) (lf 4362592303) (lf 4362592303)) (node (lf 6510321753) (lf 9076626823570268815372) (lf 6510321753) (lf 6510321753)) (node (lf 3178761) (lf 127556502814788) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 9298239960631389061144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502109321) (lf 140748629434406) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 7231952421693516349462) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3539327) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 138554572243056) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728659) (lf 138005084799056) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 127554355331108) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026202252887867526) (lf 918841537910636588) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 466969) (lf 9298239987019668127816) (lf 466969) (lf 466969)) (node (lf 15101272265) (lf 7305739390291907379208) (lf 15101272265) (lf 15101272265)) (node (lf 141304224653533) (lf 140749836845104) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125906229502117) (lf 123154966773776) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 738675560972320788) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 7231862345302922264590) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 1099005865715728454) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 1071986469256413292) (lf 1335429)) (node (lf 3825606695) (lf 9371954874934276915216) (lf 3825606695) (lf 3825606695)) (node (lf 11953940561512800755778) (lf 140754333909014) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6778560549) (lf 140753058775054) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071952929991475342) (lf 138550143057966) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162573) (lf 17181925424) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 7231871364596804927524) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398537) (lf 819744752580083736) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424767508503) (lf 9298239971626505338924) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269854691524) (lf 1130538762238869612) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549861) (lf 1153056755543883812) (lf 16980549861) (lf 16980549861))) (node (node (lf 84628054252196339615170568) (lf 963870386754863158) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 2056381) (lf 1130511267736879112) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1153051256106614792) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 129757942218800) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 8855211858086892765208) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504384708614) (lf 1062939682415673380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 8707754996888236507156) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217674763) (lf 3375473) (lf 42334217674763) (lf 42334217674763)) (node (lf 62126769446957) (lf 131953610063926) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040681615) (lf 972885282054144068) (lf 16040681615) (lf 16040681615)) (node (lf 13503521126143666995246) (lf 1062939679261065252) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 8265042163909842763828) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 6789140484234552836104) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050111280365782) (lf 9076626837863919976486) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 972878684850651272) (lf 1080973874818842696) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074925) (lf 738675560435449868) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1044925282898968588) (lf 8523620447) (lf 8523620447)) (node (lf 1157564758318907584) (lf 8707755016679445807160) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307602444) (lf 9371810764144247308312) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120437257) (lf 1130512369261789222) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 8707601875600417259542) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828891447050372) (lf 3391869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 117661435084876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192777) (lf 1130534361642156102) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 882795692287361060) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838921751) (lf 16912769148) (lf 5838921751) (lf 5838921751)) (node (lf 4362543159) (lf 7896107289032050409536) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 8707610875103090622472) (lf 5973401673) (lf 5973401673)) (node (lf 1007723) (lf 9076861025044543668262) (lf 1007723) (lf 1007723))) (node (node (lf 303139) (lf 7526956208386795044880) (lf 303139) (lf 303139)) (node (lf 516151) (lf 1107970729880502284) (lf 516151) (lf 516151)) (node (lf 141302345490649) (lf 127552744718348) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178765) (lf 8707836088069808390212) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 105564659515436) (lf 61026184060967) (lf 61026184060967)) (node (lf 972888033719779464) (lf 107762541953072) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930637) (lf 8707745990788493377558) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854093) (lf 774708755769425936) (lf 26939175854093) (lf 26939175854093)) (node (lf 103916265447589) (lf 8264925065921484406828) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352197) (lf 127557845606488) (lf 14564352197) (lf 14564352197)) (node (lf 1153054011731837160) (lf 1107975676206120996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677910037) (lf 1135014320024813612) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703129) (lf 9371954907919625748556) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627905540248) (lf 1044942874816839688) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445872513899808129212) (lf 127556502716464) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1026915284114751620) (lf 7379472327789397770256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197728441) (lf 882790749048438804) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 1044925283033186318) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 127557845057616) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 1108019664321953908) (lf 1335431)) (node (lf 3288637449) (lf 100065759117336) (lf 3288637449) (lf 3288637449)) (node (lf 11953940561512599404548) (lf 90168208261156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241445) (lf 738671705970737172) (lf 15638241445) (lf 15638241445))) (node (node (lf 900799099506311300) (lf 3342691) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719405) (lf 109963242962996) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 101165472284728) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1044926384021225508) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724123619464) (lf 11544059948) (lf 79724123619464) (lf 79724123619464)) (node (lf 93694038668630720082395158) (lf 8265006131814288850990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269451923604) (lf 630578717843881992) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1135041812513980596) (lf 972868784883105830) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094462601) (lf 1135007172595253302) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 972862740790706184) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 639588118269378572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002305) (lf 1108015258624950320) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 7895990173451506008088) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 1098968479434702884) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1062977065341255700) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797121270329483268) (lf 3482023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91882494649641645491191824) (lf 112163071557696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 130856783528134) (lf 1062957274601717828) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507192090799) (lf 140748494602276) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1243022086067363844) (lf 13423370312) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 7010591510958326464662) (lf 9371954894725486215220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 7969732104954111623176) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050110474928310) (lf 1044942876830105638) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 778255) (lf 1144031966183538774) (lf 778255) (lf 778255)) (node (lf 12953559213) (lf 85221546786828) (lf 12953559213) (lf 12953559213)) (node (lf 1040479) (lf 891789696731316236) (lf 1040479) (lf 1040479)) (node (lf 3195139) (lf 1062977067757174840) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 7896125281440327368728) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101460473106039095304) (lf 127554490163238) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 131957033582792) (lf 1153011674626949142) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3154239495) (lf 3506557) (lf 3154239495) (lf 3154239495)) (node (lf 31339638464533) (lf 139651667968076) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632368042000) (lf 118757658394704) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856716849) (lf 891802891542118436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615582834823) (lf 17046683715) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 8855446067257749012544) (lf 4362543157) (lf 4362543157)) (node (lf 5973286937) (lf 882780298319101960) (lf 5973286937) (lf 5973286937)) (node (lf 2056427) (lf 882806686598234160) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 94567664025616) (lf 1400995) (lf 1400995)) (node (lf 1040447) (lf 747682759824424974) (lf 1040447) (lf 1040447)) (node (lf 1153045214564942040) (lf 1062977064804384780) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211535) (lf 140753059217476) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 123156845821996) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 10402529328) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 1062931982679932950) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 44531361898505) (lf 900799095143424016) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 8264961094718503436332) (lf 134702591025301) (lf 134702591025301)) (node (lf 14161584277) (lf 140751984877656) (lf 14161584277) (lf 14161584277)) (node (lf 140753663525096) (lf 9076770951952484466724) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3825410071) (lf 864786796906020910) (lf 3825410071) (lf 3825410071)) (node (lf 105565532881048) (lf 698134917183275016) (lf 105565532881048) (lf 105565532881048)) (node (lf 1007699) (lf 8707754990291166740488) (lf 1007699) (lf 1007699)) (node (lf 14093884496544902529086) (lf 127556636950576) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3691372583) (lf 8264952072126085890064) (lf 3691372583) (lf 3691372583)) (node (lf 140750441922748) (lf 738675561106538518) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 9076536752677232869390) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 129757942218832) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3375401) (lf 1108015258624950352) (lf 90119)) (node (lf 1035927981531652258) (lf 8265042144118633463824) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 882790749182656534) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 127552878673934) (lf 1990819) (lf 1990819))) (node (node (lf 4899151881) (lf 3539291) (lf 4899151881) (lf 4899151881)) (node (lf 91277957943850287122137102) (lf 100067235512366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925323) (lf 129752774836272) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 1108013061749260310) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175837705) (lf 1135014318145765392) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002839869819446395028) (lf 8265060173910305767468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449541) (lf 138004683096174) (lf 16443449541) (lf 16443449541)) (node (lf 16577880243) (lf 1108013062688784420) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410069) (lf 819754099167117364) (lf 3825410069) (lf 3825410069)) (node (lf 516139) (lf 1130493675550572552) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 1107960283043332104) (lf 2056413) (lf 2056413)) (node (lf 141304358953183) (lf 15569911856) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1335443) (lf 3408183) (lf 1153056760375722092) (lf 1335443)) (node (lf 1333096279248781320) (lf 123155503644696) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 13758931077) (lf 1130511269615927332) (lf 13758931077) (lf 13758931077)) (node (lf 16443547813) (lf 8707691946493453205524) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3309933) (lf 1006739467) (lf 1006739467)) (node (lf 3288719377) (lf 138550545711156) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629901) (lf 1130533261190987832) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368015970476) (lf 1153012775078117412) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 12080930868) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 8855355985369596788782) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254295) (lf 7231790284410349322248) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 140748628820006) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007061) (lf 1008913531800387648) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056363) (lf 1071941932593037320) (lf 2056363) (lf 2056363)) (node (lf 1843421) (lf 7231799293808627335180) (lf 1843421) (lf 1843421)) (node (lf 141304224686273) (lf 140753998102576) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 7084369463003828371480) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453701) (lf 140754334023716) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 738672805482364950) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 3424633) (lf 112709673787525) (lf 112709673787525)) (node (lf 7717969971) (lf 139650862661696) (lf 7717969971) (lf 7717969971)) (node (lf 1071978770662473870) (lf 140754334285892) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203907735727) (lf 1044936279626022948) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268876933) (lf 15033172003) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 8265060179407863906358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 747672308155727880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716105818200) (lf 1107976775717748774) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 532497) (lf 1144052854756982908) (lf 532497) (lf 532497)) (node (lf 1135012671898681516) (lf 137998105182220) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17114587351) (lf 828739302619283468) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 1044943978355015748) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 9298122867041077215256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502125705) (lf 1130534359494672422) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 127553415544854) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 3441023) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337380) (lf 131956428636256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 138004547862608) (lf 1728595) (lf 1728595)) (node (lf 1657386792661942320) (lf 9076689887159191650340) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 819738705199775878) (lf 819749701120606252) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825639449) (lf 8855446071655795523656) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509769) (lf 1098953083654111240) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050138345532) (lf 1071957873766367280) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 55528894341157) (lf 109960827043856) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325175) (lf 1062934733740933134) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 6125057700878335901710) (lf 876647) (lf 876647)) (node (lf 3227927) (lf 1044953874094030918) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 9003074076237361938520) (lf 1106053)) (node (lf 3288653861) (lf 9371864802941729341456) (lf 3288653861) (lf 3288653861)) (node (lf 1663171) (lf 1107970730551590934) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 127552878936078) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 117659421818926) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 138005084799024) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 1153056754604359702) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398541) (lf 774708756306296856) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772796967) (lf 8855446056262632734764) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832672917) (lf 17181925608) (lf 14832672917) (lf 14832672917)) (node (lf 8389566517) (lf 1153051257985663012) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410057) (lf 1135006073083625524) (lf 3825410057) (lf 3825410057)) (node (lf 1548467) (lf 828747552714588168) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1108013060809736200) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 17180524592) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 872488965) (lf 3522871) (lf 872488965) (lf 872488965)) (node (lf 7181033515) (lf 7084324427007554584600) (lf 7181033515) (lf 7181033515)) (node (lf 12027664485213765386246) (lf 1130522264732368932) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986864231) (lf 8707745989688981749780) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 4362477613) (lf 112162400469046) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 1130512371275055172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929839) (lf 90165322580004) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161191059) (lf 13087719478) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 7527091336166825705524) (lf 135802505339063) (lf 135802505339063)) (node (lf 103366625961301253300994070) (lf 8707529810309797806088) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323415) (lf 1044936279760240678) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 972878684850667668) (lf 918844288233209928) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575925) (lf 140754333794312) (lf 4362575925) (lf 4362575925)) (node (lf 2072797) (lf 7231862344203410636812) (lf 2072797) (lf 2072797)) (node (lf 1157564759124345024) (lf 8707746009480191049784) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 7896071238244798824472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453641) (lf 1130504672680280102) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 738672807629848598) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918813498284261508) (lf 3187075) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 131954818023496) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 127556637646918) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 9076626836764408348708) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 16107462768) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 9298167919530025418806) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 747672310303211528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206715971371064) (lf 1062977066549215270) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 6509764625) (lf 6641512492847125954576) (lf 6509764625) (lf 6509764625)) (node (lf 532543) (lf 1062934733606715404) (lf 532543) (lf 532543)) (node (lf 6510321745) (lf 1044942875085275148) (lf 6510321745) (lf 6510321745)) (node (lf 3211529) (lf 1062957271447371844) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 140754334040102) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 828744800177422358) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783705509597364358) (lf 10939924496) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740197) (lf 139654083887216) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 138005219033168) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363561) (lf 1062939679261327396) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870386017198214) (lf 1008900885470511148) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288719541) (lf 9372081006510169096264) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272217) (lf 828737103596027912) (lf 15101272217) (lf 15101272217)) (node (lf 9445872513900345131228) (lf 891820483057057840) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229436549) (lf 131951059927056) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362543153) (lf 1130494775867523092) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 7305649321597894688782) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 1108013064970485830) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 1108015266275442796) (lf 1597573)) (node (lf 3288653833) (lf 94568200896536) (lf 3288653833) (lf 3288653833)) (node (lf 11953832472922519257092) (lf 747687708499165220) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906709733) (lf 9076861011850404134926) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187435657) (lf 3162467) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176664260750) (lf 139649654702126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 882806692436803640) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 7305658340891777351716) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5436219409) (lf 864780748853870616) (lf 5436219409) (lf 5436219409)) (node (lf 65424633258023) (lf 8264952088618760306734) (lf 65424633258023) (lf 65424633258023)) (node (lf 990910679371776148) (lf 1108016360619688046) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 139104664461493) (lf 828753594659766310) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84122774184073) (lf 963877534855512118) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 1130512367248523272) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1153056753664835592) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 130857453862960) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 9297933715856727310360) (lf 11745452171) (lf 11745452171)) (node (lf 14430052551) (lf 1130533259848810532) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 127553281589268) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217707533) (lf 3408241) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695672337) (lf 138550679928886) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966907023) (lf 1130522266879852612) (lf 14966907023) (lf 14966907023)) (node (lf 13503584177088541540398) (lf 1071946878650023972) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 8855337974269622157364) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 7231862342004387381256) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050111280365750) (lf 1153022670817132582) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1269907) (lf 1008918473160097827) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 1130493675819008012) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 6789149493632830849036) (lf 794719) (lf 794719)) (node (lf 1157563658807279808) (lf 127555697508408) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 7896107267041817853976) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 91269867634726) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582820) (lf 8781388851895389683734) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 123158993305676) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 1130537660177088582) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 7969876235535350530084) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546404981246148614) (lf 16912449603) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 8265042170506912530496) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 9002758780282980319240) (lf 5973401625) (lf 5973401625)) (node (lf 2072827) (lf 1153052357631524902) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 7895891089861657165840) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 140747891376140) (lf 8523341879) (lf 8523341879)) (node (lf 141302345474265) (lf 1062926485121794060) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195149) (lf 1062977068562481220) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 109962706092076) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044945627757707400) (lf 138001863180336) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 1044943975268007958) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898509) (lf 783715955024183312) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447573) (lf 7527082324569524437036) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449555) (lf 138004280311896) (lf 16443449555) (lf 16443449555)) (node (lf 132507124990184) (lf 140748494864420) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13745439023113) (lf 1144008874291871788) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532897460) (lf 9371954913417183887446) (lf 105565532897460) (lf 105565532897460)) (node (lf 778333) (lf 8707745983091911983112) (lf 778333) (lf 778333)) (node (lf 9335178535360133824700) (lf 1062957271447273520) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1026919682161262724) (lf 7527046280379342618640) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624304824) (lf 127553751908372) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 8707601871202370748430) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 1062968266563715152) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 140753864818804) (lf 1597575)) (node (lf 3825508361) (lf 105563317338136) (lf 3825508361) (lf 3825508361)) (node (lf 13758963909) (lf 137999715532836) (lf 13758963909) (lf 13758963909)) (node (lf 16443613413) (lf 738671708118220820) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803497552822404) (lf 3359083) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622125) (lf 112162266251316) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871693) (lf 138001057972280) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 8707610890496253411364) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724123619464) (lf 13087637548) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 7527172397661583638574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854576788) (lf 630578719991365640) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023543) (lf 127554489286694) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 1144014371850010678) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 127553751810056) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 7231790286609372577804) (lf 1810525) (lf 1810525)) (node (lf 141304358904033) (lf 140753326932016) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 9297942723055982067736) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503909063) (lf 1130537657895387172) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 1108013061615042580) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743115) (lf 3506545) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 122059348295822) (lf 1130533261996294212) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203907735783) (lf 7231952429390097743908) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190675) (lf 13690830915) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 8265006136212335362102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 1044925282630533128) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913369) (lf 891803991053746214) (lf 7986913369) (lf 7986913369))) (node (node (lf 1288081174635397134) (lf 1135030262339436640) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 16980123837) (lf 137998104920076) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 76971183046668) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 140753059119160) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 8855355973274968883224) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 138004279902246) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957033566408) (lf 747680004737122326) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 123159664394326) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716465226405969936) (lf 138003205521488) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129722499121) (lf 7969885242734605287460) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118207768879239) (lf 17047249022) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 9371954901322555981888) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438467608) (lf 891787497708060680) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072701) (lf 101160438923312) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 95667175669776) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 85221681004558) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668572) (lf 9076861010750892507148) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244303) (lf 9076861041537218084932) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 131952938975276) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7181279307) (lf 16844980272) (lf 7181279307) (lf 7181279307)) (node (lf 110016382146554406048989228) (lf 1107967979624726550) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288473615) (lf 918841536031588368) (lf 3288473615) (lf 3288473615)) (node (lf 134702322458773) (lf 7527172396562072010796) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443400341) (lf 140754334449752) (lf 16443400341) (lf 16443400341)) (node (lf 7986913395) (lf 1153040262869221412) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972893719) (lf 1008901984982138926) (lf 5972893719) (lf 5972893719)) (node (lf 516157) (lf 698136016694919176) (lf 516157) (lf 516157)) (node (lf 12765696389844770111562) (lf 9076689871766028861448) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 14093884496544902398014) (lf 1062958370958917680) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811120685952352403462) (lf 7379517363785671557136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441922744) (lf 1130493676490096662) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1153011674090078222) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 130857453862992) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p34662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178e0e491288bc3178c2c085e0907723b41c58849107544b619088e7105323244144a4b8e4e1c84525512b8c861e1439b51298382289a0e9c6c50f61073e3c683e10da907360e681d3039e287a893c1c70382287a892c0ff01e636fa891c0a9019d44860dc80ce9b37040408681171b35447e0ee8233005544761f083f6a237039c09147bb8f76215c218511989d61c2a88bc01d0c11445631c8431880a10c2889c40500d610ca888c2c90755348e0808d22a21f076c32386088f87200c3e1885f086944360c289c8a21711bc32a51098b8212fa883c64700e20822882c09f014201b409047f78fee23443e75103a1ca21a2880c857119e1f3287ec231052143a603684bea07b1d4481e44a18da603bc25f449b8c121d6c382859c8187187c376876b0d42030c25086a3093643a43d7878b0a0e176a874c7a30a0e43a224dc4a50ed6187c37687b70f5a0f8c1de875909360e941fb826321fa076402981f6a1ff18ec32b50fd877a0bec13150eb8a06426a061c61f0dda1dac35080c321d51fe60ea87f903d143ee1e683f0918f23643a587c78f8e231a3b0c5a30ec143e62018418885b101421650e5919e215a4e6c5890b3612aa3b1cabb03862882381c7510ec5127e037809a8197041408981111b7d030e872878b0eb21c0c30f86ed0ed61a8435180c90196097c24f80c3094e096c13089cd21e713dc2ce49cd8f1606dc4e685f90c0a181c015865721e543de03690f580e612fa879cbeb21df320c876cc31041e31723b0c7510ec12fae03b90f097032fac5c1817517012fae0c2817b17d5274e3a883b70ec527361d0871d0a160c044e6856f06ea1eda4e6c3a10f1a1e144e9836f0f6e15842b689cd068e076c3238609003e1b4c10449cd8cba02840db833102d201d414889cc93a71b3c4e949cd990633845fb8b9f18ba2f8c08b818504e627324e9d0ed0cae43bc304801d0132274c23b86d30972320c6708c5d17c6045c13988f6a1df007c206809908ee274a872c7030dda187c3b586a30d421eb42eb90e50b3612ac064850b0ade43ba878c07f097d43be2b689d2a1db076c3238609003e082a4e9c65d0142320c65c8ce117ee274c5cf50e58ed61bb43d685d70baa1ebc85083bd0c3e032424f825b21ca1c7427b859d073a43b41fb50e58eb64392876c2f120d60bf41d5856d014219746718c85174232ec5fc89d3822e061422a89d28e071bb430f876b0d421c0c3d685a921d11c0e30f86ed0ed61a84351878b0f1a1c0c0db83930b12165c2cd85db09561edc065825f07ee43b438e85f90a2e05340d18657190630c410e8b9ea1db0e4c1fb85970b120bf428b47038f1a1e2c3ac86ed0c3e1dac35186a121da127c253825b04c2176c2ce83ab0f6e1c0c1fb82f10e3943b630f86ed0ed61a84875c5ad2135126e3b586ed0936128428390e90f1613ec2ce50e98f5a439e2e085daa1cb1c0c2ce40af846202bc07740d78e321dca069c0d30022035a871c5ad083e12aa870c7590b8e1ccc3c950df8e2a1c4430450dd877219ec3b347758eb20f8c2e187a30f26190c1df85ab0eea199420050d78b86435a86dc231052d43662d286752079435e3ac87a321ab0f8c3ca50d3838228a20e6ca27039a2b023dfc5b10ee910063ab87730eea1c0430f860887ff0764022862705f607da051c401071a0ffa050c0a3001e02823dec00d0f7e1ef2868d0331115430e2a190c2a19f3e447b187431f3143361f48796a197076c198820aa19313a42a450c78a7a110a862c1db0c820822861c33b21454306057828901dd42fe30c8656a17b1c0419a873aa1770b441d550b98b5a12b285bc2c9067d42d6426841aa16704b40b647978eb21e5a858c40b03b2014c01550af89d21672856c5ad0b3942ae1188262a15323443f148a9919e22a2853c62900a610a2852c88910a5428e380873a816306e4058487b915e21ea850c5a92137120425547eda1361fb284fc64b041508360ed820ca13b04b40b3509b91c6222a84cc141028e00aa84bc5ad0a2d42563ac85c90da61e52849c1db0c9a0832848c84f211f23043ec508d877e0ff2845c851211322bc3f248a591822292843c7570ee94216468884ca1071934105486f91c621ba408c8d7102121d644a8874a1031f1c439507f90ea225441647f990a622243fc507d8b6212ba83dc3bd20c91e463ac8790a0f31c3c1db8764a0ef078c75950758cca1a8a839c8bb0dc941c641088c911b1238647088e31039235611882928cbf17b439b465d8cba17b432f47c591aa19dc3e288b70dd122ee47088e311691f263e488baa0df40cc469506d877a0fda835c375206141a61c0832085370d1c1cf829aa0cf07740ef83aaa0cb08c413450638eae0f1434f8776a0c30f2c827505fa0a20fc240fc8d7103d417620784110b39416e1779054a07740ec37450598cee094a82bc2c920ab08c41e083aaa0a71d441b0870f07e21d8c828d0391081413e1608320a09b05240da47fb919e1fea423c8ed07e21f2e3e58846912f1eec44b85eaa09741143c0504982ba06ca823c285208b23a440cc8bd1031410e14288b5102f238c40b5041825a00aa81fc4e90a3140f63728767207722dc81cc8d711a940de47187eca06b23ac3f9c8950fe540ce47188e0a0630eec1fb502f87820992816c8e111c620fa815c66f074a1672814c4870979) (ReplayFast.packedGroup 6 0x470e30c91af8dde43fa8c4ceed000a34ec76e82bd006e11bc76a917b1b6600ec049809708e23bac2028e4f00d2149409586390866216442e88d1115e21343f187e922ee3bcc5218e1f05fa0de4186918382ae049c0a64a4380760bae094813882573b747758e4f0a4a01a477680050692101474c81db0c82082c18683331dea152c8b5885d044a1cfc457880b1de61fa445e8157104604ac09482eb1c3e0bf4521517b9dba0af401b809708de3b542388eeb02323abc6f8806522f63a6431c82730376393c8c1917f06f20b5c8c4909d1c3d46260328405007a45dc77991890866216446887e30279462629085231dea18f4851517f8c72075c186833503fe3bd4402917f230d460e6f88065235d45ee6f88641219645ea01bc9e7006e393c0ce8a20806f462474c863900d6460c6d98a21080a06a40d18eeb1c3e149409480370866216446887e30271460e08c9182a313197420281db0c82432c105865b22c6393c18683330c16185c77980691dea3bbc37f86350a5645ac42c885d11a222bc44c87e902ae002c8c48ef6a37b125c3758eee857b3b0c15e860b237a11c42378eeb1daa183c77787431dee3bd437891c4a37b196c320881a857b3b0c15e8e4f237a470c8e051c78c32471631e8656a38711c477591a583b619048d2820aa37f164c2c68544a37b47040ed86410416196c19d86191dea22ce3a08ef2857b0af440dce99237e3b0a35ec39f05210af676e91bd1b663b0c0ed864104120af476e919b1daa11c47758db30076460c20280690a4a0a3c7788631086622cc42c44198cae182411c86bd052d0af68cd8ed5007619040ed820904de101432e865b0dae185c77784970832214c444881b1d5e091c1f782bca37b3b0c8de91c19d3246fe10a8eaea35b2134468806b235946f676181db0c82082c8de84711dd646fc72791a5867646928dfcedd237a11c4775864103b608241378ec31163149403484050e8a3bcc77b86190cae1b5c37886ef1dde3bc43188661116210ca8dec64103b6082c0208ec3013a196c08c86191be23bcc0dd8e4f067646ee3a08ef4a3730e4414851b787be0cf41c783f6a317462c778519b8c820026237919a800b002400251b5866a05b28d9c5930a89128e205804d094515062a0833502d546c624084c2a357198433f51618c7e10342329160a33f17ec252c5fd0055128e2528428893b128c24e859ca18f103431e8465218d467631884308013044475740059dda002400291b08fc316ac87340058c16076c320820b0cae196c18687e11dea46ac76190cb1c9e001476a860f232b4674777400588d6118477580051db91f8632087e0a31b017c8c34339866e0ce41d5400980123bb2002c1810c6a0012004c009233e45ce32091b0801300248d848fd8e7e3bca004d18d001245cc85a8ed51dd618fc8d28ec3219623f47275173a16a3b5401a8eeb22e63a6402e9195109a23443e78191011145ce31f87e183b61f8410550b58c7e11848cd48fd8302016c201803501121f3c459c8d121691f8619991ab1d8500268c6863f081a3bbc23284430cb619748b1853f0a7a17d430d8ef31c9e3bd476a86ff00b6100c00482092361002636b826f0d923bc4330862f0d6a22ac45988d1107a22643f085eb001223f406f91729163217c35a88891161463676e91ab1d8646348d8ce9910af085c757400580be1014292843310ae217446788af0f9a1fa400251af909a23448d6c8592229463602f840503b61904865820b1c9e0c341998ef522d614ac42b885d119e22bc3e687e9231a3bac0c08005811200140ab518d80be46340bd8088a357088475751a98c2e195a8d3cef1097237c28cfc617233d46963a18ef4a3470ccc10550b38a4214947278199216546863788656a33f195c8cec6f11ded466e30d865aa32b100c8ca519981d2048a8cbc03522ed465601a841aa31317ac3779188a3271904865519183b6082a8c7c64103b60cec105518d806a00c470f85091da9462e3778ef6a31319847785187880a18d42918432a30b393c8c1c1bb1be146068428858a2ff20f4430517d80da37c4037917b8376393a29dc5ff0da914de29d85370b3945e619a8ef4a2ef100c308841a8a9b1d14779454b8a96162c2a651758aca43228b9c0e91be145c638086250c1145b68b5916d02ad45be0718120a2db456c42e516b8c6a14ac2195169833e459e037809e868b1924039844286870d0c1cb834481a3010408c80d0a2cb13a428d51638c32196a875c76b21d61a823efc8c10fbd458629f8442a2bf004c0078166a2bb003c0b4515b915e1fa2185c47101410c1e185838f060d45662e284370a89455e2d385bf0bb5420e03f9082a2ab17042ef50958b921b143c7416f87d242520b5c16f003605aa8a9c1d9009607c2520c36d06d629028a8c481097d453e096814ca29b169c355c56d0bb51a9e35585ef0d4d452e3a885a5016e437433d82532293236c409c8bd1025451e1168284a28b18a40fc44fd89fa16728a1c0a901994506380871ca27f169c2ed513d87ca0cf289dc607005544e60968168a26f17b4892c5ef0da9412e2c784be9b3b0a143a9904a9b37366c8928d9d0216381289ac0a901dd44ce2e2859c81a302a4068473d8eb21d5c3d847398e7217e439e4a6983820724534513187c2436a897c5810b0a12f2894c5a721cd)) (q (ReplayFast.packedGroup 6 0x192c8d140378da64332005c12902f2055a002ceaf000a111401b800b1a760a240398eed0a3e387c85a8ed5080618fc2a181a910a630ac04f45439dda001422282890c7e00dc0058d3b00e6147c8b190b50279147e0d191648017215c005451b80fa458222ec4f90b390cde25b859c844b103403e85430885002e1448eed0c7e00142228e9900fe00dc0ed820b066610ac0058349044a203442488650fc61172005c005010e0a2403f8eed0c7e00dc8658e4f00b611148b18ef303b6082c1998ef50dfe0c34104826f081a110c29090b50cba196c76a86d70d92182c30b84031de23bbc31786610d6a22ac45688d1118222643f3800a85d716b428c4037806e3bac761851b0a9900de7768289006e01cc19b403785d600da28dc289000a1114776863f22c50bae1448005088a3bb431f807f1d86196c30c8ef30a363bb40028445051218fc17543379d8618fc0028445218e0cda005c5eb0016055a144c28900ae3b742028eed0fd234ec037807100da393c74c8df103ae18e43fe863b0c7a3bc477a827d0a560c6c28f47fd9d5e1fa469d8eed000a3b74222865b0c2e3bbc32e828900da37c40388e9900de393c02b918b04e618e40eb84050ffa22b4460885b0ffe10d40aa81fe8ffb198436d86b48fd33bb48b990b28f872344451451f8f8607fa262c4810b391306260858d09890a2676e8405000a111477682890ffa3bac22884490a3e34ec76a8e99008e00240358639013e18f40b9819d03463bd47278e1f0a4604a418d81570fd222bc42e84348fb7233c3ed47fd880a00142228eed1d5e206c0d4865d22da027c36b8e1f0026011c0208ed51b66214c31686410c7618f474c8ef11dea075c13a880100d6393c84581ff0ffa2344451919522f3091c30784972355422e18681669003075c0348129063614ac0ff8801115e1fa40ba815690a700142228eed0cba1b5c32d860b0c2e3bbc12384972116214c44488a70cfe19848c5481b9d5e3bb469d881b0c82085c74c481b903634ea2a0c1a10a810a261448edca2db06948b2c043013d42ce76e881b9dda00142258ed50c3628ca144c2891035422e30d8ed50c1600f420e4ef789da05a2615c0411b652bde3cf8a438b86177a144c51f05123baa459c0e90141147e0028eed08a2112469d919b1da90a267618eed0a3e46147768ec30512147e28f8ef5148618644594a439dda19040028a33888a196a418c8e310620e2a28fd18f1dd90a2677686411d8600142228289066f3bd48b188b285133abc776864103b63b0c00284450a3e466c32d82090416458c76a861705120cdc7798eef1466010c0208e1f060e36cc13382e1092e091c57b84b18b5a12c2519c5f3000a1114615809d013e03840d2802b09da04d228fcec3044234ea002c00522fa147a4ebc3e30f420ff247ec12902f200f409d451f8a3e0012458c5f70cad213638087348a3f147c74c88571a75147e03d8077230910be30b86650dd61a9215ec5e5086104ae202842e806f3a6476182191a75001677680051a7600dc078812b0c7e11a428f9163014202747798173033a068c02380411c9e387c76a8db3057a422c52142eba2c60baa3ecc1a50086026a095c03701e2001469d87d91dda001469d8037109a03c40b9819d035222c404e846f025522c60028d3b1dda00dc426819d035205cc0788047025704ac76a47d98fb20262426c84d08e222c47618eeb234a4702458cec3109a11c48e08ec31c9e3b74775864103b6082413788b0909b03c404e87d9808236cc0858eae806f001469d8eed0fb200da3f2c1db21051f8e77a916311f91f6631f84690a3e458c85a865d0cb63b5436b860b0c2e100c77787e3013e00b40208db3092e106c429884f1112230445387d90fca091c75747e58cfe02ec33080a7234d1f8e0d481a30279147e761863f08d2196c30c8ef305d6146e3a28eea85d73bcc76190c723750af6016804722ee3b5209ec51b0b06147a09cc3ef0566293c8368a32817b0ef413140379dba001469d8eed057a00dc0b9813d1c9e464c74c80bd08e211bc7758ed50272026402181891c3d04e631c806b02e6101404981891c3e04b409c843310b2234442682eb1b6600ec8bb8ef305fa453a175c06b02323abc6f8827322fe059a05ec13d1c9e05cc8c98e990cba3abc04f80411b66011c76a802d002618e4035840505d610cc42c885f11a222243eb8803017a0c348af40bd8c7201ac0eb81ff04ea0a7477891bd01790bae2908168827b04f4238817f1dd504f60b9809f008605d470f40379dda001469d82bd1dba00dc238846f1dd63b5409e812b033a02640098043008236cc09c89d722ca13a430c85170b0216b42a289d50c7a125c8ca865682731484291917902d904ae77580051a763b742028e4f00d2149409586390866216446887e302720264016804305d6387a09cc525080a01a4219885911a21f8c0d18e1f025200f409c412b9dba3bac727852500d23bb40028d3b080a3a6409581db0c82082c0d1830d0666387c77a812922d904f677680051a763b7415e803708de3b542388eeb012e45ec8c48eaf23263a6431c806b1b6600ec2028ef706f20b5c09e82fd21663bcc219918122ed04f631c806b1b6600ec2028e1f027a1f94457885d086614840b54ef780d60cd48bf8ef504ea461c778885911a221348bb8ef31dee) (ReplayFast.packedGroup 6 0x82472584c0a0f30294875917d2312068c4559078a19b394472285d1219946260dd8e499c92391410a8e46a2ff39442918e5a940f00144518101140d27fe4ff8155140943ae052917e9c971b2432e4ded800a37b40528b65034a45fc72590eaa2331bbc32a4ded9bda44648c48df4a34b01c404e519d8c7a21328c2c1db005537b68bd8ded231141e626090cb0c76458c28c4ded814a46726ccd0791d8d26ce0528005230a46948bf89b31b3237b424888ab21362b22725c4c11156432c31d8da5a2c614724d9c005230a26cc05291a522fe06ec6d28e4d1c96029c01d849100ca02e43ea908f21ca213c15e517f80e623248bf51a5a34a37d48c690b2a34b46740dd91a39c9a111c725519d80e623248bc511980e623246fa4ed390da213a5b2ced300e6232488c8ef88feb00142e888a316c915fe3fa857ea32b10a43128518a32706ec7284a07940e06ec2e88e50a31f188443250dda1ba3b1a8c6c0731191462e31d84c0a30b4614039917d2313130431d8008a30b45f446480470c3610a42d684c10c7619543758864a30339442268e4ca2ff45e46fa517d9bea45ee052917885370f9414d51798376394a8b9c1bb1c89393e0dd8e48857b0af487c40a59c9e02928b2c06f02d1393e0378e4f119245928b8ce971d82085475650b39bde111c6f64e4fa16602960378e4f014942ce8599165814a011c021819f228b22ac8658516a1670294009806f02d201bc8ab8005014a004c023804122e2067c0489165216626cc8a2517180de44648b28168a2d71ffc0ff5165833e3be2875d0eb1dc144662298ed8814b029403780052232232404e809f22d203c40ce88a31d8a3b042e8844d16ca148c767880d219a3a4a8b0c5530ab6295a8a5d14b20c5455e3228442a297440c27151458ba2281a88cc0a500de3b1c88ac19d013d441e36e8f0291af1b5c36f88d71bed43ae2238ed8a1c3188421450dd8e863c1a86ac6df1e01432e2c58593097d431e1f2833ea183432c7584b038f56028a4d9c101021a3662052c06f000a027404f916901e2065c09090c103b6203446884c11146191c104919104de1b240ac90c71da626cc6f98edf1dfa019431a843110b61f7c06f80a5005617cc32c8ef8936717445b289b316ce00ac05f8b0305663ab4865c5231d75431e455840b005603042448429097e18942c58518a183001486084c11146431c86583490ba241e486a8e9107de2d5c05190d98dde197286ac2151d5a4336831885b10da138c36b865ca18f431c865ce9b042a3ac2863c44d1d5a085474b50c1919241e2859d0e70b8237c283cceb3042a3a72830c64704113b4e7698edf088e3b5a769c453089a3b4a82cc4e30b9615d2815c5a722a936ce2e0915091c70c340b548d78c2e1952468c64d0885233e08081171bd1232631f84429147439c2e088a29183118c6d948bd8ea24362287c6430a1d227e1dc914a81871994061489d8eba40aa44dc3b920b1225636d91789127102c8b84889880a45aa443c75121b9035e3ab80d68eeb1dd486b47698ea21da20f4c1d503d110562018414882f100c20b441d88061072442c34b20c107fe0eb81fe88671014219477d8ea61df23c1c7530f051dfe3a9877e8ef71d4c3bd48498ea241e23b2c7510ec910d620284348ecf1d443b347818ea61e02417c849105d1fd642487f49073225441c4867912a224a41ec89510cd1fae44a87ea8fa720f43e947c191121f0242fc88910bd202e45e880a90c72324431482191922082404c8c9101120de46b88368f73235c3dc466391c6198a43fc8e310fd2096471882490db230443647d791a21f5a006c8cf0019198e44f86628bd722742f54881913617aa2bfc8870afd21fe43f857e907322142bf4837910215fa1c5c839071520d641a838a906720dc1c547b990660e2a006c7b900191f063e0800ca14f17fc351509f80ca467284ac56122ad0c2e0d4830a868b10341a2509388a24632845c1d92289420e3ad9118a0db1d6484a506380d644523dfc7570f7d415e1f0906c9deb1d6486a4ef380f6432a778c077218104d60db81348e171d6c385423b83ba08ea3c7c7590f1d1e4e3ac87928f2b1d643ca420983b60822103c1db040d07e60ec81f883ef07640fb41f383b207ca0fac1d903e908160ed82048cdf1d7433747738eae1dca3b8c7570ee11dbe3ab876e8887103422142d583be0b520f8c1d903e11dde3ab87768853102c214480d80f6203201bc5c9006d089632482249ddf01ec8c94eed87ce4382775c07f21253b7620590a69dab16c48314ec3873e0e6419f4eaf805617ec1044e99813e393e00981689c3f187c875426d89121672133c267072209b26f8c585098536ce023840d0c4a10a428684fb098934ee36486f69857008406648af81d20482456c467081a14f41a248ab8b02228e2c284be89471884251489987ca415a105c07103b6441c323828b051a082a441c07102ad201641e88048417082c439c3270755219624084ac90af190c3f14853808e11b48b4481b8cca40a2406c1db0676427a400c5930a9d1ff6198816a8fd3076c199864b040d1f9e24084bc82af076c0ab454d880a1532287c53b0e6913f628784fc8837100c20d47e38f0a1cd20bcc1db02f11ad6075802a8a9b1494219454383b60cec84142898a5a15fc43988c9110505e6198908282af))) (q (q (ReplayFast.packedGroup 6 0x1a44308df30a4a04e44418dfd111221748ad84c117b62f64038864704164644186800b1bc6010c17b817f230504e606186371bde238c6f288611be614942f28a111bd6060c2608deb00e2191c1048de9051a37d46fb813914c937de3778dfe90c30294061886091c7030c2f280a511c620346fe8df51dde1d0c6f54a11814a030c47180c31bee379405280970c6e37bc00285510ba214945084e4d86e60fda6fbc0c3014a025c31b8def0bca00140cf880d1be637dc6fe4637814a030c31b4de78cd2379a724c3df07f1235e01d8491057b137c4358869210a439415e47ff85920c023fec64b0411144e289830285a30b44841474184721822392c58b0b26130a2a1c1350055030e2f280c31106150c0328005014a11143fe84711dde1ffc3a0885b086204ac392917f0a4a3bf23a0ceef020221b472a87408ffb1794061854300e239243239191066245e23a0c1bb1ca213960ce87fc8187150c2f280a5018611c4272871f101a392435691931c9e1d140dd8e4c89cb029422285e50a86030c238846f0c82001408080651d4a43042728ed71dfa3ac477d8635091e1b7c46b843089cb43042e887411d9e3aa475f8ec9230e123c36f84e510b51d063a287431e223c5430c86ef0cad030e2f28ea11d8e3acc0618e971e0d030e052846d1db20014080854300ca111431a874108623c14784885b10da3a9406190d51e02123c26f4ea59c92150a750cef921ba3a5e40691789d2b440c2184e578b22166c25f4e49885613026fcc5f70d4137de29185d11421150e05285431bed19b63368de7815608ea2a1c5e51bce00142e885431dc21904038919104120f940ed8e491bf21d143a18ee51dd23b9c30c919d0e02195c3d084190f3e269a724c3ef1bf33b047778e488a87179405284690a8605e48bc4543a1ba150c8bc4df79bee3b842388ede9bef119c2348ef89bcf029475687f588d23aca2f2c005119e179405287f511c737cc430c4711be91fd600280a5088a17946f38de90c6e37bc3fa85d122951fd636f86dd1bea37dc8608df88c6f11a46fa45e58c6e019400280a5088a04043fa8e911d3a11c42378e9b1d2a174443084e310d621a484290e50862427c2f28ea1218210542478e9e90c3001436f86dd1d3e430475047f5800a040431b80650fea0294222863920c621844028e9708e211bc752827311c6464c032906310c2201431c827310b6238c4368e559caa17442714e558dbe1b7472b81bb2182395272bc1bb1cad3a968318861100a04047588eab0ba239742478eb50ffe18e403288e304fa430475b4e97814a111431b906310c2201431c80650fea3acc13988e322f1391630780a70076091c05d909121f1018e139810300c6029c01d849101be1f743ed87d710d202ec15984de8c6f029431b8e9708d23a7231bc0a50c6e11a472480a50fea18dc238846908de01bc89c91448c6f029431b8ee108ce3be231bc63722f11ffe0dd8e468c6f3664031800502021fd405284450ba23acc139816b000a0c3419a8f070c6e1cfc0ff8f051e121ffc43684e321aa030c88348e391c607fa3fac0a5012e00140808ecb216611c42348e9b1d2e174450885250a463914752819d1d261d143fa8ea2a1673a74765c0a51d9606a40d190b308d211bc8a250c18c76185c3758656a1673b2c0ce91789d97001408080a5012e11146cc847108d211bc8b890632166216c4368ecb0ba23ac410a8ec49d97001472e8a1109c6123c36b90c1042a1b747648ecb0c2e43fa860d0c11cb23ad2859ceab042a3afa508c8a31421416636b91c69c9b393472d4ed39da6137a72ed0632206137272cc63d2351394e1f383aa89cb21b42724e4d9cae39741a28e589c970bf428a4dfb8b8245323fac7f51d4d295e2d385168feb0d1426047058e0a1cea052c0a500e21fd46f649b3813e010409048d7a206137a35bc14302690d163808856814b26cc6f4917d231a37bc6f380a51bca0d143fa906310b621b405080f1000a235c0bf86b71be5235e6f7800514ae14942608df30c76235c82c49b3814a45cc4d980050fea02941a2917d0376418c42d886d014203c486686b78cba15d436b86b6936745f48c680a51c911ade2e584e289c33ac42938eba868b1fd4002834509c2379c03888d10d6e42ca270c0a5068a37944d987f5000a019c6fa918d1bde42cc31c861b1152122c05080f1140e15d432e8dfd0b961b5c2958435220613821a2c7f5068a01c46f6c09f0082048405046b7808e027a1a2c7f5014203c48bd83451366029400285750b9637b40dd86b69153011c3fdc61b08511ade032865d0dae468c72280470c36002431c8429140e18ec2458e5b1cae138413e88690ff6439445481ff086a1ca435b4ded814a39241a2c7f5014a01cc1a288c922ae110c3168e5300c2027c050804101e23a746da80a71e0609f478380df06361f7c8b549b3800a26cc6fa8df3231a11346f74b6580e2027a503c63d0cb526ce3fa8005014a26cc0dd918093672d940238073013d1fd66f687f5034a06a44d98de31bd6281c6fa864122c60c1c6fd82e11539281e6f58de9042a379a4d9c7f5035243ac4d98041014a45e4503808b1c964622724c1bb1c99281e8d281bb035239223fad0eb140e37bc0528de51be614946f687f4a0f300f48bb4a07a2fa43ac6f680a5140e022c83c8e4b8c82) (ReplayFast.packedGroup 6 0x460c09080d90f0223ac3f981bf02a641a684a8aca8a832b248c08acd159e169c8c185bd07ba1e0447288e711d640e441487f30a82028c1fb87a907be2b4455685a50cea05441ad872320d21d9a2a0c3dd069215043d48ad10b4a19d44248767153a0e048138aad02a21c8c1904541869216f41ee83fd22020f7c5458aad02a21c8c0df832504e639ac7d3854121cd460e35686b3151603a48985181959a45fe89c8ad2a2fb07044f35073a0e61e028bdc7ab22a945e61de8762a2ef45241275173858207f44198819050145c61df9100a2d7239481c8848a2970c248a2c39f04c944e61f187a307f944ce33d8aeca23341bc3b251158e96441e3e388e6a20b41bc86a510187c20ff2875c3e1052d4376394877ea1ab0f5c866c7230efd427e2df909ea16715bc2d385dca13f15842ee50918c82081a83fc045013d41e643a88eaa0c3189c0f9504191b21f1c3a74e139c2606ec74050318c3e1c742ff86a0a04f0f7c1b79030a04b013c0f850238c3a07ca80bc1f303e217b40078208a0230f7c1b983faa00f065c89c4ff39fbe11a40b0809e9fbf11a48c64fc180ea41027cec12d0a910bde03b82f69dd3134c774428d80ee0a327aac62900a607d2782c04b03e93ba68d690f89b2741fc298406388ca1972006c00d1b26018c7ce8ee9202e08747824e8b809e3a2a31bc6150c6d3c3600781f69e0b3c3430e90fe9427282421b8a129dfb21c42964efb87be41aa774c063202e1bbc81345398a7214d42ce433789660cda773c86d0fa13a2e30e8e5185f207da727c61521f1390e241866e9bbf0b241a04d138c3611ac32d441b8c7e11848b14063a04600346c98063202e344c7218ddf0096106a721d017005a00346c98f9d042e088410e81071eaa3f047868eef00a6013c7458fdf1c86016c0bb80890fa221b4803800d1b26041c36e849109bd385e31f84650cb53456320865a9a27344c7f9800d1b2642d47ef8455200d344e0068d93089e401a580c64d04110186318805f005e0424030843080c700346c9806308373c3410e8f9c80c700346c9841b1f82018c7aa82171f39106e0068d9304423e72031d0231f3a401c0068d931a2a344c08a90170c3a37fc77781f700ae01fc03b8e8b05f23fcc70b8e43089e00c40bb909f00c34404044400d88363b9c006804108362c047e081a91f3a027c039807100da3d541078f0d202e18748c5865a801b401c20d8b011f8206a4006804708da4412006cf9d1bbe043c7288e8b1fbe100c01d84911dd2393c70b80a700c2003403980711fe63d542238062801b39447458ddf08362c047e081a91f3a147c04f8e43008a04a478681d5048600343ea80ba9c9f106c5808fc103523944745806d0a3e027c721804502ea393c7864ee99dce106a728c41b1ca23b9e23890169ca3106c7ce9169008a3944786449f833e127a580cf9d1602086c7864b01a02e3e7468a8d13160208547aa4ee58c4e07da76fc64122c53b5e16483e50681106e20d90169d9716042a448e38782419220dc41b11c63c3430e84690c7e196a752c149207d18460ad81348837405c7f9901108361134803441b9a2634544718f0d16023d54022841b1f3a3a9470b806d013e184420d8ff320220674745854b0a4a2b2a752cd131a2a238c7868b011eaa011420d8f9d037608547458fc11bc701bc88a4b01808a01c46ff48898c3a07d220dcff31602222404688e31e1a01147ce8d151a2611cc6ff861d1eaa07dc20d8611842a3f0220dcb011fbe11144718f0d07fe0be48128e430c2200f420d48e39bc6238c580c46f202d238e44488e3200e378c08c81e104ce3e746ef82431d4a2c047654ea588c63a9480b48e39f3a238c765ce511d153b0627491329603053c8088ff30a9614942268b009d4b22a4750c5ad10c9378e6f18e8b20223f7c0bf8f9d03c2222480384530376385c08c8ddf04ce12c472782430922025c57f4e558b4e145c2c585da9c9f3f7c0f08f9d1bbe099c2588243092228c26f1ce511f392226444806f1f3a34546898e511e1a01146f18fc1042a393a728c20f0436405c7aa8eef1f81222674588e31112377c0208e8b20223e74036809d013211147288f5500ce39547f985250c7210cc42c9085042a3f040d18e43041e3c3480b83ff08de409483c8fde9ca301b44448ddf0082026405481db1ca23fcc206864d0fca00ac10483e5059e0d040d18e9789da04d2728c06d051a408c4448ddf008202742228e8b2022345468980690a4a18c42198859210a405c2378dff1fbe3c3430a803f21f2122c8914bd98c764462444d01117b2385c728888893eb0114133488980da02cc7ce809d008e01147ef8f0d04ce090c444810b13e939467288ff31cab11a480b4e51a0223a2c728842b0a4a152c80b80b308de3f7c80384b109222832728c10b1f39393e80b8f551bff190430e9191041207dc44c81f49bef18a40fb4def877a0fdc6f5c39904d1379641d877c9bc701bc0ce809897b701140f84bd983763a2a508c5c52361238e0dd8e16883746b420d4011802203ba444c453200d218608c91348c6f00fc20d45e5904e0c822a6c7b70f5a0fcc3cb45058c9a03a4104445da13612042c084bc85ef0a3c106c64704190a3614790608307141422e40a5814a04e64678004818701a42a640a58186179405284450c6e37bc50888e31bca)) (q (ReplayFast.packedGroup 6 0x27292fcad123130efc3d49010a20b2ab492f819514ee19dc8829189206944161dc85bd0b3e44143b3527d877e421a3c1c5bd07ba1ca43c148b5a06a06548c588b4a4f30eec1ba83faa4e701dc102526d8fca1302930c22511a20cfa91fc6b3127948f656591ed82c20d0249ec3dd0b7a1e0245ac8b5127a29da5b0c2b31f3524f61dd8a9d077e0eb4568867724e61c3c49cc8d911b620844098365249522d653b88b50ce219dc33c893906920dcc55683d5127a16dc5648ad10b621efc3bb879d0e1a47ac569493d87aa2d845b485b10f7e1ddc3ce870d23da2daa49cc8b50cf219dc3388ac915a216c43bb8719247e2a7245ac8b524f2447456685b715162b2449e893907b20a8c116926115a649dc9378ad10ea249cc93688d311b648f441888130d5a0afc12781e109021724261830101ce038c09f8145005549e645a837506e61b5c32e834915922a7455683b50582078c93c8ad124e61c3c838527b90420b9a93cc2b31f2a41dc34c81f2916b49e41ba8373153a2ab41da83d5159a133c2d082b303c61ba445a88b72066204481c9237049e2124569822d15a21e748808a8aa4f3447454582a307b22b342db84cf20d22b4c93b926f15a240ec939527787c61e741fd527586e64472176c3b503c60d9417652738cee1d9c2d18acca4e31224058526f87722b42936cad1153a168c33b81e322ee1d9a935c4cf20e549a61f0906aa4cf1ea484352658cba3ff229dc5f90a75498e2d28766a4c31acc3c0923ba47623a283bc2b320ed496e3a98723058220ec3bf525584020de2172c23f05c941a6151917ea06b40d40ca925b1442495453b906924bf2b4492ec5ab0f524552834c5bd24aa0ee433b906911ca239c81c90810ece15e484a8acb02a6155c3908530a0d316f41ee92550efe1c84834525ba4aa2b4c8bdc7a3205540d656792550b4e45ec92a478382aa1e0c81a81be94871e8c52152599062203c1274f9f9d7a3e7c92bc62303e5495651081c51599494e0fe8832a3cb1d4c3a88b6e90670f5441a8833105220648f25251905220d2927c1fd04fd493616081e30e1e2124838d07105cd427e2d3909e8af719dc1dc870f0e06236446d88211026492a24cc4990af6174a925c2b303c6093c924c38905cd491e359877ca48b1ab4921c0e9052d4906160835105cd48fe36b82b306ca19747b1523d91b648ee3e486e2a47307cc31386230eed48de2da90cca46b08b41518252a46716bc3b9523183c60b9a917c5a5110d48b624084a8a4570e2411f82e6a4531b2407484c2a44f1e948aa51df87e220fc81991dea40f12249035225829206aa89ec2012279488e396873124431a443428608a43f0244092521d87a2486e2dc91dea4330f443bf4e4d87be393290bc23101d20a428e7c7ab239d48563e491baa42716d486a5179878a45e2908c5a90bb548260629208a41f08c407486d307d20a5a906c35d05720fc2905c6b30f01482605f802aa40f038c05852058b1a12b2901c5e10bb6170c3d75201a06e06fa82fd05f0ec947fe2de90d4a3fb0fc48288766a3f722ec37051f98b861e6c2ee51f7829e06b28dec3b7237947d61ea85bb02aa1c9c0df83210fe320a43f851798b5645e28f9c2071dd61b3c26051f18c8e081a8f7c5bd219947b62de91eb8e461dfc883d1070e9147262d59188832b06548e489fea3d31b2414951e784263c7a8f1c20101ca0a428bcc7a522f1477e390877e93ff2aec0e58acc832b0ef40ca91df13fe0f8c89c89d707ee0ff4835834906e61e745568acd23ce2b4454e91d70e1e0edc16091e2a3cf08ac54e83d505822b443a885a3076e20c44698848a3cb0c740dd827ea3c7236441087c705d20b9c3a7813703c21544132826309460324818813ca3c3435c1f185c30f26190c85151dfa3a60ef489c89ff93fe2b4a8dec2e9104223643b251bb85761ba24ffc3bd13fe46f482b83f707be2ab454586d72375474e8e989e693ff47248e9819506e62ab40ca837506e60d244ff51dd877a44024ffc5bd07ba2a74160872323a21dfc54588e704620f8441487c7063e0c843a681fb029e15441498291097212ec07489ff23b713a42a351bd8b7a0f740ca83bd237a40441fe80a307c20d241ba8aad153a474454551bda3ba47240ca91bd06e60dd455691db15a147763d38acea37b2b448de83bd07ee0f7c55691db8b7a43544729039159a475e2d18849153946f61de83f707be2ab456883bd07ee0e5c2de83dd21aa1c8c47288e7207220a48de91d7159947660a4870d0609475e2d18149060a1c343b2838106b247560fe831ea3a7072456651d185821c8c0fe831f1052239c86a51cf8ade17828e6c5ab22a9472e2a890e6a393462c0ca51c18b06439a8ded057151546ee32e82a906b23d8a8d3c5c10b52468e2b785daa31b15a4873518b8b4e46262b790e6a30701dc015517f8d6641ca8bec5690882057c2a54195832a28828bcc695210d1fae46e854190ce174a0cac173038a45e48be87630a822b340b9917f0f560ff4880839707320f7c8c180c5017e1eac2f0855116060d242de83dd127a24e45458aad02a2462441687f30fd606fc06c8123010617048aa88ab032a160c2c28073026e130c01591570a7e04d28c4c1fd06921c8c192518382420494131806d20fd460634b80c904d115062a080c9159e2b348bf83dd0b7a) (q (ReplayFast.packedGroup 6 0xe6c2c483a10b2e22744538293061608741108bc1031630e46828bc319512f061d08597176a2f2c5e08bc38c3a19040ab8bec831716242cd89630b22165c44e83a50736229c149830b043a08840c584af052e0e4c13481071786091c07489f697db18245d3c68f0e15062e00a80170742165c0298051176a30c46108bed0c82186c0ab818b0c121c2c8b1841b088a30a4030800486170e941cd88a7052616242c8859b0b2e22744b18015002e0e841858ba708262bcc10d8b9f171e190430d81570c121c2c20d84bc974f0c2c5be824707260e94134839b114e0a5c2cd8589095e2e4c24b80e9170a27da185c3a50736229c14b80e912c6011491e804707260e94134839b114e0a4c5d385910b2e2ff4579821b1972325c4418eef0616330c6038cb50a92149c53d4bfd92c6011491e8047005a1b6c5e1860f0cc232c433f4ba78b3616245e98ba7048e011c2578cc1092e29e25c2cb7d021e2e62579caf300a6011c5c24af397260114612418b836e05cc0c5817718422ff41988166914f229c5798c1724be08243208c30982f2bcc453925f043a08243208b9e95e7229c5798bb5041e4292579c5890b36258c02384af07260e9413488a718ca48f402386db1a22309424b8af3161209d48d78c169a23011c1078a79092e3442632cc39041e3192453c393074a09a42cd81b70b1206e485884af114e33045e99185892e091c53c4c6598ca431468248a78b12166c0dc81b7216212bc4b18045005a0e4c1d28269114e2df410b90a5977208243208bca914f1b6c1239185092e183c44a8af31612229c13a90a521f246bc5c4845518ad46be10486410ded46165c982171a2331441048641197132c64538c7da14a10724b1c393074a09a491b91af07260e9413481b7073606e463e9287247a32c44b1829303b600ac2058bc308162f3c9268cbc99d308745d14963a47a32c40db81b912c64a0c6748d1104ea3184757c1db1d5d33a64b18cb10b3606dc2c881b9092a33a425e8275081a461462b528392c606dc0dc8bcf17a609d45dc81db0056102c5e1523da50648f45e752878b36162425652838486091c61a4c7d87260e94134859b0b12321c63e8bbca35f0e4c1d282690b3616248d78c87177a4a0c63ec4ad1836092c658849518f94a161098b8aa5070e4c1d28269246d4a062c8926f881a12fa91bc1b7037249ba8d7d23707260e9413491af0b36162425692811772083c5da888917954a060db81b9048e32c45e184952162315c93fc20f00091eee22287baa4df07d40ec85f3005532c60db81b912d625b40154bc3996212542478bc299632f1424b8cb0a4cf43b4237925fa4be083c10e8b88a4bf305c10b8b84a46f0e4c1d28269235e06dc0dc8c61246e00ac0ec925ea46f0e4c1d28269235e318491b925f841e30d28d7c59b036e16240dc81db0056102c2f984af235e2f3c92f81f51869497e2058cbd048625b4926c49119c946be2c4859b081612bc926824512da497c5e585890b36102c257824512da497c2f991af17ad497e2058497092a32c2926c5f308164934123896d092e07d4612524d83ea2ed24b1c1b70372258c4b0802aa47b09145da52378be607d206bc5af0786035a347c2fb03e51a0e341868f0c1148c6310861f0a29210e41488428cd71d74335859ca44f07740ed8290a3eb13a42b18516a3db08dc14b51e58816103c25442558d1a1a04304425184aa0e0c12848018b8a200426351e1839227928efcfcd1b02112c7f051cf888e11546b6476381ce11042604195832a473c3b151d991ce475e3e3874ca3a714e425f51cf832a462c4ff493987620ad41e7893896df0e448be429987620a7c5b7429585320e6414a517d81d21b2414b48878b421fac4435035853a2dbe116825296db1a4c2544b6b8d8e2cda5a1c73323d92d0606c81be966f0fa43ca4b358b56170c3cd85de964716ac9134b218b7a477a49cc67720a522d67b490611d510c663d585e0832b065481a88b50632473c56748e1858247d2419c5ab24cd0c6653b893906320e3c1c683ad07762b444198aad06e6028c56685b723ae2b3c46987a120662b4c1ee917c90672a7456682c106a21c3c8e991d6863324e453b8e4d166e0c6405183fd06920dd41e483e110662dac5a08b21166a16f48e8483396862a7218cce4d06320d6455643199c9a23841f083f3155a39348f291d916de2c8c1dc822d053a07f45b688331e2e0c64102807b1cc547663918a8b16db0a740fe8f6b1e2e2da6325820691c339341fb906b06922a741da8b4316d22dac5a0870f0b7a0b040f182e711c243525a1caad16860ed41ea82c124622074410903311b248dc5b78b678b4621225a1c70f15a12cde72683e313ae0fdc8358b6716862db41a48b370772168c92651d383c641c249cc3bf12720f8c3ce83fc927329dc56783bf1c9a1e9c051910107fa0dd41e48a9d15a62a2c55683b50b7a24e28d1d1d90ec9227e11682a1113d46262788134a2fb1dfc38f8721247924e6116925a916b22d449c91d2a20b11048a84939a06a065453b910507c61e8c93c917d15a249bc33b8a9d0e1e24e44e9517d8f460efc2d5877323f246242b491e0a20b2b4c81a88b5032a29dc882925f077219dc1b985bd07ba17048d188d3206645f43bf51a38ece167c8d1517d8e3e1c84565856902c245f40d981af0086) (ReplayFast.packedGroup 6 0x320a082c59b0b22130a079c02d001e03cc5bf8077173e0e4c1d2811104d204145c54111973e00b40798b7f00f22832082c88924bd03ce06c8b8b01e600b41d2839b0236041403d8b89052209cc4ef410583762e0a079c02d02222ef408280f3171601b45ef41118222042c07f8b7d00da2ec2501d1e11405258e0ca81079972041c667410f8be617d40154107889233d2016c007021e00b48608ce0805b001c083859b0b1200b40ed8b930956043c860828d12c6284c1d281b7072606e465c84911cae1034015804504c630c41218a789427043c5c28006914f49bc015410f914e3384016810703b6166c0db85910372043c0228baa821f258c0168107114e284c2cd858903b62e4c25583a507260e6c1318bf516020a5c5e58cb901d2043a5d5c02b173b103425e4a13847a284c5ccc045246d284e5e582431861229e2cd802d020e001c2c886170c822e6425e4107820e258c8768a13000e258c016810721da229c30b8bf5173311a432d4b93836e06e4205804700552e3e2238cb89427001c1c983a5020e098c0168617114e10bc375910b1399041e08381b9036e42c42cd8589095600b44b18007142606e40db81d9008a00ac206859b0b2212f45c2d0c11795284e0dc81b703b2011401590b10c46284c62880450b12165c5c283ff03ee0be428e4b85842a325a509c4911281283e0ec80450055041e62b802d12c606dc2c485970372083c10a8ce1000a32748588e8b07fe1472016c963005a041c0038a0d8b361644282d0c10979060636e84de820f2f2c5cf8ce1199e041c227859b036e16240dc821d186242c425584771591041e0db81b90922305c65c402d92c606dc0dc8181173e305c4b1818119c2141468286dd173e041c5e581b9036e10345c781db005600b465c845509220874618804f17ee283c5068c0a941f05e46104a0d80b605dc5c9450592c606045cf810719c22f2c5c7859b0b1214142558cb909220a3408f89e88a0b001c3328181037206dc2068b8f03b600ac1d283930c4242c413184270d4a1bb46864181800e43040038617037206dc2068b8f03b600ac016864d12c6166c1d28591073616242cb90b509562f140bc8b011c2e055c14b8549119214145c281070302195c3788cf0830311140c08cc1196a330c60386dd0a4e284c3788cc4830316442cb854907361e5c0c08bc919f612445064181888a0e6c2c88797141e2f5468b8c0f09221b7402d81811727137c7738088941f1114506849117a62ecc36e852714261bc45eb4a0d941a1c845074b858b22165c2a4859b0b1212ac5be8b9917262e0c5c28b9d175612442938a0c978b258c0038bc518721bc41108caa98732e3c32691a9000d2f160038617171e19345e286569853098c3534c25940e15225e2c6f117592e3e6148b89178a001c30b8963036e16242cb81b9042a497c6128b8e9853001c5e2861712c606dc2c485970372085c110925f189a30968588e8b1c2e145a610c2211941305e8588ba6978b2e7c5e289629163185c45886a497fb190432b4bc5842e3172083c115020e2f125fac59b0b2212f25f6c665221d258e4b18c82978716242cb8517036e16242cb8e4b02992f060db853f02d12ee60f58262976b06dc0dc860522752bce0db81b9233d258e00388a70c2e03d607a8656914f166c2c8885f8c7618fc25e4803888e0652347c5f70d5110d619a854483df200c42f8434831711640ca40f58de2324a003c96301ea001c63a8053008e306c5c5818b0426320c624861b08d634520c5c0471716014c60d80510b12165c21185190426320c76f8c48800f03d45de8c8712c60e4c1d282690b12165c209860f092e062c1258c1b009e145c02784130b12165c00381f30c4e1472003c045171607bc003844b1906385c63c4007808a2e2c01690f9109e215484787d30d1e0414044800701711a3e0278bf1008a06145c5430b8c4e1a3a0c5c5890b36104c25780f5177a321c24b8393074a09a453c410f821e12444fb40f583160e4c1d2826912c603d465e830b1746011491e85890b3612bc5e78ce5113b124453c4419835222ca185c18b07260e941348963002a005c680821d186a18742cd83a50736085c1108c61194a1904104830b0c1219bc146841881eb014c0238ce9186902ee05380f50175062e1c983a504d2258c0c5889d114e091c2cd858915e612b45cc8495021e2f0a579c8a7048e011c0218bb515e62fd408589dd0122285c107821b02ea314464b8cb91dde301a5dac5890b36011c2579184914f2df40238043179618ec4538bb508e2458a5dac5890b2e145a519ced321f1227644e818b17da2f2c31d8bcb12c6005400b8393074a09a41cd8217043a08845dc8bb51782082430e8a3297db085c1468bb8974f0874618489d8b361624256889d020e091c0418393074a09a45d38bc3824a27da5d3c49519c1227610e889c914f16242cb851c913b2274041925f12c60e4c1d28269036e16242cb81b92162013c30e8221114e1a3c28e48a7842e313244ec221031618ec083824712c6005400b8393074a09a41cd828d0412229c30e889d146717fc20c48a7851a020c1c983a504d2166c2c484ad023e001424a89f6913b0a3431d8017036e06e4858861d221e0c2c5f08c97092e28cc722430b8742165c0ab8ba68317258c00a801707260e94134859b0b22))))) (q (q (q (ReplayFast.packedGroup 6 0x994624c2ef0755301e603879698871cb43044c398c12107c2758514986b08d4721429990260a62618c67509a640ec6104c258b2612a2610c67524c5305e118902e98173d540fa804508f5301e356828084d70e7c13546bb8d761b043044c058b8a130a601c3c103da3006118826497eb0f6c8344beb89ae3ba25f3c3d723d5235e22388d697c70ed49154be187b6482a5d8c48117611ef60e087bc96ff017c5bf4b4387ce2d0a2bdc3650af5018622780608eab15648b046638eaa198a5dec5bd17792ece1eb8bb297bf17048d84bab8b822eaa5eec03f1c9d2f0603e8bc097af0efc93b4bd588ae465a5e9c06f200d2f3e2d591f897970ecc8294b8b881a2e2a419c3bf106522a623788a891a301fc4684bc980a6422a5e2d24904992f0e76e84a304c52ef61ee877e976b0f0c0a4871906092ece2dc90dc9763463c2554bad8f6e05ba5d5c5a90bb12e9e15590fa97331e9c8464b8f87a21acc1559072941f0a4c14b80a92305217e1e0914506050e161c284c28fbf1a7c3df4385a26a01e425e432587d21b1c3c84323864a0e1419147dd9fbe171423488a90b5a13a426247d78b5a120476040f5836e06e407a47bd838a27b2385c04d01a917a603a817082ef01b45d5412981921a82088c54f0bbe15d2083c697019d03ee00f911681eb0764025802a81e716441cd83a10b2e1c2c3b587928177001c017c0f30176044407a87e3005a01fc07980bb01ea1f8c016811100ee00ba07acba7190500be05d859b0b2200bc26340bb81e6041c5cf402f8cca03cc1d085970222191c07a8ef310be08746678be3181630c4202805f01f6188c3f1802d1796007c007802f014e443c0fb81f505f20bec11e8bf70e1605dc09487e904de037c3ee87df0fae1ef442d87d1017617a45bf8089091632e42228edc90bf03cc64140f59842320a079c85f0c2e03d43f180f32389217e2cd859110be283a579c43b0101283e1d0859701ea1f8c016800f1112185c0fb801f03b2195c34286090e261c2a3f1c04b0fc503d608389a70c8203d45068bac81eb041c4d380f50c82310c506c617234103d63208617043a03d24d3d25f18924a1460d48a7809e04f2282cb9f18ba084c61841d1971e33820abc161035d041e0ab810703a201b42828c0503762f82282c1d1020e01c4036850503762f7410a8bde8fc7188c12f81f483a3041c1cd815707260fdc1d285910b120e84016804117322bcc5da88a7013e02642228bab03a2177c2ed84710ace43bc8c8820906821f8c14b41d192c60742453c02d0082043c5798b990736055c1c983f70b3606dc2c881b9134e00ac0ed90ef141a11c445349a78736055c1c983f70b3616442068bb3176223ca4b1c93703962532083c39b02ae0e4c1fb81b7037201bc01680411732283c87781db101a2e4c015840d134e067c4b18106934f103403781b70b22165c0b4809f121a15142b389a692c7067c04b8962934f07140e189a6941f01bc01680410b3606dc2c88a0f02ce02647f98bb1975612fa507c06f005a01040878af30736055c1c983f70b3616440cf88a7141b027432c8bab0dd6130a453c1b70b2216240dc80970bb604145078949176600aa282cc01042a300a0abc5910b2e229c0d4819d176228340ed8157172615242828bbd11a2258a5dec1db036e06e404b809515e600ac8c8837311e62ece0e38936941f07240824505835216440ce859702ae15242cd8fdf0a092836453819d035216442cb8a0d141e185c2348c251fbd283e5d88a0d081a283c8774a0d976206dc0dc8a0d176642c48774bb39762229c0d48e5717562834083c473013a06540238106975704640164b9984be2e625c7cb8f199d2e8e89389c8914f229c00780410059043e0db81b9021d229e5d88bab1746027c04c802d0232229c87784711785229e2cd81b70b2206e40ed88a697572e8c5d8809f1726076c5d54bb18b36164487b4bab88de499c6414ba38b36164431181f504be43dc0164b85874a0e4c0dc80cf01a6012c1324b7f889610c2501c44b0329001e2cd859116fe12fc0038bcf170a01342058a03186a2e2c630820f190d2e2e0db81b903b601fc0154b89809203525c2ca030b12166c2548007179e2e245c28ba297130e941c981b90082099406a4b85940630d410e8c86970709945be4b7f990e280c61a8007179e0e941c9826516fa04646744b7d8b3616240dc80d3019a01342544a03800e2f3c2cd81b70b1206e40258a0318c22df485884a92242321c5c1811916fd2e0e0038bcf0372012c2cd81b716fa0764940802a96fb2df42cd8591097e321c0368ba31406085c6304b7f842e2e8a5bec07317462dfc501c59b0b222fac0038bcf009607642cd81b70b2206e4015840d097e001c5e781b90096166c0db81d9005610342c8828d0979001e059800717ce2e0c5018b7d174504ee387813a9707318403b802c9407001c5f380b31405283e0db81b9141d001e2cd80b317062e8c2c880d9097e01cc0034b8381b2166c059859116fe43c40164b7f98c22df610b8c86940701b4003410596fa280a079c10501e600b403c8bf483a306dc0dc81950126025c0158933121207444a44b0180fe2c02509c8131089041608280f394261bac016859b0b222dfc07990f102212dfe2cd859121e92df60e589ec94271bac016807700da03cc088cc5d042e) (ReplayFast.packedGroup 6 0x1da61db876896e340e438182db90221ee416d824e962341d4332933c961f2c3c5b98b110cf22dea587cb0f0cea33ea587cb71161d1f7e1e287dea6bf0f141d5535d826616729adc6230d414d66011801d01dd4d5e1f385c926a61b2c3cb53558d121a6c62152d587120afc96a827ea6a717243048c430d9e1e5a384c70909e20b529a8c3c50d3e4c3c76a534f8d2a4c3c3b8534da0de47fa996d34d265a2cca9a6c36106a22cfa9a5c2c105cd37c62c08df0a6931d6c16983aaa68f008400980ce87430e8484153458b5e421a995c6950f4e4caa13dc2c104f54d0e3ab85af09d2159419b8546a6830edc610533f8082033a99ec5ed0da94cee1678340a6730ef41fe427b8ea61c8c13d527b8e4e0c8a41ad27b10692dde2dd8b76a66f19c43868776a66b1c0439b53338ce249f28d7c3e7235d4cc631f8608a65f0e3c1a0532d86aa2cc2995c5af24f94af633886790f7e2b5a596d2bd16360f5c596532983f60364148472987ae1ca48968bb2a64f17240b0873322e90e1e1318623070d4c961008290a6470b3c1d553218462419498fc2651f8b012c30e81f6870f01140fb42878d663f12141c287070e0a0a98ec61d04cd4c6e0b085c522e94c6636486f8a62f010c0a653158bda1c72989cb6923e21e5a6fbc0531bed4c4630c871c87f30f841fc530f84d20994772c04b1dc94c360118015019d4c0638c9300a617012c0248300a52b4c2c94a8b50a6171c8c3938b76a5ff1c640a492ff20e54c263ce816ea60f11d423d84390cad4c161f08b98a6070ec412742538762094a980c3c3259a1dda97fc7e3060d4bf6012801701994bee5f38afca5f3194421c8476895f16b425785930a394bde972804506012dc633d8b70a5eb15e429852f384821c0a978c61d0c320c1a8f9c4370b8a47ca936d26d05294bbe2b184e925db107c84b52eb905e2332974c64b0e7549c611b9270a5c307740ed82928d6b1ad497052e78b8e1e5a3f8c7f106394b9618092d103e91b3636686d10c114b8e27485630b5a107c28a52e1852a47b4100802a993b1d6c64e52df8092012c18352afa55e0a5a96ec647232142be2d690aea5b7120487152d98b621a4c4325079a0f214b296bc4f10b394b560fd833ca5a707640ef83029e0b4b447828300a5a30c043138304a59f0ee412991490ed14b3618186231a01120e24183aaa59716bc349877684f70f4c819882504f620c2964c14306094ad61f192b4849b08b412652c787c61e8493c52c5a26a003c8a150478d660f6c8238be097bb123c5ee52c387b64b063598284a57f120466152bd87a60f6c5a852bb87c61e841fc52b98c3e186437952b78b2a161c28b52b58f4243c2187c63b061d4ace89a800f2245479e75991e71ac94ac68f88f26a55f1b448c88290a27b057489e42f3873e0bcc13252ad8eae0f0462682650b120bec3bb477d87a61df26b4cd691e4e084c75e5249878207ac92452ab8f4e028a954c7a701ad379631e8de50e6d4a9e15382bb16514a9611082171e5d4a8e10a8d4aa5431c7c8ba529f8872130294ed2212537339430452998f5a028a94bc5c70f6e2cda94ac72116914a4e36980370c9632f2948c2c90679041e0838262a51f010404c528d98e6312c10c8b8ca51743fc32b830f8c7a1e5a057c0af226a09a213cc30f04f14a260fe83591e2d4a1e21b92858b8a12f2941c39f04c5460e2e29182a50318f439b51618d5a458293bc4d70dcd49be1ed921aa4c718f439d8de58be2195a13cc3d3062609e46f2525f846a3392926c06f02d949260208262a48f32f43208292a47b07b442f522b852e0a44323922380e24642106c07104192fae30a803f17d5300e3488c02a41705441905205873e0c028fcc5c507ce1ccc8d451eba3e247aa400c07b100147ce8658546a3d73bac93984c096572cac5a751e187661d928d7c7330f2d46a63628796a3430ec453e519f8b5e1dda3bec723248d09ee13d877ca32f0e5c5da426b878209ac180518f86e2055a8c2c69704cd460e6608546a2c31c7c3cb5145890e1b2c337509183fa424289dc43708e9445e1b882c91769442e82e8400a0e716bc1e190729c9f020c72750919e2e42447b150f587ce43c63628ee6a1df1e640b750ed8b9246c286ec6930f7d429634b8264a11f1e6406b508b87861a4c2d890738e321dda595c1fd165541a60268516a0b710dc260443d82be10f42a5505583be333a829c4971f55401e2c092049fe701b404e4ee98cee08b41274ee78b921e52460c8c10a2d09ee1c4827b063d1ad607686b49dbf06dc16590549c9f15ac0d94e4ba4e647ca722c1490601390e1c4827e9c2f0d545594d1783d6448a68ac07b041134462d68c569a1b05241834d05827e00aa680c303060a013c0fa4cfb8cee2c1a674c5a515ad3396243866e999f0b2c0154cc58b5a107c612851498a305246284c438e62310a661c5ad095133062c984bc997b0a4c65582968907120c242823a96fb16242cd8b7d09591d068338741075532e6025888899430f346504cab80ee4642654c6c50b920f9c9118796994b05241bd4ca187962c6a64ec2cd0755325e2f885ed0e75324e1d59067046a18225cec40f173931361e08c4c990f07b41334c798b921e3a63ac1fd1e4d3196038820498c308c41e080bb20b6098a62ec3890501315e20f84a898a3107c2b8813c989b)) (q (ReplayFast.packedGroup 6 0x4ec4131814901220e7c0ee802b060213b49d153c1a79a1b143d0879909f6224c07386f70eb217245ce80e30ce202ec2529395210610fc0ca93b30a1a13247fa53ad824a4f32252c5ad0fae426c19b8443084e13b4252539581c6039c2e48b9d0d1e110c274812520d24ec4048802b1a0a1842834c5f50c061aa2308c2cb0c211a3e2f6868e912713ec36293cd01c6039c2e48b9d0de2224c25e85930b0a12049df93c30cb617f4187838d073209949ca812501aa052c83453959152341428b48938c7e42d432d85f50e3604f40a593c089f71b149e680e91c96038c07385c9173a1e6427d84bd2052164c2cd8481112611e404b811901261bdc9ca93ad279e17f4327802b0e5e4ee6165814302d604d2449d3cd0f424f4432886c5279a172427d84bd277e1bc424085850b2640a407180e7173a11d4211812501aa0f049dc82650732077488f87970286224c28c53b98b0a164c0ec90b104ae4a740a193b889f74f343d084fb27a3025c9d853cf8f420f049d6837b2106098c1cf911f02860c02841c1d921061c4c91044fb89664f3407180e70b921b145ce8759279e11ec20f842327a219c405d84fd09f604943f180d50782096c18483972721420e33880bb0eb207646679221072e1e2484153d18d8a1bda286c1cb0aa62afa27dc50d09f60cda9e7c439086e4f3407385c90d8a2e743d086f1216a194c9d88149035a413409e83710e26172439d81710f2e009c1cc929aa79b1e849cb53cb85f614729e1cedd27854f261cb838d03520c02460c8c10a314f1e2d185a115b54f1638990829c9701dc72553c38a2e0bfc28a53c1828600aa9dfc5850b261c6c30d8514a1e7140c87953bd8ab24e829ddc1490a2d4eb61e093aca5931c4c9644c938782324a9dcc7130a31414e8298fb8a76f00ac1cb8134a76b16dc0e58ac5110e29d2725c5c91c961ff41f38796a767072c55e514b8782452a8d9d1b30979217e30c861d0bea4bc442f8d0502494ec60e593b0a693181c02580d500560f0412b9348a763071450f53af825e0cda667c3c104b207ac66753ad8eb20f9c8338ca89a0b010c682809ea757010c184485fa5be217c06a53a987620ecc54053a7834606742a153a580e6011404e4ff398861e5a624c0451fe50bd617a8c489ca71d641648e52a747067409a53a19df236241098f4aa73f0e7c1c88308a73b3c7c6b282191ec54e6e165813f02694e6603a807725214e5e0e481cb13c94e5637b84730c421aa29c9c4c9110d2d662d185a116b14e468338ccf999e0eaa9c7c07302453e161cb87969ee73e146b184551ee54b3e33d92cea71b15640ca538b8b6e221a7ddc3cb063d3cb67b08f2d04ea3eea9c4c3d323a94e1e2e581cd038a072c4e844c78b26131a9c2c5b30a594e0e2dd8155037d4e0624080c921714dfe26586e89f3f130c2ce84eb0d992c861e88b2085b30f342de8753056a0ebc1168be111ca23b44088b7b0f964c0c16c83f096c32a8c5b083e326723e7a9b8c29d27014bd697a8848a56324f433c923aa2e70f5c15983b50ea645ca5b0d37126fe2cec59e8b3116c22be48ee92b1162d2d869bf8b3b167a4dc459882b30e462d846f28fa6a70308b4140537fa6fe2baa90bc3e1242d4dfe9b88ab319f616f47cf91dd23a22a429bec37901453e7e5738a7d03c60acc7cf83bf26ca3af27cfcf9f14f94ac615486b325614dee15482b315e947461a691d0a6e34dc455152d5837e053c96a537786e6028a999c589266602ea9b8d371077e4dda9bcc1e305663af29b8cae726ee0ef49b84f9f83c60acc7cf537787be0ff27cfcebd1f3e3d5492b915309622c3a9bac5af21be1dca9b9c2030da20a529b8cae90af629f2892d0ff0c7644929accbe120de30829a6d06f0ecd4bee1608b7aa57b0dac7b6432787560c9c1484ef183c63b3268fc6270e393176778833881f74d6407d8608802301b4008809a8bd331742f4410182024112596c0cb1a3e042c6b04101965a0404953c3e326713966022809898bb008400d80ee81f703ec01280ee965b41145968101077e0f8c1fe4b378b8e2cda596d0450bc604041f1927915462ba49b88a7c8507053c0df410195d6411414183bf15ce178c808810123ba2cb48ee92a7077e40445488ab30d661c8c3be88e711d220a440c828583fa0d6462e91d480f70814632807b0355040614183bf0bc640445738ab314fa4af408083e124f24d9455181e30e463c2478a8e591e1d04061df8a7d257a40445598a91045a0ab435983d70efa23a440c87c9050a040437252b19f4607f4958428385064112828d34d245d41160e38ac0908f211c5d94287a0a243ea141c28725f64774573904515222acc35982a7050541161b985e2850f4bec57383bd07f60f7c8ee8286850707f4141428795222acc1ac82868507036c49e904505050a1e0fe828723e23cda97dcae70bc6028c1a4837306ea2ba49b98af90b7a4bea9b9c57b15454dc62bd8ae6a5f71c3c97d472982aa1ca29b7c15f00da06ca9b6c34d07b647429b5c3971e094da6830925722a62f249b3d025095d4d9683092570ee145ce359822d22e52dce33b8b72a6c709f479353618cee2f2a7c7c4cd1f1d02062208080a4170ecc3b34be3903e2f8c3dc449b8c92126a83ac8290e460d3a67dc3d507ba2d425bdc22d076a1ee25b9c70f0e050d3e160834f2415) (ReplayFast.packedGroup 6 0x41329edc125015d48962e589629a3b1c2c08f85cb1a3a0dd49ed4d1da7e21c2c25d84b50dda047c2e5922527960f04835839d07360e5c0a48d1ca44b1c2c9f884b5015e038c376811f0b964f2c1dd906b024a0e5c91284faa7eb48bc53a53f3839624ca9f8c123015d1d8600c800f01a91c2e2e5811f0ec21ec4845870aa7b323ac909470b8b96047c3b087b127b202bc09281230152052438c93b70e1604f2308c13f0c214fbe6b082131e3533062e2863f0c7a33029ecc0af024603a409280a90b96047c3b087b1029241cc38c8571276e16bc37886930946035428e804b0b16164c25e8b01276606542649201a7b2479a3b0c375209a0eec057837507ee0e5c09180d90792409c3d3811f240212043b047ef89021bdc2358465225e12a23b0c1490aca48940d583050ce2053c38685b7037e1fbc3f9903911d61d849f7877f15e14fbe55b872715c54a8e9518f29042e35aa951c22125453c666ae8f1904323d72900c0af02460eec1ba83f7072e1e9c2a880d90792409c08f81490aca15c40d58305029e1c342db8195278e4fbc2e984c915b64fc490088d2a7e31d941c08ad515ba2abc1ac8728a7df480444545138a260c02057c0af27814fae2848cc2815f047c05786ed20e6172c3d880af0d821b243778375204e081c5aa52258292330c2838304815f02bc9e04d1da1e60c12057c0af06ea4e5a057d39727aa409c057814900f62d52057cd1d015e4fa428d93eb244a4f029f5cd1d015e4fa4232863f1be21bc408f85cb27d64f029f6c58f0b32130a9f5c3750f62458c9ee53e98dde13029e4c5c50a8d34769e48d1c898f162c26353e780fa110a9f2c019001e03329f1c64d0c114a6e0ef929aa7c3146428b871b009a10a2602cc0508854a6e1cf82cd25354a76304823525394a969528d888f131e2428e53df8b26161428c53dd87861dda9edc6ed27954f660028f61841e08746a74def83b23d8268bc3c104ca345c13440af815e1bbc376811f1bde41cc9e282f7a04e0bdc5aa53c58b961ec29cec57108f14ace23c84770a12141c205842320aa0c126f7d3c5015e1bb42e5811f279517a68f38c8505e90e169ce8c84815f4f242e585e9276e047c3d890570bd2172c9db811f0f624f2405786f127a502be2f485cb07824f24057807500f244bc6f78481198621941c2841f0b8a34742ba8509035537be2e593b7023e1ec49598deea7af163c2cc84bc8bd317a49e4939727ab0eec88e45e98bd24f249cb93d3a04e49cc5aa4d1da09a4f022f4d2c50de23a842e5811f0de241cc3d89027279234749e081490aca17a40d54d1da792413468e53d18b4627c29e7c5a315a14f362e28b9c8597004c165814325c94f2e83987b09ac7224c6b153c9a72e4f161ba93c18b9634f268ec5cb01a6032c68e53bf89da1ada9dec5a113d14eee16693c48c9f10e432753b78d2a41ca9dad12f23c94e765d0822119452d565aa939ca75b104430285fb0e6e153a952cfd308963f9a7b0c1dd04c9358e7b08d63043e3ac2902c6230d512b262ac8ac8a10715645454f85a4e61ff46ef4cc19982153a7a6c2450486375a74dcd6104323c6a6a8c6190c3a0c0a69ec5e31a3b1ef44e44b2d8e462ac2179c3c105e5032e59680cb021a045c68e4ccf9d623c741098d6296ab4a946a982151ae128ce2d884a89183123c3078a329127224c6a8820f1a79224e10e82171d35217e0fe8f4c8fdb0be49d6461189da18423c4cedd060d13ee98580d4894b15645aa411f8d8a17249e684a5098612242c2859309822e742e5811f09f61e2437b8123024201cc45687e3136645b49e487968f1318fc85a865b22c617d428e81490296050c2ba8763005513ee2338122823f1b142e493cd094a130c2cd85850b2613043d0875909f61e2437b811f02924ec208fc8c10a2e128c08f47898c7e4efc32d44fb8f424f3425293d1024512969e680e301ce17243628b9d0eb2224c3f686f70ce202ec27d84810b5a1f5c25e859d0886129427685fd0a07031c01544fba79a1b143f686f70ce202ec44984fb01d2392c07180e70b922e743cc87a1276205242b28503023202440d490e110be333a281c4fb0d8a1e849e680e90fda1e6407380e31c96224c37b867101764ec42b281490b922e743ac812509461f8c66783c1018a096c9c883970f120c24389850309ee0cdc32781cb12664882667c68f088612f481485930b0a1aa438d851c90bf0f0442f8ccf240a098a667c75903b2333c84187890c9d217e2e487590966110c87986491f0a0c123f6c89309f61b149e680e301ce17245ce87990f421bc49d187ed22da4ec4048819f0aca06a4464885f097a281c32d85930f2e17f49db53a38902330c85a84bc8fdb154436280e301ce03642e48b9d278e04949d180c5276205242b288c9097a164c2c293b50356217c0a78a070f2e06549d983c9099216dc0df87ed0ba54ed60a483c103424eb4132839f026a447a9d6cedd27954e8e2a88195276613249da46b785961ada9cac1430a39224e3d084fb0ae24ec227dc6c5279a17249ca84bd090213ec2c9858511261e8437b93a32762052404890e10a2d4e8e37b87a1024a4ec425193baa72b13ec9e688930d8a03a472586f7272a04643f193bd03294e569e686c511261bdc33880bb09f6039c07185c9173a1e643d08759094a4e541e093ad2782))) (q (q (ReplayFast.packedGroup 6 0x1d6c0ec840b0c52182220ac60d091e105281fc6270a293c361df8f0c9c3f189470f4001888e123c3078431000243e27fdc5a922a93fce1f28ff29ff30df41a04615890242b220ec61508393b9617d8ee49f3b1a5c9c04f7384223c9a74fc4610449355631c911286bb0d741f84d419d3e35046b982111aa93a7e7b9821f04323a7a7b9cec904263cc23fcc5ad0a2910763fc841c9e8f01c41044f0d8f521dca70fc5a70ac240fa6f3c3bf0f520ff26a8c3590e9d347646391e099d30ad41f84ce5877e1e9c86e4cdda0662ef261cc5cf27a21d5c9de859f19ca279461c89dd0fbe3b5434f879d245a27cc20f850713ce156466e8ff50fae46744f587211ff130e69de93d10b9e08f46748671017630e434989ef05663e1a61cd3bd27a21d5c3eb93bd27a208f467486930cba167c9de93d10b9e33944f2823d19d227ac2a98c390ae24f0261cc6870d260efc64988ef11e63fec3ce876b13e61c847fc863d18721952674d3d119ca27941df85cf0eae4ef42cf922d0f7e1ddc5be841f0a0e1e743eb89e713e627ac2ac87211ff246747fa4ce587da4e5a670d36903c60012660c6cf0b9212f265cc3611641324e34c87150eed31361ee921a90771d4c116883b17c1301603b90c4978b0f740df45338e4214ca507cc050981081e10382050bda3c32449c3d527051fb62d18ce881d703ac9384789874a02ec338839304d11c2e2838e1e8cdb4b84507464f876a2f12282c5c523a50bde1eb925a85970ed492542bd888e0af211dc07d24c1060e2f9865a815f02bc38593b0815f0b2c38580af07760dbc1f98125024603a407380e324e608ec06480c503060bdc2e8866d1a023384904864f0a0a480235bc20f1e85193e37b825b0f124e442ca93b885ef1544165870b015e047c37786f11bde193c328865305ee09941cf83a5074e41a42a89209192613cc9dc843722b24f2499a909d2295193e6f785511aa21d5432785f10be617b430c85c50e6e48248a584f11f39060e11d82cb06de02bc09180e924e6039c06c812507e60eec385811f0b9619b40c186ef0de21adc328865305ee09944d3839f074e34049048c9302861c4c8a542f784ae0bdc672858f0eb62e7430446b7818a03240ca864f0d6e224c3fd8f728d6f19b42e5857509d217145ce92090d6e053c0e290b107aa2872327c61d05ee196c31f93d68307031406480e301ce193c37684b5097212ec0c1847908ee102c904856302d613d435b450583da4d2435d4183832a1fb4132850527420e9c879818322951fb612b8edd03a231342ca85870fd9193e37b867104be096c05d93a1193a1e2439c85750c9e48843f7c40b081a11da3c4cc9d0b8a2e749c89221087e4f5a336c1c512110bde1778257075616445ce80f484770b2c05781250cda32e437886ef06de048c074927301c60fcc3d383bb0e16269c11d82f7090234449c642f78aa232e405980d5002e0124026938d0ca2194c94d8309256e1c341d5822b05ed08ee05782cb06de048c0749273024a19b465c89a70de21bbc07180e707e61e9c1dd870b0b961e2411d865319821fbc667c893199d330605980d5002e012494d83090e1a071417b8a19045a285a17bd3c7038a288c17b8a17259e28aa11dc65b0be617bc30d823b1982031c9168587272133060ca85b7038a288c50b939314551e264d385fb0bee194431f8789047606549eb85752722224c0268f728f1317145ce85f70c7e330411d93d722be4e42336c2cb06de02bc09180e924e6038c073812507e60eec3858d1d0dee19b43c482ef1eaa012c91b83ab01aa161c91647898a0a1e2268ec6711bce02ec3c4c5e9038a0bde50b829d14310b2e05782cb0dde1c2c17b42cb85964edc08f85cb0f621c2c3c48d01838a24323c4cd01023e02bc38593f101d20b2c378878901ce43149ed80c9204e0f046f783f7072e347432d81950c7a07145168a191446287439181fd09923d1a858c5b7038a06fc5168a1d0fe64f62834c40b081a11d26a8c5510cb61d542fd863f0c7a17148c192090266151268ed2090ca24a741e092c89a0302bc9f880e927a51e2630c923c85970b2c377870b015e0bde09182f72761144e29f93e689f717148d942cb815e049409180e3059641cc349876b25be0352165c2cb023e4f12165c0af07764fc407185130ce202ec165812507ee0e5c1ce930b25ca4b3427d84a709fe0cda165c5130de202bc9f880e307760b2c3858479024a0fdc251839709f6120425e85c50eaa4a940ca4513a7e21bdc28984b727461e22289c0af27e2038c07383bb0e1644bc3c4848110ca48b48f284bd009a162c2e2902720aa05ac35b90b10a251e2605793f101c60eec9ed83f7072e13ea3b6c3b90ec90b2e680867101764fc4385811f0b960b2c3c484b3081a1ec439e83c30ed61db419b8ec125a613ac27a857525f209523c4c2cb1a0202bc9f880e301ce1c2c08f85cb0de21ec41e186930ed64b3489792b30aea17142748b9d0f12052c82a42cb9a0219c405d86f1015e4fc407180e70e16172c1dd87a7059612cc25b83bb07ee34741ce81829a3b0eec092936b07ed0b2e95982cb279a15d2165d3d7225e0b2c95985750b8a13a43eb902920d21aa4015871b02961e22680c11f0b964f2c1dd86f727b60fdc1cb8d511a02142c782470b823e172c38586ed1a3a0dd49e54d1d9a3a) (ReplayFast.packedGroup 6 0x1aea01dc0010006117c9eb4003810619c4000860d1bee18a47aa849b074e16641d48395073a161c1d181d91dba12b49f5850701920c14001924b246e191437b803b0bd1000e00193d68077045436f8a08800700042cc86711dba3d542c384ad0192000c306849b0eb218ec3218113140a282c3908d0a8007126c0ca8001083e158c76e400183b2000415e92370c16000c92580df0076126c65d8c85006a123c87c81150dbe3b4a15ec0df0002492c5974065842e317a001c0030002492c64240038002492c20680df19321d6c0ec82171a06317c68b80030c9a4882000c00119a2037c0008caf006a00ec64c849b03b218743138cd30c1e123c87c884f114a019411e82bd19aa19fc36b90fe857b1b648d54065800232bc01d862719a6123c06f80350936183c87c884b0c3a100c3ae875b03b2408c44480170c1219040328c5519ae086417d8c9a81bf00ec64c800103b2037c30e924b195e0af43138cd3091e4f5c33fc75d0eb618ec30489b90dde336a313c0012496326468b86f119b50af600080df249631ec01d8c990dae1b7c68b8cd281bf037c15e45e78b32163c87442bd8002334206fc0df081a00ec64c849b0eba0e9c3ad839d0b0e16540ec8d0319762e843f18623179a48dc3048c850922317c3228d07052609d458f8467042a328c68f851481bf103424d875d0eb6161c2ca81d901be2e8468386450c12189c8348514820701cc23388ad013e45a40d4834081ef06a404f40df974200ec36c86711976123c64286ad1932126c2c385950dee2d8c233903f093632645b186ad073a076491b8c0b18be235413a8b2680cb18b431d863d0c82335466c8c550cc21bfc0eb889680770004664924b19c5000e3ae8757240900060008ce308564f5c000861d21fe1bbc67940019966326424d875d0eb607647c280030c3a18ec3048017111200ec87f8017074e0e5436b86ef04d2037c2478c9500022fa4146880500ca2eba06fc01719123c141468c63042e2e94032c119224500ee3ae87570dd61a82001ccb30006123c24880651a05000e7c28cb3193210ac24d80031a2e340c7288c8501b20a3436f8c5f16c608542398477194601b40d48e590232343c01d8bcc800703dc00180658fc62f32001c0f70dae3e14659842b0936340c6428bcd00022f941468c5f042e08545d08ca300da046472c8cdf1891000630780650206137c15e886b10d2000c3e1908521ca1f6c00080df0bce0a7433f40f7990a235c65986d701ee3e1464c849b0dfa00ee05983a7072a09a43ad87591a062f94307803b048e0a344258b0b18be43946aa85210e42215c68548d79f0a1bb468740f780ca03dc46b4d178eba1d5c9ad4cb3993210ac3ae87571976187468b8cb3197d345e68b8f8588564f5a68bcf050ce232ec30e875d074e1d6c1ca81d90c76182400b81f504d232ec30e81d90eb61d7431d8609002e07dc0fa828d18a632641d38c77042e2e5408c8d169e0b10ac728c5992095337e0d48472999b18ec9eb4cb7a21e4f5a4d0c7591a064674006403b80762682659c6a10dd64f5a64fc1c913b530363ad87590c960ccc39b404f809e3942483c9070cea23fa402cc6f042e325224dc445100a303476e849b193e113c2258cb2993f2e6c2238b94893720142228c0d1dba126c5cb8caf08aa3322606cc0d088a163c64c8f550c1a18ec32e8697274532662cc858709561f8c2544c0d900a126c5d08cd1089e338a604c1cd270e27b2402c80500da163c24d8599097d2016022849b088a027c604840b0be617ec0fb8445072a0e8c65b880522c6334465d844719c530262228045013e0e541d18c09199a48f46fb4c09888a011404e8c0d0042027c24d83950746076465b916d035230249048f0503e130260228445013e126c2cc83a7013a303465b81a922d20e7405880e124b63e149488c9f1812111c62a8c9b042a31ea604c395073a0fdc6298c77193230241f783111555327e63f8c9f042a3162606c045088a0e8c2ca81d900563034666c445008a027424d83a7072a32dc7aa8edd2302197467b8ce3089a334265bccb724c233342238cdea4c3114c2248cc8996f32bc659844d196d496e1d3839503e207dc3118268981b45a48b681348937111424d8c0d1a122c6291ec507100934269d2924b074e0e541ce81d919763d54314860d1dba48dc322918118be341c642829304ea338c36e8a92981b126c9258cbb17f3492c0ec8629246e2cbe62f821719092c669258ba0900b45b40d483048bd7075c37f831b0bd620140ff449ba49648f45d080450936188c3138d091a061114039809f082616641ca839d0b0e0e8c67184a908a6123c67b916922da06a44568c0d06822fe49688ca31a160c541708b2e8937492c91e8ba1088a01cc022809f081a1d742cc875b0752163c1ce85870746076491b849b0c12342c3228ce308a633dc8b481a9181a0d0465183151631492e0ec861d22bd48f622a8ce2a46f1d743ad840d27c547863ad87590c961cd28e9c75b0eb2192429e87349a3f1d6c3ab82fb1a3d46ce3228cd0a2bf1d743ad840d2661268624b90f8932f26843908996a2270e541ce87570eb20fdc3d750f38eb61d6494050c5a72e41144f650b1a762289c856c1c315812c666428c5f074e0e741498d0704ea32146518395073a0fdc1f78b18a0d3119c0ca460d8eba)) (q (ReplayFast.packedGroup 6 0x128430085f30d461fbc4b18b3504151fbe10584a10eb21f0c30085f3081e102c3f7886b0f461e7435188ff20ba001c25488f291ff25342a885ad123e25049c5895891e725b44e189750cf226ea435c5f30f8617ec43585a7141215c432a900490d71fbc105875919e241723f7c5c904151286105886b09421f0c2fd85f312c60ef41f187ef0caa065450483f7035233323f7c5fb0be6282404b86570fdd21ae10587c30da21d642fd85f3081a102c48685730caa06540e88d0689431284105480585521b9a368c3bd227112ee2d586268417254c10585fb0c021b54206840f09761b442e085a910d612fc338828f017641744028117000210342058c7b183e31dc5f58c4a900b000462c927f18fd1b4625d81c912990ade15b86e4897717ec30086d50f861b4425d8cd10ade253225dc40d081e03a425f85c1129a48941f084bb00c91b46206840f11e603a425f85c11411082e2fd86010daa1f0c206801f002e103c205820b100a170425f80e9137a1b442b9809908ed1b46593801f002e065447f89b91206133466c900501361b440d4911291ff18042f986a11a1623fc4838be89a17007c00b809d19b1341e368900499b3333426684d7137126f62f985fb0ada19524cbc9970e461c9c4de4b9780020992402ccd9100a25342fd86010daa341c5cb80e9032a3404684c0970245341e1058d06900b082c4a68cdf100a341e3d6900499bf135426489b8897706a4091420b8c0217ec66f85c10daa082c8b88962841718042fd8cdf0b82341c36a84bb0b221d5c68483c502461ed4452820b20ad342666f8d070976005c01280d50241341e66f85c119ad337e3ab85fb0c021b54206840f097e03a4593905d0b56335a66cc5fb0be6195a66bccd11299335630085f3081e102c97e84ab096216c435147c38f862c625cbcb97120613444dc4cd1839223ca5cbc4cf172d12862e4840d003e103c01284a109793336206840b23bd33262068fee996f047c8784cb38f3243d2657c799194f0f1434a93448823102c20885ad0a3918a6206840f0b9218a264dc5a1128132660a6851c99030f1434a877098cf078c1578ea8926f16c449b4c5b8f3a2d82600c6951801315604b8a08989f0dbc7244c49812e11da605c35903fa3cd25fcc3651de12fce75c8ea3042e350a5f7c40f08161a7c064907c97d3132c7fe4be586ea028a5ddc3b320bd2ea604b81b4973b16bc28b49b585920dbc1ef833c935f26bc26789b4972f136447f4b6da1a2174a3edc40d08161f6a49bc40f08162db2486c937038624325b1c5a921cd2cbe4af89450f0624ba593c01f002e4484016496d92da26e433d897092db19d433b896c963f083c7a54b1991ae0652452c3e121f9112620688a5163211242298fe091af235c58f88a516312c7e46b8453089211142fd85f3081a196c7f04b19881a102c7e3844d1f99282e3628736941334044a648d7888a17ec2f9840d11ae196c7f348d7888a17ec2f9865b11ad281608c8a0e93430ef44eb48d788163fd42238fd2914b11140c1c5fb030521ce2e3859c883b00fc20e47c38be617ec206840b0f8521ae2d491e490d317045ce48618e420032402c4450fc717ec2f986548fb7025c23a47c38cae11ca368c5d70baa417233fc3bb07f919a60a6813c8c531b1425e46278eb2170c82e460da5463c622f4c1c514510cae195887289bf19943348296893717b42fb86a4886301c428f4385877219dc2d18766857b465428b418d89924eca0c0c115030239dc0dd8e0c8303113470941159cf606ec707406581460fdc1df87ac80c33edc10d8f8680a7111c8d68bdc809f199499e86a080770aa48bf40038b563c32000c003000218341c28ce28007018400086290b0e1654001846d009e0ffc01d404f80c20004001846f190a0194314840b0eba1d6c6518215196e317a001c06100ca000c000860d1bee3d540298edd009e16642c78181029204520c0c3950b1e0e8c2ca83050a0e060431e865d0a8a1a5c4d08ca70e8633e20c0cca3190a33dc10a8c5f0c961d0c685404f80023b7403080650c52014c2cc858f0b2a0ffc02782eb03520456874809e80cb000420984631a110186000806100ca2fe4000860d19a2190463d821718a901960308b19172d0186215875d0002102c3ad8629196e0004306806100ca2e3436e8ba10c762ea2032c061022a1b7415e800100ca183208ac11500c21b5c001849b1912345c2458c4b0dae1d5c3ac8c951cba172c3d6406180060004306849b0bd204540c08c89190a312c3f1863b177e322c030928d20c63a2c42d8bf310da063426f8c810916189a0c0c0010c1a17a40c080658c7601920c0c11500be000c000860d0c5a126c10b8c5f18c6319c3f18221177610c4627806110b63a2c4368bef030206342458c5b0c4f11ac76e45e9885633345d04115800604540848c890fc62efa001c0030bd22e840008f550ce20e9c1ca82690cfe189c000860d0b32163c25f86d100da218233fc0011eaa19c41d3839504d24f5c313c0011eaa118c9d280c91db917a600083850c190af6645821718cd000e00180830ce200043068bf9199a11e415e4385a496333215ec0010c5216642c385951dba12b41c28ee5009e0baa06fc43908f100ee0278518800700043ab8759000611ac01d856d0f5a343a01dc001007618a4205875b03b2) (q (ReplayFast.packedGroup 6 0x12a43868001074e0e54132803f06921d646198ce3048a123c36f8aff16122c2c22986f70e9e1ab4461903312790446020809e807f005c00580010eba0e9c3ad83950222076c3208c0d0c12197450691630c16186c377826503ae301401f819500ee07543198001184e08745ca41d5802e161c2cc84a90eb61d740ed86090c16303420c8ce719da33bc37f8ceb000200140ea84030cc218bc44b88a1112a2f1c10e80d11735106622a8453129a33e420c8ba4929b01dc00085990b1e123c3198b87048a48a408b89f68c67161c2ca851f0a3917ae1238bb6807f000463f8c1f1916322463b8c8f1922075401f8661091e100c317894c83af002c32e86ef27d90446005811121b218fc2c3859512b2474c28d863f00020e9c1ca90b5141a458c32d82650c16075c4b18c3b183230dc6208bff184e30fc13a86330cc2019c20185ea92c7161c2cc84a907460e741a38759041e31646358c6318a609142478b0b0e462bea0ebc001189631fc6448c1f1916324463b8c8f03ae18cc330848f007e100c4a6c6ff18fa2202029cc4b18fe32240298c76928300046258c1f04262e32088c00b0cba01a637793d68017343c00589410002311c2c38595192a083c63786411b49002e6878963129a0004623858f0b0e165430d8a070016344c3208c6f04262ebc42981a90221002e00b896319b6343c4a6861b140e346c31a894117f60004623875d0eb6163c2ca8cff0a8a148c4b6806913622174304915b0c8231bc109806b175e011c6f18c150636002a4b6ccff12c6336c2268cf280d335542198c6f00d23bbc60a49639a1e25042c385950c7e458c28e85870b2a344c28c495fa2da36924acd0b522c614524a6ccad0002253462349538bda1cd24a0c001188e2504656894d843632524a0c0170002311c3ae875b12822ebc1098d0f18de076c32086090c36331c679894588aa06524a0c5990b1e43dc28f493789d2158428a4925a6660eaa483c0f504c9226600b83e504620b2444c8edf03721e24985802b27324c92479c3e325cd21a61cf8391060110362068a7c8fc71d5c3ac87ae8fbf078c1284503802e030428145fb802e188c5f640f5802e03d401645f380264572224d3b315ad103e53e867915cd10360e58a7483a3071450b41a786e23b5a0cdc3af2419005e0e8801710d2253200bc0172449060e3da87de803f13545b68be0802f069c0c1896d077a0f8c1fb840f081a17ec2f980170336007c835892512a607dc32b82a923ce025c0d48b18834f103c483894d0b6e069a207c183120e0744486801f1411069e479819b034e10344a989250892222c8198be112bd069e483894d081a254c0c183bd1c9a074420784d5032a4a1c0d34449920e25340cd896d089225b40c18907129a168c2d0894117de2562014c3df0fc500962da8be0803f060c0e885fb003e0f84118886b1979007e014801f002e0094757492f9c164d8c7d1490d87c22352314cf2504fa3e82206c907129a18a42db8183077a066c726840d11e6257c497921311d61fcc5e28893029e25142e293ac91e703640e8840d0981235e5b6921290771e7477a47e386de377a354cd990c0b181410d820f1e5d18167b182111e3d129e1ed883a88bb21242a987ea882303a414a440b8566479a0fcc5a30fd60e120c1c40d0816060c0cd86a9012e15c423a41a792be24943598b2e8337241c5044183832a066c0c187e3034e33320c1c183033633540c181d10bf6103400f840f0816281422e41a7920e253426a89528337060c0e8840d276a060c4798671120e25340ca86a90176235c314818319ca24dc0e885fb0be6007c2078605094e417450785c51a0204640fc80af0de21cd438e890d0822265c0d3819b07be4cbc72648f383a21034205845c8d53060c0e8840d002e102c01280cd08b907e60e885fb0be6196c37d4183920e25344b181f911e6060c35448f399be26ba0fcc9630bf617cc32d81f88c03280c6c141f98c0217cc0fc86a90d4907e67fe81f912c6060a0fcc6a903a23ffc7c388f30ce217cc00b86db12e20914002907303f126e612582431f1125d633c8bf492c725b42068907129a17ec2f980170816009406a89631a02025c32b847692c725b44b186a908e204924b6c90719ad1aa60e886010be61bec37b87a70d51258e483894d19a210342058475120e315249bc1d1081a4f5a48fc3a7172d24362058cc9199a113c2238d74920f07444344903800a3d849f747efa0de48ba313c21d041e354a0e8c1d10c4e25343f788ff8f5640aa3f7c627129a44a42b7890c8fb73a4c75482171a691f0e2488ddc8c4f3344680862719361fbc3e185b50d5a24f447588670893174c22485510fb511262e98449032921ae1b990568fdf1fbc264819519a234042b887da8fdf189c4a047c383a218a44af478b83ee0992313c40f0816330c0e886970ce224dc31486ad12be256448f85a309770ee4250d34d1279082e3ce908c83a3082c3e184a103a2169c31341d18bf617cc206840b0b12290c48685730caa07440ca44a1929a12842fd85f3081a102c66b8a0912a6135432b8c490329128610587c309421fbc435878b12c617ec2f985c3097624342b986550bbe16a44798ffc897716ac25d8393210d1e2e43587ef0942082c3e1878b11fe175c2d787b691ff1d6482e800723ca23cc3cd896290d7) (ReplayFast.packedGroup 6 0x27a0a6c015004e068c0a64955923a0fdc1dd81db0c0e07643549311124e078c0ec836512aa3b324dfc1d903b61aa4085c5fd0bea195a065c0fb0196042c1dd8b9703b6076448c8d69048a24166a282171d4d042e06583fc819b07646468c3d048a2472065c0fb03ba077c06583ab03b2076c4d340cb8216005401180f1019a032a085c3f5077619c40ed860703b21aa498881d903b619a435485fd0bea0054011865b0cae24145818903024a26fc2e880d50216005401385ad083e12a42c985711931042e0ed81d91ac503ee05d906701f6042a5dfc6030bea076c0ec86a9030235025cbc5f50c0e1c740ed81d90cd32fcc5cb8f230426359a085c3bb0bea181c38e8927123a255408542df8ada178216ec62723cd042e0ed81d903c62fca07dc0bb20ce03ec1dd85fd0bea0054013860702160fd416e82df0e3a196c0048471012e19a216fc0bb20ce0eec07d810b07ea0b7c5df89730bea181c38e870f203d2efe0f186a383b23c2216fc3bb124d0b7647a88f90bea181c0ec871d03c62414789410b821623e41b282dc8217042c16ec0a30c0617d40ed81d90d5206047648f31041e3d92085c1db03b21aa405186030bfa17d430381812622042c04b865a8217005401381d9029a0b74085892685bb07640c3891305ba0b8478541179ab6084c78b410b9c4e390416f8e2081f7005401180f1019a042c5df8015004603c406686030bea1a8c08b810d002a008c07880cd1b36180c2fa86a30c0617f42fa860701f6076c0ee82930dd63e1a08bc0f10c0617f42fa81db03ba181c6cd8117052603ea08bc6ed1b85042e00a802301e2033430185f50216045c5e386a3179a1bac6ea4bcd822e076c0858db903ba0a4c6ec827512412f1e08581171bad2efe6e0810d1f1125563878954976f005400e8023019a00b25d7c1dd03be0ef46f7802f075526fe4c5870f137d2416482870f11f12e6e9f98948972f08741078d56820f0ef400a81dd03b2008c0838dee972b03c44774b9183c63c3a5c6c1db03be431a5c3c9550cee2472597c5fd0bea076c0ec86a91d523c5c32c8213012e356a593cb27165e38c422a8e28965f112c2278e2a964f34a469384471a5523be49981c711dd24664b2870f12e519be489870f123116363408b270f2a16042c69087072219ba593c38d0732421c2c2866e8e5f1cbc3c74b198d8e1e5a588c7191d49285650a872314011a0e14b86830521247e34f87ac8cdb00041d3891f04c61bb43364b0b8032003c0674b098b8a10dc8a84aff82aa0d4439383d5209d2bee1d78cb894130a7c87d4a058da644c24fbc4010f25270e397872b073926f621b93c88bf708c486d829120ca17ec13149bb8b861e8c1f18792936319c4839478f8b8e1e3a18ac70f06c2347212ec6cf0d960e7212cc25904ba0eaa189c31506223c9204ace690626397a047c095011e00aa4d7d0cb22b119960548049002d100632190870cca100246ac23111aa0e3413249978cca19141ce497189622f24002496d8b52177a4b5c15902ba140a243c5c9090e1b2c261473b8e76394c39a4017802e3f024b1c0171fe5256600b929c929b005c82a48b3802e4e42450c01726e9227600b8d04912b005c7cf47fd802e4d523f1c01726a51dd600b93568d6b005c35a46cd802e1b3235dc0170d751d0600b87408ebb005c621473d802e32a2336c0170cd91a0e00b8bec8c67005c910462b802e426212ac01704a9182600b86828bd7005c90445db802e447a2a1c01721bd118e00b87748803005c200439d802e1822015c01700550276023807308c6110c3eb842880d3005c42980470a8500463fe83410409002e008800b00d200046398c1f043e2e32034c00100d22e4410d8b8680d3000410e82211845002e04e800b00220e741ca83f70fc61d5c3ac87b100d242547ef44318c2e060220cc0010832307c5df824b1911014e0298c7a83af01c48b641d58c82488a0c0c6f10d45027600880011866328c10d8c84807f074453e4011807e321401f800b0eb6163c1ce85870eae165400881d7008e0274310818100e210c404f81a90bb6146438e906b0e790606000809b813630ca04ec19503ae16642c790f7007e00440eb81d5008e16642c38de30a3e027c04e81a90bce12b408c81808bcf161c2ca919483ab179c02381d5013e06a42c3858f0bb60e546818245081a393410787e518bd179e0008c3283af00fc00081d71865106600084190bd630da20cc24504862f420eac001074e0e5413184a3123d004601f8001186600440ea81d7843a2e820eac3a7072a00041318c330832026e1078c5e802300fc65d8ce3000230cc0ea800b0b32161c3ab8759032a11542298ba119ee06a404d81d727da004408c8bcd0956090c44e41d78dda2c4204dc3a7073a22cc14b92270dda026c00083a70b320e542c38757095630a204dc5e7074e163c1ce83a30b2a01040eb809b1ca20a4432688d1110605e48c881030a91026e00b80410746165408c80a9274e026a0ebc7570eb2075c58845e780e6179a20cc01700820e8c2ca81db086201c48d28de3026a48220ebc75d0b1e1d5c3ac86d5009e19148a880c900da44d20eac03f1976161c2cc84a9007e000468181d50c56005c00083a7072a09943ae875b1866338c122848f0dbe2bfc584896b088e1bdc8d9860883ab00fc68185870b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a742d581db0c4e24460d490e6921f23d43cd8b9a8b13180c2fe86d503b2083c781858904ea0ae44c048f983b607643ed820f043a352247ac5fd0bea076c0ec88f50cae23e4484c3f30d5123e63ab88f7975e000a47ac3bf0eae07740ef8925129e45c41f1895b07c60f7c30185fd0daa17d430387370cae23d4391902091eb25ec359901a8f7f1a546f7414d83b607740a646ab878a3002337c3e1175d161e2c381c9129118a621b89ae8b1f076c0ef871f0e461c844c989a502c20f941a34589935225f435989ac8b0f47343d48b948acf24844a786b312b514f60ce81a90a9112a691d893c88db0dac590414d87d20532066cdef141a03321c5c3bd03b624341f08def175e430406643138ade44fa13bc4cb032908fe0178dee843f077c0ec8e44830306040e7c1c3121106068c581cb129105363638292812b09f413b8f1a80a71b1c14a40238a7a1302001c0230006014c1f083df07c60e342fe801d004e181c0ef81d90e6e05344bb8985053a02540b383751c8902560ed809506ea073c48d414d8c0e014c1f183df0bfa1cdc011800307c20074013814d06ea059c0c081db03b21c8c10f891102a2396c1078e60843f076c14e81fd121e054473041818e4606020e7c1fd02a2397a0c0c1db1e4a39a40fe815112210536303805307c60f7c2fe8737004605340c04095839e087c04a8e62843f0c6c1898f16839f3dac1898e6883031c8c1ac8f6a829b014c30383e307be17f439b802303b6076439183591e6a083c76740238006014c1ef802312cd03be0ed81d91d7a3dcc7b6402387be0f844bd829d07c6267c1c685fd03b6007430381df03b21cdc0c080ef06060c2401183f306ea35a47d3851f0e7e1c840a68f930ace26520c0c3df0c0e0f8c2fe87370bea076c0ec8e911d763af41f986a91d52196c10c87431a6611c475840ff8dd63ada077c3df0c0e0f8c2fe873707c225ec14e899f03b6007401381d901de084c10880ff1ad23db47d38f9b06ea1c848b18167132a11a4238854a81ff0f7c1f0897b0bfa17d40ed81d907e61aa46ad86572386196c23887ab1ebe3cb42e8899881df181c1f183df0bfa1cdc2fa81db03b23c9c79283f30d523c5c32d821f0e86351c2388f1c80470e340ef81d906060fcc7d2400380a60f841ef85f50c0e076400180230ebe1c740778967130e25ec14e81e31d7103be02983e107c603fc4c880ef12ed03fe2fa860700461d7c38e805307c60f7c2fe873700060f840ec80ff12c225e40f187231e2103fe2fa86070ebe1c740ed81fd0e463d62011c05307c20f7c1f18023132225dc4cf80ef930a076c0ec829d03fa078c748402380a60f7c4958053030203fc3a983c9004623e447a872306a20b045bd882723a9008e303805307c60f7c2fe8737030203fc1f0801d004603bc06d82a70e46382207fc05307c2007401180ef12c225e447b83df07c225ec1f185fd0c0e076439b872303c637f407f8eba830316f4001805307c20f7c1e4818112c225e44bd83b50582078c1a682e7103a40cc866897a830306043a9805307be0f240e7838b24ba08fa1c5d25d131d073e49385bd0ea6014c1ef83c9039e0e2c8e881d912ce10660f1829d1d790e2e02983df07920fcc8e88967133a1e9c1b2829d165d08fe4b992fb1339073e0a692fb1239060602983df079224ac47291ee829b26640e2891481971ab4497827704ea380a001c70d00a60f841ef83e30792053400180cb12ee25944b3896112de16d48e840cb8e1a0534029838d233e0534303805307c60f7c2fe87370ce21c341c6923307c60f7c1f0870d0006032c1e486030bfa076c3d383f3039e06044c8899f138a26141da82c106a20a8c2db822d1ed63c5c7b38c71071609f418d87f3037d06063a985b50302266c4c3897b05462f841da822d05b623920c0c5b503b21c8c90988e9103206040ed8979131a08b415186292581060639183b506a20bdc7b5823f1d9d032e4e0899912fe032c4c5414d80a624641f183df07c205343878926829b271c4c7899d1306032e1da85bd045a0bda029c0150046032c2c3859900a6002c0a6841918ae03520a6c0cb0eae0e541fe86030862033207dc00b0b1e161c355405383b2014c2fa860701961d5c38e8919187e323c0ed820f18d1014e065839507ee03ec1ba836f019605343ac891b133e25dc2fe85f50cae076c0ee801d004e014c14e898505261bbc0b381511829053630387590bfa1cdc2fa865703b60764029814d18de083c623414d8eae180c2fa81db03ba076437781810526053461d8c19188209d4391897a829b076c1078c6b18c61c8c122896680a717f42fa865b0eae180c0ed81d9183e250464a800908d2060402940fb81960336642809b83b6076404d40cb81960054011801d03ba077c1df83ab005a03545db81db03b2269c05d83bf0ce21efc3ce8ce5003a00b42cd85910c0617f40ed81dd02320a4436a84c2819717d430380fb0196255406683bb07ea1c740a6846d0ce21bf45c3894e88db17f42fa865b001211c409e40cd92aa032c07d86710bea00540ee801d0c0e077c01183ab0b2e16242cd802d01aa12a45cb814d0e3a03340d482ea819b17d4303871d0ce2166c00e802d0b12005401180d5095203340a6866f0bfa076c00a801d03b2027c004846d24ce33d40c48bf0972f005400e8375083e) (ReplayFast.packedGroup 6 0x1ad20c6c18d032918ae3eb88a88c130ec467446078b4645ac909460382da378a2fec2151a9917ee2e087e68beb04649474003800626022f5c0030bf5163e001895a847f000c11f4589800619ba2c3c0030cc9023e001808e8a87000c4b545038006265a12ec00304b9118e00189c28803000c2004069800601a2218c00311310f260018502802f000c00b439d8006258a1b4c00322bd09560018910843f000c45041df800622720eec0031129076e00187fc83b3000c3f1418180061dd20b3c0030d99053600186ba822f000c3ae410b80062482083c0030e7903be0018632819b000c5c940cb800618aa061c00304a902f600186088137000c2f540998006150a015c00308c5009e001839c803b000c0154015a2ae12fa001c0cd0132076c0ec86a9017a030c2fe85f5003a009c32b865b00061bc4377814d171a4b8446a83c907c20da40b3891d022e0054157846908e2152c4c7409983b6076435480c30bfa17d430386570dde000c0a692e107ca1cda001c1db03b21aa406185fd0bea195c37880bd03ba000c00a836b06ca0db448980cb122d000e04d858f047a000a00ac0bd002a007408b809901e2076c0ec86a90bfa17d432d846f088a030c32b86ef0de23aa47b28f5f1ece25e47ae40cba05e000a05ec18103b6076406686a90186180c2fa80ef0216041c00180bd1bde032406586f10d41041e083810b03b203340ef8e44821703bc0ed81d9019a1aa406186030bfa17d41c6839511ee042c1e083c312d210c432d8097177e16244c5410b871a0e5447b8107931203bc0ed81d9019a1aa42fe85f50cb6025c1b2811681df076c0ec80cd0d5217f42fa810b01de041c47d40ef819a042c0ed81d90d5217f42fa80ef020f041c32b40ef819a042c07783c1043d03be2c389ab019a042c11e809b03b60764354860713124c444c6836501de3b32085c00312650336066810a8b1305242b885888b1f26544be829d0135033606185fd00060ef406680c307e623da2c4cd110b264bb20e7c1e30c9d030e06185fd0bea1a8a061c58f0f7e000c061858711f624142fe85f50b12196c04b81ce8187030c4cac2af013524160ed81d91ad2076c482820f132708746ac490583b607644824637842e35122c7c58f000608f404d80c28b1f076c0ec80c30b1e18dc10a821b1d4d18de0ed81d91da2083c79b458f8186163c2fe85f501361624157829d0cae05344be458f8692030c2fe85f501361624157829d0cb626ac4d6897d039e163c5de88e511ce40e43e3922f0e92268c3868c5113190da61b4899306ae245a077c1db1e4608447b440c383b607646b480ef0b123c9c75e85fd0bea0074013865b0012111423884691ef23e4c7c1863700d618e442590e5018610cc8c38e6b0a423e9c0ce91b493230f6c6ce498f935a245c4bd89a4931b1c3c4c440bd83ba076405e800284273c047a782131b19262e4d5867b1345164611692c287370e6c2c88794930f0d945204915877248bc33d917686d30d4c1b48914930b1b148764983a232313247cc57321cd1f6e1b08bba822f076c0ec87db11f2045a453cf55114d2606315909c92ff16c43bb497b8e42486c2ab91d892ab0b3c8c445ff8bfe1a9203fc07f12a925e62478bdd0db23b4a4bbc1a916c925ce2f6842892df170430a44eb89d618524b3c5a30e1e231c42449658c32185c3b745d98b86169c32d86570ada1e7c2ec496186e61ce20b6c013001e05b24adc1b70bd61e22258cdf70961018603080048bf70f94118829104021d5c1e285fb0bd606dc99145fb878a1d5c1f282310f1242ec2fd46b5937236fa299c5b90a6509661f286b48003000412c49598aca2c4220ac453082923be15188ee92ab00046ff458d8f3216324a7c3bd07f125261f48b18926f169c49b41d788e2075a4a0c5b1192524be30c9140925716f45e249278d1630d2492c001185d0b6e0008c1e84fb0ed416d427984fa09e2490c75722150c9e1f28326850b0f4c142491b8b8a4d0a35ad2e10d6924661f4929292231aec4ac4909876a2dca480c2b526c11f8e1f387e291df0ee477442cd859a4b2217ac00105e920ee0e49044869f0f541a7466f8fae395c0dc81b70882140c0158427139919b61ef8b98847f0efc1f1823e871713a42b189bc847f1e744fb883a82531e6486e409b923a026c065c7bf0195026e04d891d03b60774094838b071a0ef48f4823e8717042c00a8027124244041f0866d0cdd04a604d891d120204a4477838b124124060ed81dd071a0ef411f829101d223ba11fc18112f9032e1e2823f01951efe1e287be91eb03248c2409b923a026c085c1811265032e0ee81df0216244204dc3bd1bde19c405d88f501961bc40ed81dd03be076404d89090755032e0ec81dd077a37bc13188f50d2e4c341fe83df1256076c0ec81fd0b123a9c375821d019604646ac48f5877a23d409489190552240248cc2ad129d032e0658e1904e63d5a488c75726bd243e1f483aa8253180c2fa81dd03b2098c0948dee8fc30b04394410b8bfa17d408586a38cae16260ed86a30acf3e6c1078f52821726fc08585670b12076c0ec91e7035223d43f08b9a8b1323d40e7c1cf1265159e0ed85fd0bea195c48789bf11ea180c48883e50daa16242b38f50922323d43da85ab0bfa17d432b81d906f6246410b820f122234fa48cc1d903b6)) (q (ReplayFast.packedGroup 6 0x27841ba92ab13de277c91f88e90f921acc154866f099e135437189e913ce19c42d8856b1612250c43249698392277c4f985cb218a34f42db83bd26da257672689e29227244c4f449518392277c4f9895112ba27824b1c723050925762e590c51a7a0dd461c83bd1c9a41ac4f1839724261c8c47288e7207220a48d1838112b70d649c44951839227cc2e58d3d12a243124abc1fd063925461de8e4d129f181c4f1494b90d61c1a3cac35903fa1e544a4d1f116d223ca373c6e70ba21d3a4a1d36f2269218e2d7886280531ccc0b080288dcf1c3c1b286e70e9224fe356871f11e524ee1878a0c926b056c00e4933838a2762496d2130e460d4488a492986ca4102491c723225a484a44ec9931d4d20be18c891d0f5220ba2ffc5f10bfd1f062de936c820307240804439822e0c9214dc4391981079e100829a83cb07940f387c090c746ec99b87488d131a6c344802686330c644f58863056229ea431c82f063227ac48e886307c21f8c44e4921870604f2431c31910c627aa485cb790e462d2a44ec2bb15c1218e1538a8e8e0f08c4485433986721c1c974431986322b8a372c5f1214d0e0e818930e863320bc43191a713d6218c417891d06320f8456a838315c21eac99c889c870749a455083b718610c664178863123a27ac18c8871151e2b942d48ffb11f21eac565892115c10c664178863123a27ac1c18a8f15ca2b5406d83190dca15cc5708acb0f563e3a490c6b309ae19ba18cc6e506322b821c1c3e321ae1ab45478ad501b60e0c44f8ae10fc629ea48ecabf038e27aa417c82f15bd226e8a4889a913b27ac069889d1b8524463d08b6a92171b4c48c890c8f831f0411f48fb87d232da478cb2d15c923566888442914f0d943a748a1951e07f4558489d95aa02dc53d48978cea19dc5824881826a007211fc23f110121de11f88968f8308fc3e0486390c628920b4cc2b02d11a1627a8614865719c405d8617077a253c1189131121a1a143208cab004e1d6c19548718f463fea372c6b3070719d426982ad117a1b941c1837f2085218e0e089ea907304dc176473b993a1cea3fec7fd0ec920be0e489ea8fb71eb41fe47959e5e0c3c32b86170c32186c30e8f311e663ca474986750e1e10723c9c70f0fb5082e1f1820a8edf0364452435383fa0d4c1528f168e5b0f0c338876b0e59176631e85d882df1e8c0b7475d83e24184453472d8612078498146b987ce1ccc144458d8b5e02643b745858ce221921cdc3e70e5a1e5a085c7590f2a0e6c1c6810b0b3a199c843457f8d721632210c565084113f63998948884316b44504409886e1204942423f847e23ea203c7b702010a262e48288847f101c2e6823e880f072447884070f2608fc2a885590aa624ec4a18097086e13a489d847922b210848e244078f2608fc2a885590aa624ec4a1875d09d24f240a7815b02c2057c49685b707aa13f42038585091247d4211801c880f17142048407250e12fc36280d912ba06fc3a9857e89fb13a49e4815f02c217142a28197000644ec9ce81b9091243cc27e47bf89d22c2424092ed0b0e438a3c9c23f0ab6242a200c785080110163bf87810e3e1ab43df4403869e20a446a42898f261e5c36287b6850f48bc14f8286847f0a244a18871129610142d085a3127e255c3ab823f01e222742b293c0847f23c4438894b105e21c44a584050b46255c3ab85a1127e08fc144894319ca25443518923004a239c431889d0ac624ec26a84028d4703a42c4452f8d5a03a4508440590e2252c11f85b50ea6102420383dd107223ac0e2877f12161c7c144894323fe4c6c496423f8512250c4ae85c710ee24d411f890512ad08fe4ae82891286171c43b8935047e0f8c438894b0b6e10242038751107221fc46e81c50392222c424890b11e2174c494856502920dd493c8ba90f4224ec26a8950847f21c44a5859f0b4608fc4ab4289880a14bc144895c8a5f21dc49a83e3080a21c44a585b312221024203852f029e0554496837317ae255c3a886a310fe1c7c4698ddf109224a2297c877126a1014438894b0b662444297875112ae1e745eb8cfd0342304a43bc8710396252a202c87112961014417c1cb12691016438894b08121014417891d270920be438894b0b46255c1df891110ee20bc490895d07c61e7493c901112522bfc4964921880a14b248ec8711296168c4ab859f0e42257448bc5c9047d2446488890a92271c3476a4911838a23ea482c5af047d23ee438894a91ef1ecc080489983fa0c8a438c899126a21c48bd895c8d47102420286a290e342546fd893b12860f7443848d591ce2ef222dc55503290a263a98409080a101c2dc87210511100e201840508b522ee2d587a90bb914be20484050a5d227644e87d69143120476084e9037206dc450815f0882476a450c0cb003a109c28b489d836e06e42018405199632d42208427003921c62aa88708d471a8c77e4899a252070c2b7890a912b108c8fa487188121014390921b0b7241e2297c6a310e214ba3fec70d0ece19c466247e38f564ce23dfc437237e4a1a3bac09702391d7621b89428a5b14b484088e718990276324809c8e7b17248d446cd963e3be235dc25705e91ad6386876c88973f742258ff08d47101c20488368a5b15e42bb87210a5919be37388bb1279199603c88c88c9f16ac3bb46339e9a) (ReplayFast.packedGroup 6 0x2e2e5c588908fbf0acc3ef4baf8d5a37c25cac0a502452e360738bb694b349bc54449c39dda13f43db4815818a01fe07486c9098234ec03f8294880b2054165c4050596270c98493b093874f0420281c505962e3452c85b70b9628ac5d7803f110e15645ca819485974ec416593c0916f126c50642cb977e10141df8757171a07142e58a2d14521d4c1ee84cf138600fc33c80e9059628749098b8b11d10b2e05d911d0692409c1938a1b04562de416588b69387133c1df911d069216840749131114a17ac35681fb143a24f439188d711ce1564414819513860c8a5dfd3b1080a2e340e28a2b1452172c3d6910123ba0eec01f857b14352e365c693c0976f02340914a59880a13242678b9514b12ebe9078404973b0ac43ef4b9b87ca4442101c20306f110be074926c847310bc352823905252e5e07080e500392e563698b86972748a40908123165f12245974b8d880a290607486c9024604845c3876302210d8e1b18a4097171f245bc4b8781d2416a5c2c0e90d9249b25bcc2b30dd10b2e40f8811056609f416546839dbe4ab4338869b0176318464e809b01ca1a0a5b9c0e90bd524462e38910969704840918b2f80820352482c3e1046245f2202c405102b071451144058f2a10142e393b1120a205224cc679093120569d88405038a2052596c67511b629a63e48a2185521ba240ac815256a172c2f48a2b099e19d4510803f054640ec1c24a21945619d450e83e30b8e4a9c4a482a903fa24ce790893b1e3d205695a89990d5a16842f48a2b099e19d48138a1b076e0aa481e4499899e126440a9234907b0f4c0fe9370880b071451184050f2918a62e58a69126512662d08867107a1262202c405038a28b42da85a11452133c91f88eb0fe6219c2e98551145a15640ca838b0c52053c06c892a92eb133c4ba4405880a1e560e28a18880b07149d884050f4e028c5cc83991442172c01f8b9907be1e9c50e88010f2928863d383bf19021a541348ee504c91e5614e8c748507171421b928720b644bc1414405838a1e5420293b08f2b16842db8a2d143a435439188e711d620a44338a210716053c1ac8898880b409c20242838b2603641418794880b16842db83d91456286c516884911a623748198867080a28865108b1f89922c662ac85d28ef716d45b6877a962319e48994b05839227ca565c3bf13ad28de1a483228a2f3d5481285168ca3053432849c78d22321a13ac9c7012b025470282751c0128265048f42946b191c68a4a09842a3eda4fbc6750cf228da4e6c14302960072328c6510df522562d78894938f3e2c7a282731c2126563ce92a6931b133c26889d8924712044ca47bf87ae248a195c6f106551cae2b187be8c070674301453b8f321caa281c53b0a051d6e36f898c8b230a8c2c844eb8eb613aa21ec3c5087917d603685f480ff2e2c03f42f5a0ae08c41f08789077a0bd213cc75304f100ee1ed803a88630f04218466b878a1a543bb4629a0b619ac3218628938b13240ca49c3829e0e2a4e0c675241526fe06c84c11dd602547088f8b098209cc7758f44937b0a7c51a49b9a7ea2b124d7c3b114110a1e1d98286935b1f2c5d348bd82420494073809e8f1f0ee415188bc8e5741b4395878e91af16d446b49ab8e46291a281d1370a05268e05d89a30f1121a6022804310d249224d4c6b7000919ae21b8e570cd522ae76e8bc304c919ae21b85c520b622ac865866a934f085c7a94997886e265a4d2c6e70ff11ade35b8f86932f15ac4cb491f8d2e247a4d1c6711709267e06581b485eb0bd413148738eb221ca4cec4e91739266e30b931c8bb70e7c09a85da9333171c8d7499788f211d430d90fe93130a34725465f8be2197a210c5c50841255654a8849150922ae21b88aa82c7058c4aa470b8e161472366c6cd1f2125e698f8268844325e474d8221131117f62fe8d5e932b1a2c6884993876e2a924c7c5ed1bf116562cb85948e13263c7c344df87c208c41de907b0e12137c350498f9ffa263636d8ffe9317168c2d08a6090033bac93991f1040a2da44004989842a353a335c66b0da91c26134862304c516562ca8709075525662cc928700151e3e2bf8463004e1afc3c747f98ad626f23b4d0710ed10bfe3fc82ff212d1cbe2d789588a8b160c6124255886e460a03ec4e90a8a01f4864411f8b8a0f04362811f196e1cbc8d7878f072e1cac12a81ed0e360c2465283029303156456844fd8b8e13f2344c5a315890b463bb82d10d1125f60db92d6921f1d64118890e92f335bc79582171ebd25ae169918882cb05940b1801c92d30b542fc919092a3160c765494389d24f2249ac2c9068d1a2e34e868b004d112e2258d908f2b0cdc2a741a782c2069a373c15f126910f634a9064880b158c20240298392172c69e90c5047a250c1f189a10b8e27bc21e89e124d20dd401489df17ae278c3ca89f0887b07242e590c51286171c21e890513e110f60e485cb218a250c69e83e306ca26844f785c70b6e30e4424870f11a6236446d90370f8e1f243a787490dce15442ac871f13be279c21e9175046221ac957814f13c603641ea81be8dcf1c3c1b282a90dcd250e0e485cb218a34f44f983dd1286415c934886b069227844f192130e460b0447389230f8e053c3a685510ab2279c27489bc928707244f985cb1a7a43144a889f112d2))) (q (q (ReplayFast.packedGroup 6 0x514573421f87660f3c70b91fc83d30f3c0cd8aa2828b0ae41e7836b15d20ecc2d291fc81bb022c00e403395ce0514575920f0065020607380808067005410f8ab306aa2a44155823d01e2094c55180330e5e2b7a019c1fd02aa1c9c44c882b105a209440587f31186088c11388930e9a1d2401980dd0aaa184c0f487f70111094e559835515220aac1e682d7075e0b04331883f108a20944058aff15be2acc5488377100207f418e8f2f044e053c727865c843f0f9c1e282531dce1b3c365821e8e77445c55142d187ce42dc6ef8a350f2d094e12986cf0d961e141e285af0dea0b42129c5c907ce0f143cb81db0b5e1ddc92f86f4828b0514573425186c218220a2c145002a2bac53e80370da617241f48251079e19ca128c679056a03a4420884510221f249bf8acd0eea416c94f84c30166166c128825303c608ac55183c30e7519ce1d889aa828b0514575466386c22e9a0a2c015028a2acc548840d081e172415a83b1079e0d545d3883f1082211481b881710221f2491a937f01662b3404b877501b2451c44986ad15be10dc2b59287205211d423c91bf0c36118a0a2c40d081e2a4488b8663154504fe09f81450039198e11682b5079e0d8430488411022078c981447f8466481a1fdc56b23e509ae183876b04d508be23f86af0ce608bc3314015944e005426f909507f51fbe32e844a855b1acc156866e87f723fc51187ef24ba0fec51583191392134c33a8c4d242a23a22eec70f076e260a1fdc5a7145a28ac86b83e30b8626ec3d186750d5a177438f85510ada225c0ca83bd13620fec45c834923ad25960aa8a1c912f1a9c06989651bc1205635989628fdf434c4ec44df802a137c47f8a268bbf16ac3d485de8d230ee450b44df89be425451344df802a289c3f788151446137c3488a2889bf49742e080e909be229409180c500e2453404f4691a4ba170434889f513ee45340ca84cb112d27de33a87790a1e2f1c00649f594ce28fc62686b311d21f248a6819509962012348d25d0ef2013c33885c1229a06542658691112f27d444b8a2493eb1de481387390cba3ffc80186b314791a463488a3f177a1acc8fd48978b7a169444b935914721c3c4c14897876e286a40aca23144e005492e85c10fde28ac8a681950d4e205453288970996499240ac3dd0976285a3f7ca27002a45ec5164015802a287a25dc7ef243500565d18a23144e005440a84ba937b026c4fa812491c70a942364815a2f228ac2d283b30bb228b41e889bd143208c484a8a252436239481c8767109219c450d88e3102a40ba4dec5d9145a0f448bc8a2b07664254512921b11da1f2c1b582a507e112ee00a84bb144d0a6633d8299245d26ae157836b07e112ee2e084bb143203a45c944bb964612ec51542998532236a25dca1706d60a1a00aca27097600522f5cc4d0e42155447387c70e8d141628590e689772e8c5148a1f0a0a288c25d85c30766308446d87c90cea483c50c82ab17d114162828a4d14a62cd452a85ab21ce26f451d80e90bd615b452389ab032a132c84a8a4f02d61ce40aa8e7e937b16ac8738551166a29541e2923f11ce1f1c4de86710c9e1c343a38721212a293a4deca55247e23a43e486b321ce26f44d8c4cb0dc114165158a23166a141450c85ab01d2439c2f58551143a0d54516895b8e4647645de45058a0a19c42d590e70aa20f14327870d145a48fc47387c70e9e0d848398a1a8a0b170451685bd12b62e3a25dc75f05b31ebc8154023942648d200acba3144628a4513801505b212ec51d8a2f07721d7c4fb85a501d2008c6f886ad0da6128452a402381d2170487391550f5e008c01b86d309821924456811d0ec2453422144bb802a16944e088df0f960f3c50b836b0c110b6616c8a290b4a1d7c4fb86b30a0a12ec51745058d661d7c4fb85a50766128216cc9b114521d7c4fb8505145e29542e182d9245d14163af89f70b8216944e082d997d6236a00aca27002a298452f8b3514c6293451882b507620b645908a5c85b30dac5264015974628ac5148a2705b2294451d8a2f0cf2289c2d587570b82439c074856d017604845a58761015a141400a84c294a3285c5f685ab21ce0dac33c82b507620f441f888450f924dfc4dec56d03290b665118bed05b228aa4d8c9b1137a29424d8c2ab054628ba16cc2d91362285c51485c10b7a2fd44adc4cb12b526b691f83af06c226b216cca2917de0b62509ca13135d2fbe33c8a1685b3285c50f8a2905b2286a5f6ca2d166a28aa5f5c7c917d34dfc4add14d03291a061ac81fd1132256c0dd8e42864b0f7c3d086c70d020c925eec8291f750b9617b82c105c9258e474881911ce20a44b14bd182aa22624d6c9ad11d92f3633284c2947b1c8451e4bc78e422892348c72114cd17663cf86c520da1be437d86910bb1297684a8a5c88731e6421c430985920c22179c2f3261d2f161e2869b0c321dda5b5c47b0c7e11d24b2c9c9016e285a38ac2a90509008e369803721ce03a401147118e4e259a37ac7110e2a076235ac5af2601160681c86b4887315fc3638b6b0872160434689650de9093614e824c8d034404051839106660a4a12cc6c904b119461df85af24fa1dcc34686810e22194404c4bc387324d3a1abc3d306ad2efe3ce80d6976f0f9c65b495787ce1cf21abc35712ad0c9e1ef832700c9) (ReplayFast.packedGroup 6 0x3a435e85bd0e522ef45f38b0d11ce1c344148321063e16bc35184e90aca06ec0fd820f0eee48c411c8df4852f08a41d0820b037a2c4c1df83271c9a2bf41eb872324d22be4160911d06920f843ab80e90b7a1ca45de8be7161a239c386882906420c7c2d786a309d215940dd81fb0eee48c411c8e06849318f450641bd837a1ab411483a1077e0c9c726842e837b0a5c11483a1077e44741a4820b064e393493480e90d7a10e40de82419a1219720dec2b320ee3acc7ca8e071662092433c8241037a13bc5f3870d12fd10e61598438852f08a41d0820b077e0c9c7269269090e1ab459e8b510582078c1da82b307c203a433186bd052e19c467d8c1d04564962243cb3d090e198e59e81e3056603a435e90771d6a197433c866316e91af68a98bdb0235121e92b8487218241da1d0c229064e0e84256c375077e465c1fb4463890228ca1d0c32704520e841b9820b08c608a419383a106e6082c25643a1864e08a41df8bd71c9a0e84231caf516260aa435e43a18d9e2c5c1d081e326f6118a367c2a30e2e1acc367884716611c5e59e86cf86ca078c23146bd95ea225c57e44ef89de2ce20a2c097028917fe2d88864887319c425443a1962e0d4458d4327864e08a41df80f1087245c41059027007e2bac2ff82b315661c8c1d086bd12fe470c8e3800d1f1a1b647d046bd8cba11142458699141a47145fe863f1f1a3c9472e8f8087432acc39185b10eae320c7cc87390d7a25fc38b83a08d7b320c2d887570d320e8607485c5074117fe575803f15ae2acc33c82b30e4617fc45b8de5001917fe7ca8f99093617fc39b4439845210e401f820b15d60acc559889715211a1e154866e88730c9c114836f05921ad2193c03f045210e41938aa30b620efc91c81e320ee1974331c0e916122e5221cc03f04520c9c2d883bf24722a8c1058aeb0566078c83b91251d6e1acc5484327807e08a421c83bf223a0c9c1bc452f87ba24f4559907511cd13be5ba8b470b7a0bda193c2290872082c1df875715ae19e407480bb064e08dc5a54439887200fa256ca9115462bac8b98ab2887312b45488aeb054610e2256cc5b045112ae43a88be845308a45604487856622e2236c5570a75118e7b190231d5110e65488ad70d664ac2114cae704520fb420643a1890228442ce84ef02cd08a635e822884f312041d042518aaa1d320d3c71f034d08a61f68033056a46841e7822904f242c457585bd08c611b447687cb07e209441e784391c2d09461e78251154511b6297878088c70ad48d08adf08da2baa213c5bd16ed0e864be83a08803038c073801d0792109c25543a18b8a28448a8850308821eca13cc229079e0fb415a91a121622bac54885bd0d6608b45f0899111d223b440c87cb05020fc413c87f7156508a61f6803304521d5c1f68421216103ce2e385b10eae12048d8915112fa121c22083c9095a2ec412e846309de03cc4394229879e0fb401982b521622b7c1148ab302aa385c3938609107e2104412881115fe0c845518389057e41cc0a4872d01ad08a63b883ed21621cec1b08a9107ce0f3c15a91a10cc620fc4228817101608a48a386ad090217248d88797097a039c398868711a908a606c81e30246020c1144099928217242d891b1090e1b3c200825d01320e8427547718b9203a43b84089888a0222343c6870d32045a3d9c3c910c91dc636991b08d7b0fb485640238762008a1d7c6bd068d0d2e019820706964edc551434b840e00cc65382d706964cb4019879904e109ee2d7870d0cd509c665083af15662a4457582c104f61c8c2de883f24320bdc1f888e704e22f721a5c01500660d2c103453b8e424454937434b9522329c1b083af0f322bac15288e3069643ea20dc71f2635081e53e8033040e14ec559877107960ec4391841a8ee343bc57542e597b6319a0f4c72305820f441d785bd177a1ca447288e711da2b7c40f88290f9622141f8814f05ca04dc0f4453b802a00cc10382ed85da1cea21cc1a70e3e106e29d8bbc85db10e453e91a1079e0b5c3b88adf02c20abc0f189ab107e2104819881f177a1c7c2d784e90aca145c2a58eb10e7e0bb475c8eb3026e106c4ce4771855e2bea21cc43915d5081e1038a908a7740b44d54207806614ec53e8ab3040e2bac70b8723135e337441f468d819606b229dc0150066081c207873b0029103e53e8aeb053e0ebc1b089af16420d2e41f8adf206605842e292a11779042e3cc85c920da1c946f884c10c92042a10fc7990d8a14ec95c868d0ee1081e5488207211e2a8a103ccb3194246843cc82d7081a2acc14f822d06960b0487d883f106207f40f18c6d040e3112019c44900662b020f4c565035900ce019882b13b22b9c3bc87b3081e08c457485a50cea270405d88df0f9607a415c83c1192a2e6c10f49d9806620ac57385bd13b127d6073801c93b32ba454883b326b120ae4158ac09173078c75b482b8066005457388b9105526c639483810de922e63bc87b505723e6c32e80e91a11225e359884792c61df2415c2b915221acc91f896311da2acc3e587f7a22e07a237ac3d1108d103e1b591a105720f441f8883f108a40cc3e4893d0d5a103c15c836b16424dfc56f8b87159900ce0198ac08d9719c42d787770dea08d611a914484a70d243a641458ae206d2019c033028a2b9c33a8ae8828b)) (q (ReplayFast.packedGroup 6 0x2c2e2843c85ff13a420f85630ffa0bfc47a8690910307142028875145a17a4359923f11d21f241c5819509aa201243ac5c70eb210142d6843d89021c5c2c4897d0176039c21e48738542451a437c565029220da3e2c7c50709037604880dc908f161c0d94423845a0a8c44d838485db072c08f8abe81030204176411f8396108c20284090b961cbc2b2814916b207248c789e5158a2aac423840d04f2047c0c6881511ae2b1a423c1c913ca2af420285650b6e09e40c68887102b156455d44238396108c55f4437845a0a7492744238812172c85880bd8b8a02f41d4842088131fac9cb81cb15862afc21184090aa24ec42ac8279032910262e587b70b6e2b142d184090892133c33a85d314d22242204d3b10812065426a865d2009108e39793b084f313a42e28437012e11d421189a50912038c25f40f38b8a1d5c2d880f304f1102604b899708111fde2e291048fd70c1454247958192121a182c795102a1fdc1ba83bb0b461d7c2e5882b060a393454380a320d60e641f187ad152e46045468149028a065484185818992235a182c82b0b6e0dd41dd85a3029229bc0a2819521061fac54992bb1df641ac54b8a87072e47fc182858111c91fae2d1838509aa1faa41bd2f7209920563ca87f7152a08e440a482b8392277a40ac37517ae172c5da8303872e019208bc2c90b920b4438f87470e1a0c0c11a81ed022d1fde0e58a888fe3423c35f47c196da31323c8c4d51fe91dee2a984cf11ad1dde2fc931489b301ec60541f98b6629c45528aa70aa613640fc474b8902344239dc6a917b62d52398c72706b22264975874c852f07f414b44a58aa61292396c3db158629d455e86f385461bca395c72f157d16663908ae08907166424147178fae002c1c5c72b071502f63eb80bd12b11c562a987210ef51bce2da86b30cf249aa35fc3c30d7d02f6360848109d6053405e84251985156e2ad855314491b3e8a883c923621dd48ab46bf8e32035c96587b489a313642688a5e8d2f01048a144b181921a5c25888f48d5715944cf45e585820f4c5bd85e48d2b1c3c3a588c3118a21bc81c92f48d070b041da88410d06207c9a546938a860b3c1e441578aca055a341c751107e2104418903925e519ae04881a31101198e75e90231f3517fe002925712e114be9c084eb0d15137e1db875116e1124e0aa87f1112512360ac933a887b19c43d944398ce24e0221ac5bd26b1106e009800f02e10d2e6b981851c4d0c9e7de8f4f043236320decb0113121302046c093011a0072019c1bd040e00ca176c47f003901fe008833c806700cc0de83c50eae01fc176823127aa0f8434142ed8066035c03f82ed0f3a1e9c575841b15cd0bb6019902700fd0ae61e2871920e60c0c33880bb000109c613882b9054a2ca2138cb1d05522d72019c2ed00fe09c41f081bd006605cc1e2837907ed0bb61388b73037909c60de807f26562a8c1768033064e09c4575432795ce2a44359852e85db06f403f83df05da1e9c99c42ed954606f403f827107be00cc1e28aeb15222b5c1fb83d906ce1d4c573923f0d660aa42de88e512f612a43378adf0926132c24685c5159a20dc1c584370ac6139c21a4271837a265403f416781d2059c14a41e98c7e130203fd0ad006706f40198695087206f401983c509be01fc3d3823917860ff203fc1bd00664edc0de80330d2a07a4355843d009601fa0f4cac105da4cb40f4877904e10bb60de80330b5e19ac38684df03d20d2c5998365064e441c176427184e22a8a2a7c5c50dce153a0c1c2ab050100ce0de82070066137c256818281031844040808b01351636474881911ce20a438a4081817e184437388010102026a0c1c1bd078a00cc26f8e4d030613be11883e101d2229495780710245060e01981bd078a137c72681e9030600cc0de83c509be393420d81e8885f1df4154881488372a44359923f0552258c559418396522d343e08b3a806707a43bc81bd030600ca0f4c1e9085e06f4277841b26562d7a277c03304162baa243c097024910e606485fe885f06f41038aeb07da00cc20dccaf0379081e064869f0bfd07a62d881bd01921a7c43241bd837a07a484582068743441c5de4207840e29f211cc7a717c9081e0f48207255206f2103c20701ae07a2103c20708362c7411c8b3f21620e845af872307aa16f43bf88eb0fe6239c41481bd03d21cbc8398b5b0dda055444980d9052a04840fd8a3725fd106e1038239167e0e845af8723177a103e474881911ce20a41ea829d0d010e860f4908f0379042e362810a847342b411c84de85cb4bdc0d54207840e42c211cd11703d108a6364841083d329f45518229037a07a43d383bf2202082c726823883d32b040de8229040e07a4094c6930f3215fc094858d071a1afc3c8863d0de507a617281e8869f03848f6420782e6081a167c2cf02823a5a193c71f0e424c6c5ad42ed989a2ef420d8b5a85cb08a456081bd05ca0bb454842e5958206f4659840e852f3c9c5b48fa684732acc57587c1152107a6996822915662bac0f4837705c908a601f8239037a42c467283bf0f4e2b2c5518015076a2bac3a983d722021c8c548822d045108e655981bd0cda42c20dec1bd15cd08a61609251069d06f614b82290742082c0de8b13077e0c9c7268afd07ae1c8c9348af9058244741a483e10eae) (q (ReplayFast.packedGroup 6 0x129e0fa85cb081a15f42e6936903c61c440918565014911ee68482290d922d2c26080190912193450744638ab22a7221dca890e5a2b1a212c7250a06432a12ec58b0b2e077204cc1cb0132154412e819504f21432140c5cb081a4ecc33c857d0a2e0ddc0f18ec911623b1a12ec445102902660e585cb081a02649d98ac30b6e168443a409983962b0c2e5840d08762a241408ac70b9246c409080b308462b1404c839309d60974212869908c50a062e5840d03962a2411683d915860a8c0fa857d076a16dc3598025094e1cac47482c109aa20645558121032a0a042a18693012e07ec579443b83962b0c0fa843a84a32bfc9758250887702c42d6857d0b96103424085cd26d2078c26a8195012e107c2b8874b08ea11ec61689250c2e10ec2c581dc8e631564569472f8aca09e221dd2ed0876032a395c1f50b9908fe63e823e8e2317446f98123087a02940ad91928dd329642bc46bf853a08b4126824f0166125408e8bdb00091a8e2a888748d131544462874e8b9b15f42e58ce1081915f60e58a9a8af3072c55f455b93e627bc4ee89e912ea277a128c3510e4e09420fcc1f503f227822a5c4ed05d515061e982c10b660d442a987270bca0c842be8d9289b30a7c57d44ab86a20b043df43058a8220b2100c55304010c0e3908727157108ee4a789f084030d4438841f5818607d410081c5098908062e590b1177e156a0fac0c303ea072461c41f5818616840fa93c7095a4eca0fac0c30b9a173c2d182d704020c14165852103ea072c0a4830307760dd45df814507c64b1c9e7865d0d222adc16487ff05ca4bdc7aa823b23bd0c0e06185cd0b9e15e42bb85cb081a1a243f89073222e2b0c3388aab0546055439386e9095614c20fac2010186072c0fa83bb06ea0c0a0fac5cb03e9080606192690ee2172c0e581f58d7e1a220d3c14902890236058808c818f052426c40c3834e072c06185cb081a031c0fa854b05ae080418282cb0aa61a460aa87308a972edc5554201834e030c10080c68787231c3b64253a766063444341f583962b1416b85cb0f6e2b0c33b838511b61f2415986e30d5a0804773830505960f9c1428aaa834f031c06182d70776069c10681c50b9628ac9e0803f22021e842f482b30f8a133c3b88a22834f1a4406340df816210f407283c9243e0072063c0df03962b1c1ee85cb081a030c56283b9272e42c416b87b1034e0c14165926f0aa612ec390898311ca239c9d9870d20721f1c3b3867104a616b491684251d42031c0fa8d0c834f172c20681cb01862b141dc90b1034e239481c8767070a19c498c8ac2834f47fc6268bbd1556069c55f40df8776030c16b85cb01be08349e09101204e2e143d640df8776030c2e5837501be0c0e8358e4d072e0b5c165852102920b9420d92e481bf0dd42a580a28187172c06180df081a4e5c1e181cb0606154c2d7908f15861a8c9d9809908020bb60db84ed05d91a8e2db88748607037c0e585cb0e5642c206fc2d717ae1e741ba91710419030e18181cb0b9642c49cb8ac701ae41cc88b86bf0e5e1ed43788aab0e72143446b93bb031a030c04b857101bd0c0e181855b85ae08341e18757038a4f04516911d204e0d2450e87232426239c3e3874d0ab61a8c202430386ea172c5da92a9060521d633c84cf1716174a437cac5070a2b0a3fec1551555120e2cd848287f30f0c1ba83f88a974f543d843f98f4e0fe2242c7e50a964642100c5cb11f62eb2070c3e5040224d2060cb6b08f6195c30c8617198902c611b80e1090a0304058408d811a048c09280e50791152e325854a8e8303a458442fda5c60bf497745678ace3c2238dc4ed27291ad62d08a228cfb113c7f3460f808a4eaa2c6cd91134e3e6a178c71b05e21d02268c98d09a227521b7c4710cb90ae611883c1177109ce3078661196219f2106c2cb0fd614840e287fd27620ae45168553189a1c8447388eb21021fcc1b7902702d61ce450e8965112614cc7478e6901b209cc21580af09820834730436fa7620eec2e58a290f5a313c2c642b9838a1ff49d892a9276228a42c682c906de0ae435a458d945a1acc62687210b1a28723fed3b10776275c9d89027038a4ec45df8a29143a28ac142c5a30552154c2d9872706b21d3446188c51196205c412903910ce0a149c485d30db20e043b342b986de0b241ef82b8898b168c51544018b5a120420042ed8eb2172426242cb8fd60bb404082cb0ffa2684813873905fe0dd405188f1156202bc6328c0a8ffb0bfc963902714f62b942078ab085ff071451242cb81020bb43f581c5144a41ac57083e315ca009483583e315ca1acc8138ab111e21632040c2ed07761fac17f848b05960dd43fe808109160b2c1ba92c7039200a44378b050292055c4f889dd20a2278a437c0290392122c16592c707761e9c4ee89f32022103c4f147fd89160b2c1ba85cb10de1ff494c440fa4261c8c207486f89161a44165408197ca3bec835839710de1844057809101160202437c48b10de0b2a3fec48b0e5e0b2a17fc2ed0fd60bfc30887fd258e02f456e8be51df641ac557839923fe1c8c0e489e9015e0244045801d240e103c04d8a788ffb0dd42e586910e5e4a62348c3e320d510f6091812101160f2217fc2ed0fd64f040e2840510ea28b44408ce5204e28ac50e85a323fe239481c85ad05fe) (ReplayFast.packedGroup 6 0x234c46c8007104a20841518ae10aa62bfc8078ab506e6042c2e481450366051c28884ff02ba09b400e40eb811e02f406081f50cee0e1446d87c916f2133c2bd8a9e8183025c2b880c081bf023c3af80bd0ae2019c0fa85cb0f5a037c07586a7160a0d743af8677070a072480988d313c208ec8198373177a1d0c7e140eb811e037c2d1875f017a0e2c18c81f90bba2c1206fc08f0ebe172c3d680bd0ae207d404b875d01821a9c06f8677043e404a06fcaa515b22c445c840c1883e0302047c0df0a820f0c03381f501be150455383b515da02f42b8809704f217248cc8ae3152a154c23d8ab706e6042c0a281b3028e057404780e30eea1b3c059849915b5037e05e857103ea172c06f8aed0f5a2a9c3ae937881bf037c1ae81c9017a037c0f98b0501a616dc61c89e90ab6133c075841b13d613a44d28147112907ce06f80bd03ea0e2c96d874b016619c4582835d039227844f58c4d11ca20443ef40df80ce02f42b881f5012e07cc13c827d083246642258aa515c22a4c2a9847b01be2ad2225c5a107ba133c379841b151d10661ee8067017a15c40fa8a9f15aa486c2a988e710522bfc55780df86e6037a13ec5b715de2b7457285a10aa621d20f9c3bf094d02f60ca81f3017a07d413e440f9092278213ec4af05ed07ce05e81f30392279a0f9c1f3017a019c0e483c318720efc3d38ce5256a40444f489f30ab216044f142538c6600120f9c19503e602f426a835c83e702f403381f506ba0f0c17b83bf0b5e197491c9076817b065403381f3256a156412980bd04fa0a06387892916cd09f603381f515e2260413e87230e422adc57183730aca037e3ae850c817b019c0f981f5017a4ad455440bd80ce07cc0fa8253154e118c2db8281153e02f41a4837312b62a6205ec1f50b5a019c05184190de21bbc06f840f017a219408c8fdf0981103e3f58125024630142078a990a8646da06fc0a30dde0f8488e80df0722042c923441987ba0ee42d181f50e7607ec05e8aa1189a2394474903910321d9c3388d3b0dee1fac356937084a7019c0f981f5077e1e9c2d79305041639349b287730e1a094c2ac8419152e24b454341f383e607d42e8865d08962bb456784af8b460d9438788490ab24102225c57b0b6e07d44c090771792495c8a9902520c212bc9e3887515b507ce033820b032a17340fa85cb0b9e2f240f8902303e62f6c3ae800f0bda159422187ad0895173e0fa80670b9a174432e85ce8ba32a945538a9d09ab0acc26a87c48b9b019c0fa83bf0b5e48e432e83bf0b9a173e0f1836520ee2b3c76385cf0ab2159477c45cf95de2b8439089611e0d173632e8aa51552118c54e82b309aa19bc35987eb01d244747c88e07034206ec73345798f8e229a047c08f209200722b5c40108791506105806685871564161451781d21af2185cbc90616495c8a993668a1b078c1b28ec4894f025c2b88941083e4c1a24bc3dd243647fc5de8a7b14e61c7c1b983df1c9a0584997443b94de2a0c9b68a72849b093488e44238392277220dc5b70aa61f02205c679016e1f7a1e1c1c913e10d760e489ee85ef07244f042e7812e211c5d442c5812e342409280a901aa012402681ad2276106a126c39104990b0e26a8747127e1b82151c70f0772078c1b2857b03ca0b9c55a82bf06e62d0a140c9c5110d09f65788bbd04ab0d948ec42538fd62a642078aa8849b03a4875422f8b6a007c0ca421f8ba240220f2c3b503c649020c6c6b90f6104a6157835c8133038c07384010196107c2b884ed212d019e9cb818d00ce072c0948abd0b4216dc0fa8a9b14ea0ed404c80d90b96079456289b90ea21c3c469903701d22a241ec822d106206fc160814f15560f9c8fc82890a1a1c7c12983c3012e0d242b881b283cb072c0c6806714ea07d454d80990f3203a48788a89071a0f9c10f8aab08f615e20c6c1cb158e072c53a809901d22a2411685b703ea2a6c1da82f715560f743a98129157a03640f1829d06ca264435681e50ba206341178579243614ec472827d10221254126422f8ad6058412a41e583ea072c54d8a7503c604a455e80051792454c92b9023016b3ff47e684971ba9019e0e58129157a16dc0fa8a9b14ea0ed4498809901b22b0c26780e915120a8c1ec822d050221bc56288d30ea2108c3c78915206e205c1178831016a1ac40df827f05860b1403381e4850302640e5812908162af45618a750b4216dc0fa8a9b0d4621d41b2850d0b5e13a49938280881703a421d412983960264205851714ea03a4544822d03ea2a6c1da85cd053a0d942e88129158a1d444b384a70e3e255c5554517839629d40fa8a9b0b9617349b481e30b9e17441b28517158a1ec4424870f1dfe40e43444517839607d454d8a75076a02640748a89045a2b1c3a9829d094e2aac20580e70d264b62253c2c1069a494a205c1cb013203642db80e9151229d456182a3045a411c56381f515361cac2e884d5032a025c205447b82aa1502205c48103ea172c9b4898903c6198c667840b08ca11ac3db8cc1141a28ca167c0df021705641674099a72e129c0e5809903ea172c206857d076a11ec54489852766042c4dc88db03c6204c35f44a7894e072c0fa85cb081a15f49d983b508f62a2456383d9045a1d4c0f186bf101e40cc4188bbd05821c7c555931b0dd111ee253847b0131))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac2c78ab7029e246a08fc26d26362afa08bc4c90b42156446b40eb95122a5c841826d11ae2a1a040c2c1069a0ce2033c2310d9203a48be83e524d900ee00f806704da00ec55a8117077a2bb43a885a301020f8c8358aa513260b04100870f16ce2b8446988d911ba208443392410b6e0f540f088310456165413180c9018a02fc56c89a5163e2b3a040caed0b961eb457780a30c0e0dd4552407d82ae27d201dc07d022e007c033826d0076020426780eb150e2adc5968b6681d702042d0803b05820d44075813701d6020426785a1007601f408b801f00ce09b408f82a903fa076c57189491e35047e08b811e81d700ec1a882c10102168424582d700fa045c00f806704da0ef454a89550ea20edc38782010cea181c46988d911b62a3c3b48a970f8e1f2416181e115160f5404b8949106219a41158382810300ec08b801f00ce09b40408aaf156e03243878b67090e23640758aac8103020401d807d022e007c033826d077a0b041a8822f07c60fdc18f85a3026f1c3c5b391bd11a6236409b882510121f1c1e982a903fa3544113831d0aa2020c8fb431f95b6032415481fd090e19744c08f911e3e06a4939811a845f020401d8117003e047c3878b670c0e236456e87c7019235442438730823f2bc42db936c810300ec03e8117003e019c1368a95150e2a343878b6706a2032446c84870f8e420c3a7403b80fa045c00f806704da172c3f58081099e16dc01d83e3254e41ac5538a990cea0aa414281fd154225242e3893280771eb40518375154e19d401d408180fa1fac08b801f00ce172c04083e320d608bc54f408184da0ef43d6808101460ff40648375073204941c38268807700ec5544117803e019c105826d0b6e045c55a8aef023e2a4c256936d1549047e1058aef04da2ad490988e710521c8c1ea905724d20d2455282c1063e07ec90b411780ce01f408b811f0b42133c1ae841b07ba007c1368385150e1acc343438584da0b0439183510956484c46b814f11ce15644148195063e0c1445084f10ff10d76033807d022e047c2d084cf003e082c1368ab903b62b9400f806704da082c55c8a9710020aa40fe872f0cba3c7a08fc01f00ce081c2db820b04da2a34557936d15b9045e00f806700fa081c2db820b04da1fac0ab80810b42133c08b923f11d6219c2e9811f08c6106c243830515420314168c4f11349047e2a981f8822f019c10584ad15510206557842f15b901f600f806704da13ba033c067276616840e58ac3099e16dc08b807d158a4d0422e88dd07162afa03ec1cb01022a2408b85b700ce4ecc56184cf023e16841688abf06ba174c03e889113321f24356880480fb045c0e58aab06a2007c03393b3023e2b0c0408a8905a22afc0ab85c70b6e133c2d085d3111e1f1c27485650b5e1d343a7871f0e1a45d403e80030a310b4600f85b7099e16842a981db0ba62aac44887c905a10c162438b8d01350b461e286cb1441076e2db8553060a2bfa08bc1cb0b6e019c9d98ac3099e047c2d0801f153602042048a890aa6174c448888f0f921f1c1c28371022e2b1433a8a20822f17241e082d103b6045a1c2ca8905471a4455540818102047e03393b30b42072c56185b7158e133c1c28abf023e0a8c544802511d60e2e43385d306bb1cbc40a42a3899e168400f80e91a1220542e988d7111a2aac81c835c823f072c03393b315860e1455f801f02ae172c54d811f07820a8c308823101d21b9c00e83fb011611040ca88ab0f6a1fba1c2cac7099e168420d435da6822dcc562406780ce08be15c856a8103483c00f40678916007c03385a3019222bc0e58a8915862b1c3598081076e10e42504081803e2b1c56180c9115e2a2454d808125b61294117433987aa124a195c5ad0f65060e1e6818285e70e7c179408fa3c2023a176c35d15cd0b9e268801485970f4c21b42c58dd60caa15cc5ad05d90a8e06282b884fb071435a40818a42020213cc0e70fed09b61de8e4c84a316dc213421f93160052106c2d7041907e616b82ca82af02fc23f414584de26fa04cc3c5269d023e1cf833880cf007c9d9820703962b1200fc08f0846019c04c801f012e15c4684812505ce0dcc16240bd8b66117200fc067003e023c04c814503ea02f495a8a7115022a0c424906f092d02f60ca801f011e02640a281f50b6e29c453c8a7f150213249a088dd10ce2c6200fc08f0846023c05e801f032a15c413c8a7a803f019c2d78917077e023c0fa801f260a39342db843b14e1007e03385af122e0efc0478099028a16dc53c8a8314fe13242ac801f11ae29bc93a8a72817b019c2d78917011e02640a28157032a15c405e8a79150629fc0f9c4cf0835055e03385af122e023c04c814514f22a0c264841a828b168453c40c186ca259a04cc08f01822a040fa8a71084602645b3870f14ee2364075c5590af103060478067077e1d5c0fa8a710846026453b842114f609447268a72817b0efc3d390110589026604c8d08811f019c0fa808f018202f495a85a30ebe072417b89f3081e08ec38785dd11b20dcc18c88211072055a05ec0c1078602f4047806701bf1e9c32840c1817a15c403380971a120494173837301320b12047c0c106ba030404781f5039215ec4f040c181be1d64047875f017a15c403381f5012e030435380eb154a2b643878b671622) (ReplayFast.packedGroup 6 0x20400f8adf15ca2b842ec8a7a8103007c08380810397462c5744081837a053c08380808393024408f4081803e462c5738a7d15d6007c25887ed1092234c4128aff15660f9c14480810e3e2b342aa8314837b007c8c58aa2829f041c0a781bd03922b8c0e487790dae1ebc0e588d32066007c56f89ad151e24f48aa80e9175d072e00f8adf0dae21242cf856f240507261b086d707a21c8490d88e70f8e071400f8ae90ade169c90141c58e1e1d220dec01f1546041c0a787790dae0b620a7c107231604dc00f8adf07a2486c4729039081a007c5748ae7109212c43f64137803e2a8a08fc09b0249041e00f91c9006503b600f836b06ca2cca063c01f080d030e2b985e08183224c994831c817b0edc34183f0811f0f742dd87510eca234c81b903310fe24ac294877e807715543a74029803e4a52012cb61003f072c012801f007600a49e0808f017a041c0a781f4811f07140478a2d00524f0408385a30bba08d2014c1c51432047c9e080290bd203040de82fe8053023c51685b50b4600a201dc01f276100a68b58be0803f0094061803b003e1d7c014926910d60bdc0e4808f047627ca014c1c9007620ac00f83bd0ebe00a418c85a3011e27cc72685dd0e42278c39c82f706ea031a061c03b272d02be3d38098804b07240618025011e02bc67287a7038a04dc4e4801f013308e404c4025804a030e4f8803b03b5009611480af004a03b401d8107018607440fa80bd077e16c491c820d046b0bfc117c0e923321d0413c89b2841b078c290814581d20512076c229007608340e2803b01da2862106c20d017a154c0e2852114322f1c12a926e804b4f044f78c39003e00a44f5802510d608c493489e326a21dec4f4402593be27bc01288e70f8e1acc00f802913d630e42a987210e2a133c4898746815f172c05789e484530724114808f13e508a601d808f038a28b210fc0c920f508061b3846c837b041c079c717036e0ea4200858881db041c01d8a2914562894012820701e623a450b80d910321642057c03b2161023e04780af272e023e0de808f0ee2041a05ec1c51435023e05e81bd00520ef401b86d301da24344d1808f121d02f605e81c5003e07d40e489ce817b06f498481c5037a4ad410080bd1296007a05ec405193e087c17380bd063108060de92b501da007c3148c9f0392007c2bd89ca81db08c41de87590b92281401b86d301da24344938919073a317434e8906837b082c0de41f9890213ac14d8922837b0714114820103f21d6408f93c1020e03243c481bd05fe4f043eb8106845308040fc92b507c629b40e489db020e03243c48107090203242e485cb0e2e438c297875514b615d41878790840300ec4158201007607e4014831903920ef401d85cb256a0bb4142895c840300ec1e141f9803e07d495a8a1b03a2076c2bd85e881334ce41cc809883e70c0c47841db838a28aa0ecc22d0f7106be11480e90d92130468488d08187032434f83c520c903060e28107007603040578ce5098a047c50d80c3029f032417a411f841a286a060c03b020e02bc0608ce50f4228ac05183490aa61c3c8208b66818300ec08f8a2d0aa61c84060411f815e041c672803b1455041e01d840505fe053c0d781370076071408f821f0b6e17a451184cf020e286c90780c2835f00ec0e2820d035e286a0dec553050106be01d811f029e071410f85b70bd2288c2678106829f04dc95a80ae826f00ec20282ff029e00ec09b414f8076101417f803b038a047c10f80af145628b451183dd0bba12ec50d81d1120a083208fc0af0416047a0a2c0a52331047e08f803b080a0bfa08fc03b023e04de0e285e904fa28b40f98a22823f00ec20282ff007610140578b9907be05ac10587a7038a292c39c89651d1d041e22e8a2a817f01bc09140af80764ec204ac1af0366022c06540818d8a1724083839b046a1bdc32981d88077007c01d8095012e04940408caf1342031405f830505a2019c0e58a89157e2b1408f80af0af9047e2a98cb707ce0a8a057c20102162aaa040c095003e00ec04b8125018a02fc18282d100ce032468480d901022a3456e8ad507b2486c47587f32766224c1368aae8103025400f803b012e049406280bf060a0b445c680671a1203640e580810fd6047c1368739015e2aa455085530e4215c454c91eb10bd047e5638abf24de23ac3f9892b029e03aa057c0af17c902062d08080822f12e49ce40818076025404b801f1a1203640338125018a02fc18282d1039616dc08b826d023e2a5c5728ab903fa020208fc11f151e4db4558411f87ba486c2ee88e710522bfc9958ab6822f2b1c5448abf0aa617741b28ac504f614ea075c5710d19025600f803b012a26847ce93b3032a007c01d8f9d012a32bc9e3920f1342132436281bd0ab2072c5448ac50b6e0f6413a85d301b2222c4469037207206fc5b38a9b196e07e41f387fc812b065400f803b1f3a025456e8ac90b6a007c01d8f9d00ce2a340e58abd04da2abc9b6869103f22a7a04ac01f0076019c2d084c9012a1cc42db85d3111a40e400f803b152e072c563826d23d62ae40fe86911e9207e43d38aa916ce2bc204ac4c90b42007c01d8067039603ac1ed85b50992168400f8559022e174c445888d083640dc819903903f21e043bf86ad0e3e047c8f58ab11532051404a876316ce)) (q (ReplayFast.packedGroup 6 0x40ab815f0dce0244355400382ae000c014815f0dce056c0e4402982ae000c000809480070ef400083f707c6028c88e826d00661eb4014873923d60874605819a800301a405e800300ce00041368375256a25848f580290066032c18e8339062a0f0c3f685dc81970c2c12883db02aa066c1a481fd11323984416819d0fe62d04091400180ce000c05e80c106e20d24019800101960874185872702aa0e1c0cd889907660a9442190fa8197095418f830507a605542dd8727113220b43f981bf01b23422000c1d10006000436285c900ce02f4060837123d601a40ab803303a6031412080e700fa07b409f81a10195045e6bb8d83088e35f2065c0cb04be479c31381168483074409141ed83a603140e8800300021b142e48067017a03041b891eb00d2055c01980e700fa04fc0f681a18cca44bc25e8593273606849f041ed8196128c12f81951206354c22a8f3c83a704940e8c0bd0182055c06e819d277d06b612a81fd063d03ae22984911bb500060338003017a03041b891eb00660fac3d880290e723d6c68c8fa7042e083c6cb8f15012e0bbc35d800103a1019e0338003817a06b4075803300061fa4060826d004a47c40e940eb8066483c3d680250181000e0d680bd00d2055c01980eb0182000c1de80970116024406e851f033a06a40f684ed0bb507b61c188ab027903ae11880e9114a0a441f28376800702f40d68003018203ac0f642358eb61c2436e901483db07b40fb804b024903ae00181ad017a01a4019826d004a325c3d683f30b921e5c07581ed1bee188c0ca82351aca3dd422a8f86846b09046a98d8d078e098c15481fd0469098e13a867504f1090610b8f3d08aa3d0a0f6d1e70c4e3a7408bc2171a7d03ae08b8d08800706b405e81570cba07b430d8619018209b45c68571027a000c07541ed835a02f401990ff238a030401281d38f5a17242a641ad817a00cc1b883750f6e074c131858d24c60904074801f1ad23e9c0f681ad0051098e0e9837500661edc0ab809701ba067432e939b0ace3e6c27981ed02ce007a0e9c37506e202f40ab87e503a603740ce8c6524464e6c0748647098d074e0e986411956048a0e9c0330f6e47ac90780290e7240820d6d0ff18f1050632b90ff253d032e37b81d30df902f605e815f033a056c08f40bd817a055c2b281ad0282110406541418aca250a077c5db071e099205ec5c500d2055c01980970116024406e851f03521844278918902c6176c9e48549071e0b4c21f88ab124203bc4bc8a0b0ded02562b2809480d3055c20387951f3a02f404880690be207dc06e84f301160b4c20785f90be2196408591910d5101a606480690d16401c204406982ae02f406e80910116101c06480330bda07dc131909b028213b41cc80690e3a14621ccc38f2505098e05e8091080e17b40fb808b019212040ab8583081a03041de8263073e0e641fb840f833a19aa206c43f0a9e190c942440981921e242974407819204940ab80dd0c22032409093811f3a025c074810b0572247c32e80290e722f9400f8f98880b0ecc8fe427188aa230200fc01f04e100ce00f8032802b007c00a43fb803e23da1f3c01f14290f6e00f8cfa879b007c58743c7803e2caa1e1c01f16910ea600f8a00873b007c4fd439b803e2bd21c5c01f09b90e1e00f8ae8870b007c4db4361803e157a1aec01f09c50d3600f8ab28673007c598431f803e2cfa18ec01f169d0c5600f8b508617007c56f4305803e2d6a181c01f16ad0bfe00f8af885ef007c59c42f5803e27f2176c01f14890b9e00f8b3c85b3007c52442d1803e29aa161c01f144d0aae00f89f88547007c583429b803e29f2144c01f15810a1600f89468503007c56b427d803e27b213dc01f09b509e600f8b2484eb007c5944255803e2c7211dc01f15cd08d600f8b4c8453007c5af421d803e2acc2e0823b155608743cf81c32166287210ec01f04522ac45598ab90e720c0c11a856f0ada087450e423b803e2acc3d5801f20562aca11ac01f046a439c5594235803e169c5594229803e4254559421d956205cc0b58aad003e054c6078c1107ba2acc2e085b90aa2486c74788e7038642045558e7f0a621eac2738ab50c2a132c557420d803e0d8c00a41f59742087464241e783862b0a0edc0a902324cfa0e8c9c70df21bf4360865a839f0e346f541cb80e6110a0dec01f15d5066e00f8a9082bb12cc29c40c1803e00ec56040bd81920492040c155206e2094060403b803e020401d918b0336007c019813702ba007c1e7836107622ba455987510e1e2bfc16080bd17c6209a0aec137037a007c0858361006608f4574870f079e240457386c7055e078c5dd8bcb116a1fb4338830b06561bdc75c815d01ca24bc0f341bd803e0d8401981bd003e2ba45598a910ea21c9c0aa85e4837b007c1f383cf047a00cc1e3801f06c200cc1d8823d15d22a443a8870f050e0a7c11689af15ae2f2c41f88410ce220c4408881f057e120c85c80b3039d066e8c5803b003e00cc09b836115d22bac0cd85dd0fc21fb41678ab28337007c57584d91521053e8b086e28077007c01d8081a3162b7a01dc01f020e072c04081bd2316007c53e801f00762b3404b801f079e0d84091812501b2031406488e10fda2acc3c9810b05562e5c548403b879e1c3c1b0803b119a1f2c0cd4081829e) (q (ReplayFast.packedGroup 6 0x58616982df0599051601b83e101d248ac8cc411b82a2054c5a240bf82f634ba01bc20302de00da051c5f112a500de1f08203017e2c0c82b811b0146379c01b902703e242540d581610e1e051458a41ab8eee21320b0cbf9005502fe0b083730692080c08d9027017e06aa0b0c20302360f846f380bf15d9046e10d83e10406046c0b080a31bce071436b90570d4e0d9c56d802b16220acc7b2411b82c208bc1b9801506920f841018de7006e1c7c08d85bf177a239c3e3874d0aba4534568422f84060f846f38af082c3028c01b871f076e1c3c0b0821b043e231481c8c2115b9087e1b2874882c3058410dc203006e03a42e0919916c622b48a841618146080c0b08367038b462c00a4161806e1c7c0e280a3a04e0f841018de7154e409c0b08aa507c2080c6f3803704361e8c39986d10b8600ac9bb80a312da2a8433b8a1b066a1a9c0a98e8c8437409c554902702c22a941f0821b20ae0fdc01583910cee0acc92284a88437409c01b871f04062ef447387c706920dcc145874d143616fc2ae914d153905861018b03064a02fe1b980370666080c81383e10fc61eac05f81f1212a05842f086430ace1cd423885f1140d080e8138137043606f401f8203006e1c7c0e2cbbd11ce1f1c0e2421b864a086c8ee803f204e087a10dc0370f0a086c1998410843f0684015421b806e1e1412642038692415c01f80370e3e409c101836505fe086c1738bbd11ca40e491782cf05ed086e1f0834907ee0e4405180370f0a490a101d02706ca0db4176403f80660e1a01bc03f006600dc1c3414583c6051208dcaf104362b8a065cf950db23e5a05fc3e1019500fe6fd803f06e603a409081230222039405f811a8197032c3d586f90722178437d8617052615b4101865a843b16ac01941618b1a408c1358d69041e18da01bd027007e0d241b980371376425410e870f02c228b45e383a0843b0a2c5544161806e42542d39027007e0d241b989bb02c21eac0d583f50e1e087c10e91cb0e9d087646290392682087456a421f8aae1c3c2bd88a70056231411890392682274c338821f261e4c8456e8721203906ae5528aef145242540d58ae0843b03a41178b631b66466410e8bde82c300dc4dd803f06e60d2481391dd0056058428b82e315de15ec55442e385c6427c14542e3a13e0b8a0d5c15303550b8e0f1857b0b323c52145ca1b1542086e1ee897a83e307c48a98165808a04920adc77722c500de01b815b02c30f945b783fc82b700dc81381a123ba00aa01bc75f02b61b5c01b87ac82b708ec01f816106e60b0c0a9815a82c300fc1fa89d706e60d2481382c3026e06f40d5815b94820c2a08dc03f06e6409c92a80e505c500fe126803f0145019610d8fac807f0a2c17d83e5204e44741c78393072a0ef419f8341051e0194058816102361af4091812100820594052815b007d046e2a1848d01ba046a0b0c1210792040e099896e80cb44741c783bd07ca0cfc147806507ca170409181211696010405684bf020644fa032c3e502c200dc0324161a23a0efc1de82ef204e0f941c7833f051e1af41a086ef02460c040b08fbc8603048c81383e50d7a0d040b08ec7204e0f941a086bd024605847b18263848a00aa0b0c161014a086c1b690cf033e00520b0c16104c50bee1f291e285170a2c76142ef8dda1a9a171c3e5075d02de13e80b7050109e605b802a84d7227479340d781ae1c64135827906f50b361718d8880b3016474a82cc85c70b4c16f844d1af50b7e22c867c85a736047fa84511fc10b36227838a85730dec1be827987820c2213ac5230a4a3a1a106c01506c60df47d6837d032a08347db84471f6509b65e08b8084c70db400a425f832a132c0f342519f5e3ee42488dca848315b476e422183862af210ec07308ce455a10ac2e3154907b6312864e83bf477c0ef8455088e35ea0efcd75089e3f1a0e9cad50bd62b720e8c7ad0cfd072633f937c835716e439085570d2900ae0158a1723160a6a015c1c314ea06ac0e48a8303a229fc14d802b15021e8c2e1896d14f21a9c33a865d203107460e18a750536072454187a305bd072614d81c90ada0a6c2de83dd03a229ec0a98557189a239c47590810fe614cc0df842b01b2228a0e8d095053507261ee81c914f60db44bd41c98392158414d41c9838629d40d58a7703a215740e441d18b820a6a0e4ca7f14ee0a6c45d921115021a9c53c867509963fda0d5c8ff0535069e2d388f8834308ec2bd813682bf0a6c0adc1e3026d05368968bbc81eb405c92b902317b60c9a076ca790cee2b6a075ca7f16222b62065c7ab220100b601680f5017b0e941c980bb0ce22e0a04dcd21021a360a034c34b031e061c6974067877a4292014c2b90802261200fc2fb06f9000e1e686a71f11000600180290182019c1e0801f0052000c000806902ae048c09280e901ce031404d813f129a06ac18081591dba47ac05e822116aa183422388c9239e11542fe40bd86062a2c1a98aac80cf00040d3401f80060004019809700ce1edc32e800b1f7e03b47cd801f07de10c41ac831e812b432c8ab872480cf01a404b808b02ae000c01481af0182077c1e08001012225341808edd25a2037408593bf059a13b4632819f029a4f0c8978df11fbe04644ff844900ce03ac5048f8680cf3eb479e82151ee900a60008157012a) (ReplayFast.packedGroup 6 0x105a13ac44521f109c6222843284d31114216412b888a04aa12ec44504f5065622b819484a313340ca424d8aba065211ac4d7032908762288194841b113c0ca40cb889a0652062c0cb018907e62e481f880b3113c02c41e98c7207a203dc07b1075081e01a827083ff05cc1b1403b87da00ea0f9c17300c907be08c869683db09e49ee41eb87b21a020f4c06b03de07fa0eec175030e39ba0e9c56d23824bb20e7c01b262d05962f9914e82bb114c0ca414b855e0a941cd40f98296383c07c8d808297044c6914117905e247493e8318822b41ac1dd814906ea0e5c41b410784fa41ac2f140d7869a04dc0fa84030379032e13a8e810a564032062ce771fce149c7f74085810a065205ac19b054a0a2204ec23501961c2204ac63f012705742214065a24e070c4f2405580de3a62028c04703d9006e009801b013d00462a4809d0a8d003600680c500aa00441038033243e005492e836303d6014202ac011069200341038033018a487c00a925d10d20d8a008c00d018a00440218124802300340628011008e0492008c033078a0034062917924ba081c90f806504ce0e6410e8055012600441be860f0ed64552032c0c502c9004632e801080a3019402880d680cb052c02a4011802a0194008806080cb3d740328ebe802337242488220801b02540908757043a00cc8bc85c10516003434d91cd0ed62cd40ee8033012a049410e90e701ce45b46fd8032801b00cc04a8b35043a439c145925d040e45e41e2864f04d20e7c285812504ce0ffc08381950e1a00341108015231a074a006c12504ce439c1ff81070cba073c03e80e901ce02d48b4918900220cf439c81f3001902d605a8495091e373a083c487002a041c110836d04a212548294107802a0db46e58dc51b8e123c1104095806617048a68033043a025487380e70b1e04640f483c5022a193c14582070eae041c00a811702af13dc19b4117832a00cc10e83c5210e4974103917903be2c9c5e28bd903ce045c0c28221049a132c36d8d84812b07a401983c5022a193c0ab821d21ce048c10688f9231a0a6c06e819f05e6025409a420d824600cc14585c124ba081c8bc825d229a197404f80730419097601983c5022a1c6432741e9806608741e281150a0a193a08ac28b0066081c34d825d020e0aac151829703b60a4c01991791bf607a40198dfb17a600cc0ca8207002a497411084cb02290a5e01982ab0ce202ec1459179043a1d5c6fd829685770cdc09142b78cba077a155c033043a45543ab821d006645e42e0828b0d361e6c3b581dc83d32f640f4865483bb19c405d851d054e164c03e81dc8537022c88d425d806608748aa82ab00fa0a6c01991790d360a2c10e87570f361dac28e859304b90aae14d828b043a0a8c3b582a789da1472101c1950406232459342a3a39a00ca0eec1dd08490a6e33880bb051600cc92e820722f208743ab90e703ce005447c81a5052f048c32e807d275e077a149c9370ed6427a12ec25d08490a2e1e28033040e37ec0f6d0e103da10a2080c033020109e610e85ab0201045e0c2811684df0db41b58359148d09366af8d61088e3572043c0870329077e23b81df0329040669e826f04fa1d7c862807b06ea09345eb82a1037a445c1a6803f0dae1acc080882f12c62eca137c27d04de09e40cd90c517ae06f41ec9027045f01ec150875f069a00fc359877d11d220643e4887324ee08bc06c819516120a0213cc375107509be13790c506ea0932135cb890a3909369ea819a82bf019c0af423989ea151211bc65f140d08ce2b7801484634974019422f8cf2134c15b421b871e0e347fc42039a5a38b422a8e36828f051c77941799c3e10a20a3c1470c9a192c32384fa82c3048c862414782f23bbc2728479032a3bbc19884450c060582067d2b5047501ee078829b1a7a019e1de8e4d000209f4033807b04060ef41a680cf033608c438386d7026e0d940de87ad03ea2ef49a888e711d20a043e387c909a6218a033c00100f604dc1b28203077a08ec4d087a71c9a06f41c3834d03ea2ef42de870f076e23949b6881f0336019c9a540cf84de000413e82bb03fa10bc0de820307c60c3436b800100f60ef42e493131e3e24ec32e830f251642fc4bc899b0c3608cc3a58571027a051c067407b877a3934000827d24d2066c153807b0699080e101800104f9080e08083bd2022268488081bd03360a9c1a68723052d07367268d3c81a71c4c17840af869a07f40cd409987660ee453a403f847600fc04c8387015e005467281cc815f0e1c04c823b0406034c057883b0131034e41d829b0436041407880d30f4e0efc9b282b102be36b210dc2391075080e11d8099070e339441d41f5869a1c8c0de410581e2080a03dc37527aa052403d928880cf08c41f083bd03c209948558067058a4d1c58589a3255e076c0fa83ab12d20b7204cc387007e08ec01989c9020a1e9c04c803319ca2724155821b07f20dd406980b700660ea41ce81fd17ae0f9c1ac8db716d2373210dc033055633941df87a707520bd41da80b703c616bc93e87730ce21c349208823102640d4982839c820b00cc082420384f202dc151403f82e600fc69e41c5858220d40f2822b010220720a2c1c5046205120e2d1290ada42548cc81c500e623448ab8410838b051411b80e91b662d2a0b7c08b081d)))) (q (q (ReplayFast.packedGroup 6 0x7e40c0873d0ed61b9207eceb31a6600f4758855708b6004475684611d56001401a80fd1d7613843a18e471d523af40a38e9102260174044827d0fa200cc091886d097212dc13d86d70a9903f601e8eb31a66148402b81b300630044756803d1d6200c4755846100b3062c002403180ae391c02d80111d5a18fc0b9803d1d62065401a8059000a3ae4089803117a9018e02b8e4700b6004475684611d5600d4002863f010605cc01e8eb11c3a06c402c8eb917aa214442a90890fa623f4044870f01fa3af46f48a0d09723ad475b848f0db209ca02cc7012146467430c90bf004e0dc42bf892e80af0044756822500b200447568e9f1d5600d4002822502e600f47588057022602243e787d1210a21b45ea827b20b23ae2008c03d1d62004410e4057825a015c02e8e91067605c202cc0111d5a11847558035000a18fc0418173007a3ac40da8113217a3bbc75c8e9117aa0174018c8550fa60222008c08302e600f4758805f01fe3aac03180590a421494723880d1d22479c10c861b0c7a3aa4002810b238a0cd485e8e1d0dae1ce475c80310022044c13e803f0112342409287cf015201d402690a9003a049c09d410b807a3ac40cc8e470a4a0162084c1130009016602f8173007a3ac402c812a80c705cc01e80631d6103fe01e842b0106104c23a40639d76148c849805990ba21ec145403d9d6600f475680591a6611c4031800510063aac023856f0ac20294036809e80c701646998471007a3ab416d8c1b000a200c75588a901fe002403140ff80b234cc238803d1d5a00144018eab23363a442838eb90a12387445480ff1d520c1c17082ed033e159472380a506220ce48db810b0802431207fc0591a6611c401e8ead01fe3aac401800481ff05cc02c8d3308e215d416d8c1b0c55018e3eb857480b3001402c8dad021200f4756820d08d63aac248806301fe195c3168b7f22060a4a07fc03d1d5a083402c8dad021211ac7558491006a182c13a813d109d016601e8ead041a03fc2b9806308d63aac089815b02f6063c0c28e471d52387477785871d2237a431c8059091e3ad430b814082b700d4106805f011200543e8848b027b21b414940ff807a3ab4106846b1d5600d402f8083022609f4091813d01fe02243dd87cc80c700f4756820d08d63aac089806281ff18c431c8eb7051a3a42031c6d7040e018c75a863101fd018e36b820d04f6440c5bf403d88ca00f4699815f000900f660d803d05b601cc2328063012a175c75e4063807a3f7c03984650ad237b201ec63f08ca0b6c60d803d02c63f7c3ee80730a6a018c0ad8df112bd058e00284651a66057e4a290b51d5500f6002846505b6306c03c8095007a34cc4a285011d5500f6232866518360b6c3eb82db18361f74755815f1d76119425c8eb70c5e01e4002863f22c6196c8b68eb90c16185c70e86ff1d6a00f4330848f070a08fa0afc0050c7e11944568d33128a344c755415b8dde3af209ecd33024604940c2817b1c3a161c723411d8c8a12e42218761023904162f993e502d1030e3f384c1258a401a060c8710b52439c7fd896f0f56109411c40b580da4fa2055c0730981028e0cd834d0d220c2a04cc3b90055024630d8bd8811721b412e40118f3e030a004c011034e0022008c011001206a40d191c10122011c0454091835200248e081a314ad022e2d382bc802300240d48b62801300241b98011012e4312008c00906e6004486240258146281a008c033012200241b98371033a06a40d1801102c6063401980251d123e6c0dd80b5172e3852012c15b01550046004837106e60302004c011020a09f404c837500ce025c0d481a3004a04f49ef816f0116057c454800905d618ec2c584bc8117068c0d4813d0116024404b84430bda10a417584ed0ad505be0d181a9027a022c0488097040a4b7491183e10bda0d3c214854b01b9057e5ed86cd17b6031406589a8818b3df47a0820f1dc1009604c8375020a09f40198777012e056c0d480112146022c221819d018a0c2a008c10504fa004406e802522dd02ae09e84e905d622a2012c1a9020a09f404b809900ce0dd45ed808b033a12140d18091002203740dc83c9015600940b781ad09d2057a0d6c65d140e4ad432f416f8d9a26a40ae814a804b179c214862509d214642f885ed12a20b5439b83e307564ad41fa80248023041413e8099012e06740d1918909e20e3c1cb83fd002219743d0823702bd0046278801102bf171429e4011820a09f40d1819d231206a40458485072e02641ba838f07fa25ac895806717b61b34019809702be08ec3d68011135202740ae86210295004627885c723120e8c4b581b700661c74008813c82bf25ac27887a10e6e19249e4414b9e7a3dd41078ed88133041413e800106ee041413e80990122025c0ce814b277e2e5a0a5c033170a19743db8e1503763a2204cc10504fa00cc1a4808302962b1418f8a7504aa06b404c822d053a089c4038817059620f435680d920660f4c3a891ff106208a415f85c90e4a130c244816e8297041413e80330692020c1e7814b03364ea41a681fd07e221144058226820b20ec08282b10273019c015410586ea019c5ed80f102be04140209143027104160338bdb1b5a04342ff810482bf0dd40af429787da4312149c44507150a2e222836084f711141ae4279888a) (ReplayFast.packedGroup 6 0xedc04c83f7026e019c1a482c3020e02249078059037900fe1c38009041607d40de803304fa040409b83bf007e34f403d8bbd00ce2394408805b0816495c830897f050100de01b802b20ae0d2403382c300120d3403189a1037a07d41eb808923fe16f447388eb10521fcc19181bf03f61dba031c037005647743af87ad00ce483c69e40378ebe0f8401b823b18420a04484813720d6074416187710f7900de1f08037058641ac09b870f00120d341a883d50ea20f840f181e5038a20741859033122247fc0de403782e60f84004803700c61e840e440638012035a01bc009069a0d6c0a887bd07c20eec9ea89d7037a07d491791ff0502239c47585ad10521f1c3f98323125607ec06c8291052a0e941d386c301a600bc046841f0e3500be126874c8013002401983bf03990026004819b006e1ef4031400980c60704017809500560e1c00482d7034102561c3800904760aa41ef8095050219d48138137076e4d0421a88d911b606f43e387c90b921c3c0a7821e812b00bc1de8063070e02542d6870f04fa03243c480b7114e07e412640b7918a40e438780c90b0a274a04ac38700120f7c3ed406385860e1c004823b00ce00ac33b806307be041c0d0406380ce00ac1b980371df603d402d8136805f409c09b4009801200dc0178095005500be4d081bd00ce0b0c00480370336409c1b685bd07b204dc258870f0fda0804424830b11a6236481b90330f8e2ef449e871f0d5a1d8c4ac858f050609343a7400984fa002411e807a801300ac13e802f03360a8406d8008805f0f7c0838137005602dc031802f0e2e0c2a05bc27d050202dc917867b11b6204c5ce40098056002418580bd012e0a0205ec19b113e025413e409781e600bc38b4009a56a06f41ee85bd00561d4c1ef806303360024116845b0aae0b0c06f8373070e026490d88e511d223ac3dc88190fe64b52031d2b5037a1c841ee83df006e041c3368137070e0edc38785dd24361fb447288e720721f1c03140098056066c04b90270011025e015819b045a4ad40de83dd0b7a0f7c083866d026e0e1c2ee921b0fda264429688e50d5a10ac26f867101850256813808b8336002609b823d03e20022044c151069901d6154909080d703cc185402d805a0b0a031c7030ce21d2c22d8746805b00540168ffa80bf01e404a402d802a1e8c516802d0b824534005805f036e02ec2008671024636cc039832a80bf05142e08615018213b4200402d802a2d8c2a887a90f5600b4515882f145217044e48bc7189a239c3e3805f1b6617ec06c86ad0f0628748a68235055a1d3450c8349051e46da02fcc4d11ce42043d5802d085614cc29689650bba286c8a688d1136900b616180fb02d600542e0802d00be45342d490e70902170403190b9214219c405d868480c7409c1ef8105077a0fdc32e832900c61a146fb80bc80c748b40ef825b17820eaa016c05f002a01bc0168ef712dd017e00a805f0016018c8b281b70205018e2d48123024a01d41e485c1090206dc9ae405f82d6409c0b281d3002900be0178b7c80130a74004405d871a46e202dc2b30013078c004405983ea053201acd79100635fa018cfd11fca280c6c340278e4e1c845a9401197be02445d54009807a3ac40048d3300b2009c0048d33007a3ac40c88010804f0024699803d00b601747238e91004e051c7544027801234cc02e8e9100be3ab4326805b1c8e00f475887450e863ae48618eba802300f475880111d763acc01380091a660a2c43c90e5212600c47564011801234cc01a8ead002200542458eb3004e018c30d91c5000a1b5c095808b10b5018e004803d08e900d67598031801234cc2308eab006a0014013803d1d620a2c43e87d302260222004c031001211bc759400980621fd47558027000a00c401e8eb11d5a11cc04b826910b242140048eb90e7e105475d8ebd04923ad2004cead007a00c42398097004e00140318eb704d2217443d885b10da3aac30c806b1d52002407e86d70db242fc75e8eb50bf217dc3b586a12622122c17e829301e20c6207ec0050062097413d8491119e17d46d6406b804e00c401e8eb103260a2a031cead007a00c423980971d56009c0028eb121823ad40318eb90e8a1cfc20a8ea91d76212c44190e51d2201ac1384063807a00c40318472812f00f475886350c6218e475d8eb71d22220c75487451d72018e8e18ebc806300f475880311d5a032c00240578b7e42ba018c005007a3ac416d8c1b02ba3aac3ee8eb2804f3acc01e8eb10aae116c290803101fa11a423780a51d5a001429185251d76391c31e8057002a16b40858ea90e8a3ae475e8701233a18641a280270f0e40a202bc09704fa04348628dad00ce07ba018c03d1d62116c29080ff0212015c72385251d5a11a4699806300623aa43a28eb9233a2f3c0a4892e80af00f402b8d33032e11bc72a410981fe00f4758845b1d76138429187431c8e3ab4754819908c2395207fc03d1d62155c5b1801481fb3acc01e8eb10aae116c29080fd002a107c2d680ff0c7a0424723810b1d5242c43a28eb91d7a46743d091c6821303f401e8eb10aae0054245845b083e3aac699803504f221543e9805b02120222085d0bd066a1c1428a40ff807a3ac42ab801508b6306c75d84e10e4e1c843a1873f1c8e0b641688ea91d7a3ae419686190e96)) (q (ReplayFast.packedGroup 6 0x24a096c12d01ba072a096c10d010e01fc06180c10cba043406b88d1088601e445285030986199c3508623240104ae04381ca8253097c110412780c6438208ac6f10cb9044e7ef86650245043606480da80cb01945d1410b8e4227cc0e38ac68043033405b400180420002008c0110001015e02b8000821308cc000405180a20002083c179000104168848000820725bc0004101828a000207fc241000103f62ef800081f717ec00040f5a0560002079cb23000103c65d5800081db2cd400040eb90660002072ca430001037e57b800081bb425400040dba1ce000206bc5d50001034e2b78000819f15a400040cd8b820002064c5a70001031e3d28000818b1eac00040c38f520002060c7a3000102fe2eb8000817b16ac00040b98b52000205bc313000102ce24d800d131d02c61be873a815f062c80540a78002002c5b180a7214202bc08c915717bd02be00085a9213604646d940a7800217040538db302ee1a12053c0010b8201cc066868481473f6c6c789452005026603181de812f15b40004095a2aa0002043c561000101fe03f808713d102360ba8e388117232400787fa80c7011c031408996023014260402f86da00bc3bf408784ee01fc4f74063809a0492017c8e70f8e00ba02cc05900c5020e7eb87c31ff902067eb8feb10063ff203fc23504a22b6203dc24b005501ae0358d4e80cf019c7b840759f563ec45018d6e80c7018c7e7406b9e76280c79f40679ac2280c7bd40638c023f8a02dce7d02f6360a02cc059100608346bb40599f9225146be40538296200c062403f83862afa01dcd8b041a3fa201ccffd006f25146c64033928a062c7ea4027804e242a014c0eb005619e40764023804606140ba8d30804702fc70d402188be14240bc844280131e341d54003a5e2196a000c003005600dc0008038800700248628039005203a46848023069a4dcc019813706e20b2489e823d001204840b0804100062d2c06e85430c224e6c22190ca800700241448033026e008c1a682af020208f401080b104b20a0411d8277000500a6019813700460d3401c823d033600a4140829b00760084071843c807704fc01d81590a860374092403b86e20b24172838d00fd00a60048033026e040401481bd05120a7c11683d1070e48bc1438299122a234c059881702420364108827e80730024858402980120a2401c8009006604dc011834d218a00a40cd8101138606bc0048033026e4314014819b02022eb2014c009006604dc011834d00520dc48584029806604dc080802900120a2414f87b7257900a6004828906d60024014828880670164029823b00460d340048033033613f401f90c480670164029823b00120a2401d82c306be016c014c03300520e1a02dc009181200ee004828900b2008c1a6829705ae002414493270075016616b80370116002414481bd07a20ec402c88df0f9604a202cc009216200dc019838700460d3491782cf0501014e01b8009051200cc49c8386806f00dc13e403f85ae0024144803b0073070c1614023804600241c380332189008e01c8023061500a614380290501008e004828906aa0554393802304760f2c1578673136220fc0de9037102e209444981eb064603640cd81fb00a500e611e809700120a241aa83cb05021fb433d82af080900de004883a8047002414483550cee002414482b50dae1d7c3a883cb07620a143048405107e21042bb85a50fda205c40890390e0600dc01f819b004608b4477827f007220c40c18613014e0b1c35786b110ee1f5406380b8807f002414483cb0c1220fc819803f00120a241e58609107e209415a86d70762016494b830b02aa49ea02cc6d700120a241fd81bd04fa1bd4035403780120a240fe819b0cee0f2c304883f20660ad42028577006e00fe35687810da606f201bc037071208ac004828903fa066c15a86770796182441f84050aee1b5c819875f00120a241e590d50f6e06f459b83e901020c2a01bc009051207f40cd82b50cee0f2c30483b1107e40cc20285770ebe1d444188317243206f436b8bad001300fc0678059026e00241a683510dae00fc1058387006e066c03a81a102720de202cc037033600fc1dd89d704760f8c1548009015e41ac161834d07a6022402c8807102e20940f583570e3e0e242e48c0680b3002401f83e320d60b0c1dd89d7047600dc0cd82a9015e0fdc1a482270446020c0c8808703c2028c4a48563199d00fe004834d06b200241a6803f058204dc02c805b01120b0c03385650229016e004834d006e066c0de85bd21aa239c41481f511310166004834d037a16f486a88e7105207d401b819b17a20c2a01fc1bd00120d3401b819b07a600fc1c3872900660c2c117827c807f06f42de875300120d3401b819b07a607d486a88e511ce20a419080890586019c015809903b100de004834d00b604dc160803f00b200dc46c87c710420d4438782e900c60b0c0c488a680c700fc02c803711b22084004834d00b604dc03381e50055016e9ea83e120d60b0c1a483bb007e016401b88db0f92204c46c87c711a620948198009069a041c04483d523fe06f43ac89d7241e08ec015867705661b8c356805b0e3e1c9c479830a80b70d3c05d832106461d241c482bf03f61c3412783ab052a07849cf80e51399016601f83e100120d341bf8381075a) (q (ReplayFast.packedGroup 6 0x1c086804d19a600e2026c033021a004402c8023000e08346738038804700cc0088059000e35f45d28d83019600ec011803981ea035c092806309ea12743fd40238022016401980231b2a024407d4023802201640198d7d1b06032c01d850902121fec03f804d010e032408b8173004601a406f809b02da27cc19a8860806700446c68ffd041a3faa008c03300720042019c011009e00cc02b8d8302ba362c05f8d9480af00440278033032a25147fb80bf2011013e5d2894519cd00ce06d851b000e017c0198d3103763492019c0db0022251428d8413257e033402d80b700290046003801100ae00cc05c80cd0902022c078804f1d8243645e6408b81864afa02bcd03197e186c1b4403380ae00447e780331fae146c04680111f9e042401940579dba0374468808b0425013e0578ffc802335dc6c6861b002210a4064800f1192021c06d4011974a001c240810309ea015c3328010806f011c27c8509010e025c06480070016013c0408337006e01cc3ec9157019a025426186f7002e12240068b4a806f016c01b808c809f025c0238509010e0324027805b00b2044c04a882f011a25140a98d30811b39d40bd8d76809f011c2848087012e010c7ef80b5011a39d40be804f1f5d02d60438fdf012e39f40be804f1f71023602380871fbe010c04b88031cf205f47da804f86de03dc05a80f4808f008c0278e1b02fe38ec04b8087008e38f47ef88a91c6a200c717404f811a025c043802302ea011c7428fdf1152013a046c18902ea3a0a023c08d1cf9000603980470001029e03980a6818713d408140bb9c66200c71640b3849a40347f780b31b1e280c7ed8185017502f606b80f481673fbc80188031fb6093480680b30177142471f40b3816605d474340b3849a4034801880310a63f6a018c031006b00d44a2820d1f9502a66af8d7d048a34e2049c37d126a0dea047c4ed0205020e02088ae80430e4c1d2810f04ca1d8200ec00d017a049409180a9003a142427c850b04d5007604380d3024a048c05480ed001a02f43ab80d50ec2018c04c84430972020c2f685f70c9203cc0ab82310be61a9405181ed013a467c10d8026800325cc0004017802e1304091807301ae130c09080ad00820074392800901aa008400a80cf034a067c22181352736176c2f6838f0f150086260812300e604840208173013d005e07380e3002e0084069865d011e018c06a809f0249023e00480290101008600b80bf0016008419b80290175020e13680148043008400b80bf0012002c2cb805f013a01bc05f800b0b2e017c073853501c6002400e80d3002a17cc04181db0052008a041c06315b2002401480828043005c073916d0041013e73c88031ce900860718b890249005e07180e7017e0024005858f002600740108017025e0cdc28482b6802f002407380210026005c071801d0b1e02fc005804f01fe0adc037c4ed066d013e27680ef1d2d008608c826701a641fa009c0131379005e073858f01c6036406b80bf0016005c00e8133066e167423e91690cba002404e81df15b203fc08385072296034c00a8aa503ce03045768ae115de00842d28993011d00863878aec8013002c338810d017e035c0498021018e438406180b3022a02ec28981df00de042c244801d0262047c2448671017612d45a58121001a013c12d826100121eba08fc0930042030c08a80c721c20434059851303be002c05f80d70ce202ec08584890cce164c2608119002e1c2a085c19f0b3a14dc09991648187031c87080210126043424f811f0a26146c29f8225131e20bc05180ed0186042a08fc0c70126043424f802121c20ada063c10d01a6031a074c1871a55031e049810d010e17ca010c10d010e031c01086f1012603a402a81de81d3008404985f321c1031e08680bf0126031c010853f001603a42f99167023d03a601080d1818a0192049c10d021204340438092815740047ec88031fd9024e07480d10126031c378810d017e002c055811f03bd02ae005810d017e024c06286f1018e1bb40b980e90ce202ec055812711a2072c19b868f09ee13b427c807d008a0ae43544127821a024c06286f10dda034407480ab02320884096812b024e05d46d08da31006367a095c12b02ea38dc2488e2c825b01b48b6412b9cf6124473941279b4e36ac4018da88157048402081730156027a08fc6710176048c073833700f213b408f868e81d3024c06281f281a3024c062810d024e04b2049c10d01ae024c40d80d10c42049c06986a101860192027c00d009d0346049810d02560344006813701d2130406980150252013e0608101009d03a608681090256024c086811501d2039c09b80d71036034400686a10c3e02fc09480c1009e12f42c9851d22da077a09bc093021a035c40d812b01a200343508623022a077c73d806101ce008400a817d02ea3edc28f8e3680c300140ef81210d6e01044bb806081a3024c086812b022a077c06b881b0d4e1a94061862301a20414597812081a3077c06880d3002a04a40028dd51f0e090c015412b8126043432e81df01a60282049c0930166263c061812d0219024e08680bf0ce2002c04986a7018604ac096c0d300c9024e08680d3026e04b4032407980f2024a09bc10d017e19c4005812a825b043405f8671001604b4095c0bb026e04ac091413781ce) (ReplayFast.packedGroup 6 0x43400080c901ca000a000c00901a6021c001802d012e0214003800500020284064800b001a003c5cf80a301f2192403c400f8cba031404a400d800a034c04b80010142021c0ef802500610026003800101a6021c2a889eb001200b451689d106d6476490e4009800e0024043800113d616e404b83dd005d002600089f2800f0004003808713d61c844f940078002034c0438007123a070401640078e42034c0e08a2c800b000407a80d301a2025c28480d30002028432e8005002a01fc6c0865d0065001600284f50a12000404b800b0cba034c043810317ee01940c2802c800b13d400080970016197406980a1173e040a001c0d300ca000600080bd000645440008097001610040db808e8007025c005800101a603240018401036e01ba000c0bd01a6021c04b80f50012000408988d1000612e437b801701fa41cc00680b08007048c09080730221000604b80050cba034c00a80030002077c07a8009000e459c73d817d1f6e05d471b88bd0232018417c81ce800f003c0098041008a001a002c001012e03d400480d3000a049409088bd008a01b4009800784a600aa002c003000a001c02b81de800f025c07a80bd000a436425e400581ea03140018001012e034c00a80070032017c7e2837d03fe00440208b65000a083c7954019810e025c06480df000e009407a80ad0b26000c000800901a600549dd8019001e004c020804b04d6458c3208902803303d486c80ad0012035400c8c1727d2022408c8902803302b406a83c101ea166c06480df018a002c30e82570cb619040b393e90232039c03e806700d622cc9df8143042e0fac1968022800f03d406280030002025c0698015010e077c02091671cf6054c01f4003812e03d4004800b01a6005405e80c90a0e13d42848edd00c61fec21488bd00421674056801b000603141be81ff00a9000e04b80f50012034c03188bd0a0e142476e800b019202f427a842900421674056801b0ff6000400a800302461304429800706fa07fc0ee8e22800703d404b801c8003025c07a8009001602f406980c90052000c28384f50a123b7403187fb085200842ce80ad00360064000801d823212d400e80168033031400c401ba296035200cc01506fa07fc02d400181a6025c07a80090006048c4298063013e01c421485f1010e00a476e8021000217bc2608857014a17b43fd800700321e34049860480331ebc36a805d00a1001e2f785ed0182040436a400189ea025c00580c900020aea001c09701ea0024043800301d60314003801722ae12e49c74007812e03d400180c50cba030400480d3002a021c04081df0036459400390270e7202cc01382770dbe046c7334007800600a404b80f5018a19740ef804101a6027c00c80d5077a01c400d80870232459408080c1001203ac00a81cf0176061c00f837907e6001c0fb9137002d001e0ef80a504ca0e7c1a381ab0a1e02ac04e8214800700a404b80f50012034c00a80870076000c08c9167013e00dc039800727d21972003c09f00e6046400a80c91cae04a406f809f00e601d4038801901ea002400a80d506da088400f848f06fa3dd400380b3065e1aec0294007807e1c7c02c803c8007025c07a8009010e048c00181130972007401c4003812e03d4004800701a6005404380c903be197406f8025006a00fc110803d091e000a01ec721158d00ee014809701ea00240698015010e003c00980410092012c1018007007a044c01d8185030e01341be82d70086098c69b4043800e200c24780a9083a34e201ec09701ea00240078013010e026400e811d00731bdc00b4029812e03d400480d3002a021c0928121117a01b40228013008601a4023803d005200e402781288053002407580c5005100f601e80771b69011e07a8009008e0052034c09701ea0024092812100da034c45e801300c601140438113007200f403480771b5e200c6d84077848e00aa034cedb10063b8a01cc063024a03d40048043024201b40098015007201ec023c5f3008d00e601c826300d101d61bd826f003d01a66e888031ba500e6034807b007101a66dd88031b79017e1be81ff00e9016e00a80630ff60156712818502ea35c48b38e70803f3eb44018fb28007197438f83ed01a6044c07a86f100b6000c1be801f0e3e0fb402c8f6f00aa3994295803f1449016602a82a5055e0164070809f002600aa02cc1c31431007e1f6837d0cba044c092812300760abc00f80590c8201dc104865b180600aa00fc3ed0192083c10b8d3705f2012c00f8889054e01f2001c0d302260fb4034898700060fbc01d400380be075c320800280d3044c069804d00d219045b280831e8d01a608980d3009a017e02a834280b70fb41bd826f009a075400d924d06d63d747368fa91e520a9418d852b03d101666a5820d1e71013e0539157009e002437b405782320412027cfdf22ae1bea026c04d100625146b6404d9ad608347d4403b8076200c4a28d5e807735741068f6e80733dfc4018f768067061471b402381d235ba008c37d130e3d7a003c0230076083410e8ff700660214673801100b213d40038038806700ec0198023041a08747fb801100b2034c284910d1c7100ee011801100b2001c7f18cd3031600ec28484f51c6a061401cc103021100ce00880590066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34662 : (runProg 6 (evenMask 217) (s34662,get4 s34662 0) p34662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s34662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R (R Z7805 u52 52) u104 104),(R u1 Z3 1)⟩,⟨Z979,Z4844,Z979,Z979⟩,⟨(R (R Z1658 u80 80) u88 88),Z6242,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z7099 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z139,Z3735,Z139,Z139⟩,⟨Z1170,(R (R Z5100 u14 14) u78 78),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6468 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2762,(R Z7377 u52 52),Z2762,Z2762⟩⟩,⟨⟨(R u16 Z362 16),Z4034,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1354,Z5467,Z1354,Z1354⟩,⟨(R u106 Z2173 106),(R Z6654 u52 52),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2921 113),(R Z7552 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z574,Z4406,Z574,Z574⟩,⟨(R u29 Z1469 29),Z5962,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R (R Z6857 u52 52) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3235 u64 64),(R Z7658 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,(R (R Z7842 u52 52) u64 64),(R u65 Z28 65)⟩,⟨(R u20 Z1006 20),(R (R Z4911 u14 14) u78 78),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u106 Z1752 106),Z6358,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2554 113),Z7210,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3810,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1204,(R (R Z5121 u14 14) u78 78),Z1204,Z1204⟩,⟨Z1967,(R Z6510 u52 52),Z1967,Z1967⟩,⟨Z2781,Z7497,Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4134 u14 14) u78 78),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1383,Z5546,Z1383,Z1383⟩,⟨Z2189,Z6726,Z2189,Z2189⟩,⟨(R u60 Z3005 60),(R Z7573 u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z601,Z4512,Z601,Z601⟩,⟨(R u93 Z1494 93),(R Z6008 u52 52),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z6908,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3299,(R Z7683 u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,Z4980,Z1102,Z1102⟩,⟨(R u103 Z1809 103),Z6396,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2605 113),Z7284,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨(R u29 Z1255 29),(R (R Z5143 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6554,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2819 103),Z7513,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4156 u14 14) u78 78),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1409,Z5667,Z1409,Z1409⟩,⟨Z2225,Z6801,Z2225,Z2225⟩,⟨(R u60 Z3056 60),(R Z7599 u52 52),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4706,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1531 93),Z6058,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6977 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3325,Z7725,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,Z5027,Z1141,Z1141⟩,⟨Z1847,Z6430,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z7330,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z3880,Z329,Z329⟩,⟨Z1323,(R (R Z5179 u14 14) u78 78),Z1323,Z1323⟩,⟨(R Z2054 u39 39),(R (R Z6606 u52 52) u104 104),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z2861 u52 52) u64 64),(R Z7533 u52 52),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨Z548,Z4314,Z548,Z548⟩,⟨(R u60 Z1426 60),Z5756,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2269 106),(R (R Z6821 u88 88) u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3179 u64 64),(R Z7636 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z883,(R (R Z4755 u14 14) u78 78),Z883,Z883⟩,⟨(R u93 Z1581 93),Z6126,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7030 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3390,(R (R Z7770 u52 52) u104 104),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3510,(R (R Z7811 u64 64) u104 104),(R u1 Z13 1)⟩,⟨(R Z985 u84 84),Z4864,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6256,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7116 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z163,Z3756,Z163,Z163⟩,⟨Z1186,(R (R Z5104 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6476 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,(R (R Z7387 u52 52) u64 64),Z2769,Z2769⟩⟩,⟨⟨Z366,(R (R Z4050 u14 14) u78 78),Z366,Z366⟩,⟨Z1358,Z5477,Z1358,Z1358⟩,⟨(R u106 Z2177 106),(R Z6664 u52 52),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2939 113),(R (R Z7556 u52 52) u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z578 16),Z4426,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1477 29),Z5978,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R Z6863 u52 52),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3244,(R (R Z7662 u88 88) u104 104),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z1015 20) u52 52),(R (R Z4917 u14 14) u78 78),(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨Z1761,Z6366,Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z7248,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1208 20),(R (R Z5126 u14 14) u78 78),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z1971 u104 104),Z6518,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2785,(R Z7501 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4139 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,Z5577,Z1389,Z1389⟩,⟨Z2205,Z6755,Z2205,Z2205⟩,⟨Z3018,Z7578,Z3018,Z3018⟩⟩,⟨⟨Z611,Z4538,Z611,Z611⟩,⟨(R u93 Z1498 93),Z6016,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z6923,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3306,Z7688,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,Z4997,Z1113,Z1113⟩,⟨Z1820,(R Z6402 u88 88),Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z7309,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,⟨(R u93 Z1281 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,(R Z6572 u104 104),Z2041,Z2041⟩,⟨(R u103 Z2823 103),Z7517,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4170 u14 14) u78 78),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1413,Z5693,Z1413,Z1413⟩,⟨Z2238,Z6807,Z2238,Z2238⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R Z7611 u64 64) u104 104),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R (R Z4733 u14 14) u78 78),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨Z1553,Z6074,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6986 u52 52),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3335,Z7736,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),Z5047,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1854,Z6440,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R Z7341 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3884,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1330,(R (R Z5185 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6614 u104 104),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2866 u52 52) u64 64),(R Z7538 u64 64),(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩⟩,⟨⟨(R Z560 u79 79),Z4326,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u20 Z1430 20),Z5781,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2275,(R (R Z6828 u64 64) u88 88),Z2275,Z2275⟩,⟨Z3183,(R Z7640 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z908,(R (R Z4759 u14 14) u78 78),Z908,Z908⟩,⟨(R u93 Z1594 93),(R Z6168 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2498 49),(R Z7083 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3427,Z7777,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,Z7825,(R u65 Z20 65)⟩,⟨(R u20 Z991 20),Z4889,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6288,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7148 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z3761,Z178,Z178⟩,⟨(R Z1195 u88 88),(R (R Z5110 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1937,(R Z6488 u88 88),Z1937,Z1937⟩,⟨Z2773,(R Z7489 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z370 16),Z4066,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨(R u106 Z2181 106),Z6674,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z2978 106),Z7564,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u16 Z583 16),Z4466,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1486 93),Z5988,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R (R Z6873 u52 52) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3259,(R (R Z7667 u52 52) u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z4957,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1788 u39 39),(R Z6378 u52 52),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),(R Z7257 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,Z3824,Z244,Z244⟩,⟨(R u20 Z1213 20),(R (R Z5132 u14 14) u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z1976 u104 104),(R Z6538 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2794,(R Z7505 u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4145 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5593,Z1394,Z1394⟩,⟨Z2212,Z6774,Z2212,Z2212⟩,⟨Z3043,Z7583,Z3043,Z3043⟩⟩,⟨⟨Z615,Z4566,Z615,Z615⟩,⟨(R u29 Z1502 29),Z6030,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z6950,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3313 u124 124),(R Z7697 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,Z5008,Z1118,Z1118⟩,⟨Z1827,Z6410,Z1827,Z1827⟩,⟨Z2660,Z7313,Z2660,Z2660⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨(R u93 Z1293 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,(R Z6580 u52 52),Z2045,Z2045⟩,⟨(R u103 Z2832 103),(R Z7521 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4175 u14 14) u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u60 Z1417 60),Z5701,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2242,Z6811,Z2242,Z2242⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7619 u52 52),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z796 16),Z4740,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1557 29),Z6084,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2453 16),Z6996,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3353,(R Z7746 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1149,(R (R Z5089 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1864,(R Z6451 u88 88),Z1864,Z1864⟩,⟨Z2734,(R Z7347 u52 52),Z2734,Z2734⟩⟩,⟨⟨Z353,(R (R Z3979 u14 14) u78 78),Z353,Z353⟩,⟨Z1337,(R (R Z5192 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u109 Z2122 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,(R Z7542 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R Z564 u79 79),Z4356,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1442,Z5807,Z1442,Z1442⟩,⟨(R u106 Z2283 106),(R Z6833 u52 52),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3206,(R (R Z7644 u88 88) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4766 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1628 u64 64),(R Z6186 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2508 113),(R Z7087 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,(R (R Z7786 u52 52) u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R (R Z7836 u52 52) u64 64),(R u65 Z24 65)⟩,⟨(R u20 Z997 20),(R (R Z4907 u14 14) u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1735,Z6352,Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R Z7169 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3767,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1199 u88 88),(R (R Z5115 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1948,Z6496,Z1948,Z1948⟩,⟨Z2777,(R Z7493 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z380,Z4114,Z380,Z380⟩,⟨Z1376,Z5521,Z1376,Z1376⟩,⟨(R u106 Z2185 106),(R Z6710 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2991 106),(R Z7568 u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z594,Z4494,Z594,Z594⟩,⟨(R u93 Z1490 93),(R Z5998 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6887,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3292,(R (R Z7676 u52 52) u88 88),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z4966,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1797 103),Z6386,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2591 49),(R Z7267 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3828,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u20 Z1219 20),(R (R Z5137 u14 14) u78 78),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2022 103),(R Z6546 u52 52),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2815,(R Z7509 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R (R Z4150 u14 14) u78 78),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1404,Z5620,Z1404,Z1404⟩,⟨Z2220,Z6797,Z2220,Z2220⟩,⟨(R Z3048 u124 124),Z7588,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4608,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z6050,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R Z6963 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3317,(R Z7707 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z5017,Z1128,Z1128⟩,⟨Z1836,(R Z6420 u104 104),Z1836,Z1836⟩,⟨(R Z2677 u84 84),Z7317,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1309,(R (R Z5161 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2050,Z6596,Z2050,Z2050⟩,⟨Z2843,(R Z7525 u52 52),Z2843,Z2843⟩⟩,⟨⟨Z541,(R (R Z4184 u14 14) u78 78),Z541,Z541⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5723,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2259 60),(R Z6817 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7630,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4747,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6114,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R Z2482 u104 104),(R Z7012 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3375,(R Z7756 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,(R (R Z5093 u14 14) u78 78),Z1160,Z1160⟩,⟨(R Z1869 u104 104),(R Z6458 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2750,Z7365,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z358 16),Z3998,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1347,Z5438,Z1347,Z1347⟩,⟨(R u106 Z2166 106),Z6636,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7546 u52 52),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z569,Z4370,Z569,Z569⟩,⟨(R (R Z1463 u84 84) u124 124),Z5859,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2298 45),Z6846,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,(R (R Z7651 u64 64) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z934,Z4808,Z934,Z934⟩,⟨(R Z1654 u88 88),(R Z6212 u52 52),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),Z7091,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,(R Z7801 u104 104),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R (R Z7806 u52 52) u104 104),(R u1 Z4 1)⟩,⟨Z980,Z4854,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6246 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7106 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z141,Z3737,Z141,Z141⟩,⟨Z1171,(R (R Z5101 u14 14) u78 78),Z1171,Z1171⟩,⟨(R u109 Z1905 109),(R (R Z6470 u52 52) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z7378,Z2763,Z2763⟩⟩,⟨⟨Z363,Z4036,Z363,Z363⟩,⟨Z1355,Z5468,Z1355,Z1355⟩,⟨(R u106 Z2174 106),(R Z6656 u52 52),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2927 113),(R Z7553 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z575,Z4414,Z575,Z575⟩,⟨(R u29 Z1470 29),Z5966,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R Z6858 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,(R (R Z7659 u64 64) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,Z7844,(R u65 Z29 65)⟩,⟨(R (R u20 Z1011 20) u52 52),(R (R Z4912 u14 14) u78 78),(R (R u20 Z1011 20) u52 52),(R (R u20 Z1011 20) u52 52)⟩,⟨(R u106 Z1753 106),Z6360,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2555 113),(R Z7240 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3811,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1205,(R (R Z5122 u14 14) u78 78),Z1205,Z1205⟩,⟨Z1968,(R Z6512 u52 52),Z1968,Z1968⟩,⟨Z2782,Z7498,Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4135 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1384,Z5550,Z1384,Z1384⟩,⟨Z2197,(R Z6742 u52 52),Z2197,Z2197⟩,⟨(R u60 Z3006 60),(R Z7575 u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z605,Z4518,Z605,Z605⟩,⟨(R u93 Z1495 93),Z6010,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R Z6909 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3300,(R (R Z7684 u64 64) u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z4985,Z1107,Z1107⟩,⟨Z1815,(R Z6398 u64 64),Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z7285,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z3858,Z283,Z283⟩,⟨(R u29 Z1260 29),(R (R Z5144 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6562,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2820,(R Z7514 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4167 u14 14) u78 78),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1410,Z5668,Z1410,Z1410⟩,⟨Z2235,Z6803,Z2235,Z2235⟩,⟨(R u60 Z3062 60),(R (R Z7606 u52 52) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4716,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1533 93),Z6062,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),(R (R Z6981 u64 64) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3326,(R Z7726 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),Z5028,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1848,Z6432,Z1848,Z1848⟩,⟨Z2705,(R Z7332 u88 88),Z2705,Z2705⟩⟩,⟨⟨(R u103 Z330 103),Z3881,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1327,(R (R Z5181 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2055 u39 39),(R (R Z6608 u52 52) u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2862 u52 52) u64 64),Z7534,(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨Z554,Z4316,Z554,Z554⟩,⟨(R u20 Z1427 20),Z5757,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u106 Z2270 106),(R Z6822 u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3180 u64 64),(R (R Z7637 u52 52) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4756 u14 14) u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1583 93),(R Z6146 u52 52),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7039,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3413,(R Z7771 u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R Z7818 u52 52),(R u1 Z15 1)⟩,⟨(R Z986 u84 84),Z4867,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6270 u52 52),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R (R Z7117 u64 64) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z172,Z3758,Z172,Z172⟩,⟨Z1187,(R (R Z5105 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1924,(R Z6480 u88 88),Z1924,Z1924⟩,⟨Z2770,Z7390,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4051 u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1359,Z5480,Z1359,Z1359⟩,⟨(R u106 Z2178 106),(R Z6668 u52 52),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2942,Z7558,Z2942,Z2942⟩⟩,⟨⟨Z579,Z4450,Z579,Z579⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5982 u88 88),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2318 109),Z6864,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3245,(R (R Z7663 u88 88) u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R (R Z4919 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1765,(R Z6370 u104 104),Z1765,Z1765⟩,⟨Z2574,(R Z7249 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1210,(R (R Z5127 u14 14) u78 78),Z1210,Z1210⟩,⟨(R Z1972 u104 104),(R Z6530 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2786,(R Z7502 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4142 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1391,Z5579,Z1391,Z1391⟩,⟨Z2209,(R Z6756 u104 104),Z2209,Z2209⟩,⟨Z3037,(R Z7580 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z612 u80 80),Z4546,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),Z6022,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),(R Z6924 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3310,(R Z7689 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5001,Z1114,Z1114⟩,⟨Z1822,(R Z6404 u88 88),Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z7310,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z3863,Z292,Z292⟩,⟨(R u93 Z1286 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2042,Z6574,Z2042,Z2042⟩,⟨(R u103 Z2827 103),Z7518,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4171 u14 14) u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1414,Z5694,Z1414,Z1414⟩,⟨Z2239,Z6808,Z2239,Z2239⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7612 u52 52),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4736,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1554 29),(R Z6078 u52 52),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6987,Z2435,Z2435⟩,⟨Z3339,Z7739,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,Z5050,Z1146,Z1146⟩,⟨Z1858,Z6444,Z1858,Z1858⟩,⟨(R u113 Z2719 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3885,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1331,(R (R Z5186 u14 14) u78 78),Z1331,Z1331⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6616 u104 104),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2867,(R Z7539 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z561 u79 79),Z4334,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5782,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2277,Z6829,Z2277,Z2277⟩,⟨Z3195,(R Z7641 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z926,(R (R Z4762 u14 14) u78 78),Z926,Z926⟩,⟨(R Z1604 u79 79),Z6170,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2505 49),Z7084,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3437,(R Z7782 u52 52),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R Z7826 u64 64),(R u65 Z21 65)⟩,⟨(R u20 Z992 20),Z4890,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1712,(R Z6291 u64 64),Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R Z7152 u52 52),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z180,Z3762,Z180,Z180⟩,⟨(R Z1196 u88 88),(R (R Z5111 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1938,(R (R Z6490 u64 64) u88 88),Z1938,Z1938⟩,⟨Z2774,Z7490,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z371 16),Z4070,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1369,Z5502,Z1369,Z1369⟩,⟨(R u106 Z2182 106),Z6682,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2982 106),(R Z7565 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u16 Z584 16),Z4470,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1487 93),Z5990,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6876,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,(R (R Z7672 u64 64) u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z4960,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,(R Z6380 u52 52),Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R Z7259 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨(R u20 Z1214 20),(R (R Z5133 u14 14) u78 78),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2016 103),(R Z6540 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2796,(R (R Z7506 u52 52) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4146 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5603,Z1395,Z1395⟩,⟨Z2214,(R Z6794 u88 88),Z2214,Z2214⟩,⟨Z3044,Z7585,Z3044,Z3044⟩⟩,⟨⟨(R Z616 u80 80),Z4572,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1504 29),Z6038,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R Z6951 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3314,(R Z7699 u52 52),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,Z5010,Z1119,Z1119⟩,⟨Z1829,Z6412,Z1829,Z1829⟩,⟨Z2666,(R Z7314 u52 52),Z2666,Z2666⟩⟩,⟨⟨(R Z297 u78 78),Z3873,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1299 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2046,Z6584,Z2046,Z2046⟩,⟨(R u103 Z2833 103),Z7522,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4176 u14 14) u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u20 Z1418 20),Z5704,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2248 60),(R Z6812 u52 52),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7622 u52 52) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z797 16),Z4741,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1564 29),Z6086,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2456 u64 64),Z7004,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3359,(R Z7748 u52 52),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,(R (R Z5090 u14 14) u78 78),Z1154,Z1154⟩,⟨(R Z1865 u104 104),(R Z6452 u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2737,(R Z7356 u52 52),Z2737,Z2737⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z3980 u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1342,Z5422,Z1342,Z1342⟩,⟨(R u109 Z2128 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2887 u104 104),(R Z7543 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z565,Z4362,Z565,Z565⟩,⟨Z1445,Z5809,Z1445,Z1445⟩,⟨Z2286,Z6834,Z2286,Z2286⟩,⟨Z3207,(R Z7645 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4767 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1639,(R Z6188 u88 88),Z1639,Z1639⟩,⟨(R u113 Z2509 113),Z7088,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,Z7789,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R (R Z7839 u52 52) u64 64),(R u65 Z25 65)⟩,⟨(R u20 Z1000 20),(R (R Z4908 u14 14) u78 78),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1736 u42 42),(R Z6354 u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2551 113),Z7183,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,Z3773,Z189,Z189⟩,⟨Z1200,(R (R Z5116 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1956,Z6500,Z1956,Z1956⟩,⟨Z2778,Z7494,Z2778,Z2778⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4118,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1380,Z5527,Z1380,Z1380⟩,⟨(R u106 Z2186 106),(R Z6712 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u106 Z2992 106),(R (R Z7570 u88 88) u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z595,Z4498,Z595,Z595⟩,⟨(R u93 Z1491 93),(R Z6000 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R Z6889 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3293,(R (R (R Z7677 u52 52) u64 64) u88 88),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,Z4968,Z1091,Z1091⟩,⟨(R u103 Z1798 103),Z6388,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2602 113),Z7273,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z270,Z3829,Z270,Z270⟩,⟨(R u20 Z1220 20),(R (R Z5138 u14 14) u78 78),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2023 103),(R Z6548 u52 52),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2816 103),(R Z7510 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4151 u14 14) u78 78),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1406,Z5643,Z1406,Z1406⟩,⟨Z2222,(R Z6798 u104 104),Z2222,Z2222⟩,⟨(R Z3049 u124 124),(R Z7589 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4616,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1527 93),Z6052,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6972 u88 88),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3318,Z7714,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1131,Z5019,Z1131,Z1131⟩,⟨(R Z1839 u52 52),Z6424,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7318,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z3877,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1316,(R (R Z5163 u14 14) u78 78),Z1316,Z1316⟩,⟨(R Z2051 u39 39),(R Z6600 u64 64),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2844,Z7526,Z2844,Z2844⟩⟩,⟨⟨Z542,(R (R Z4186 u14 14) u78 78),Z542,Z542⟩,⟨(R u60 Z1423 60),Z5738,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2261 60),(R Z6818 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7632 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4749,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z6116,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7016 u52 52),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3382,(R Z7757 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,(R (R Z5096 u14 14) u78 78),Z1161,Z1161⟩,⟨(R Z1870 u104 104),(R Z6460 u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2754,(R (R Z7371 u52 52) u104 104),Z2754,Z2754⟩⟩,⟨⟨Z359,Z4006,Z359,Z359⟩,⟨Z1348,Z5445,Z1348,Z1348⟩,⟨(R u106 Z2170 106),Z6646,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7547,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z570 16),Z4374,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5864,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2303 45),(R Z6850 u52 52),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3232 u64 64),(R (R Z7652 u88 88) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z936,Z4821,Z936,Z936⟩,⟨(R Z1655 u80 80),(R Z6232 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z7092,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,(R (R Z7802 u64 64) u104 104),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R (R (R Z7807 u52 52) u64 64) u104 104),(R u1 Z5 1)⟩,⟨(R Z983 u84 84),Z4862,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6250,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7110 u88 88) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z159,Z3739,Z159,Z159⟩,⟨Z1172,(R (R Z5102 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u109 Z1906 109),(R (R Z6472 u52 52) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,(R Z7383 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u16 Z364 16),Z4042,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1356,Z5475,Z1356,Z1356⟩,⟨(R u106 Z2175 106),(R Z6658 u52 52),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2933 113),(R Z7554 u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4418,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1473 29),Z5974,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z6859 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3242,(R (R Z7660 u88 88) u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7846,(R u65 Z30 65)⟩,⟨(R (R u20 Z1013 20) u52 52),(R (R Z4915 u14 14) u78 78),(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨(R u106 Z1755 106),Z6362,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2556 113),(R Z7242 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3813,Z194,Z194⟩,⟨(R u20 Z1206 20),(R (R Z5123 u14 14) u78 78),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1969,Z6514,Z1969,Z1969⟩,⟨Z2783,Z7499,Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4136 u14 14) u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1385,Z5554,Z1385,Z1385⟩,⟨Z2198,Z6743,Z2198,Z2198⟩,⟨(R u60 Z3007 60),(R Z7576 u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z606,Z4530,Z606,Z606⟩,⟨(R u93 Z1496 93),Z6012,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6918,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3304,(R (R Z7686 u64 64) u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z4986,Z1108,Z1108⟩,⟨Z1818,(R Z6399 u64 64),Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z7307,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z3859,Z285,Z285⟩,⟨(R u29 Z1261 29),(R (R Z5146 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6566 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2821 103),Z7515,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z499,(R (R Z4168 u14 14) u78 78),Z499,Z499⟩,⟨Z1411,Z5674,Z1411,Z1411⟩,⟨Z2236,(R Z6805 u64 64),Z2236,Z2236⟩,⟨(R u60 Z3068 60),(R Z7608 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4718,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1535 93),(R Z6070 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6982,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3331,(R Z7729 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3660,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),Z5043,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1852,Z6434,Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R Z7333 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,⟨Z1328,(R (R Z5182 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2056,(R Z6610 u104 104),Z2056,Z2056⟩,⟨(R Z2864 u64 64),Z7536,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z558,Z4318,Z558,Z558⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5774,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u106 Z2272 106),(R (R Z6823 u52 52) u88 88),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3181 u64 64),(R Z7638 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z900,(R (R Z4757 u14 14) u78 78),Z900,Z900⟩,⟨(R u93 Z1590 93),(R Z6148 u52 52),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z7054,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3417,(R Z7774 u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3515,(R Z7821 u52 52),(R u1 Z18 1)⟩,⟨Z988,Z4870,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6272 u52 52),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7139 u52 52),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z174,Z3759,Z174,Z174⟩,⟨Z1192,(R (R Z5106 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1927,(R Z6482 u88 88),Z1927,Z1927⟩,⟨Z2771,(R Z7391 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4052 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1360,Z5494,Z1360,Z1360⟩,⟨(R u106 Z2179 106),(R (R Z6670 u52 52) u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2946,Z7559,Z2946,Z2946⟩⟩,⟨⟨Z580,Z4454,Z580,Z580⟩,⟨(R u93 Z1484 93),(R Z5984 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R Z6869 u52 52),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3246,(R (R Z7665 u88 88) u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z35,Z3578,Z35,Z35⟩,⟨(R u29 Z1044 29),(R (R Z4920 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1786 u39 39),Z6374,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2575,(R Z7251 u52 52),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3821,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1211,(R (R Z5128 u14 14) u78 78),Z1211,Z1211⟩,⟨(R Z1974 u104 104),(R Z6532 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,(R Z7503 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4143 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5580,Z1392,Z1392⟩,⟨Z2210,(R Z6758 u52 52),Z2210,Z2210⟩,⟨Z3038,Z7581,Z3038,Z3038⟩⟩,⟨⟨(R Z613 u80 80),Z4550,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1500,(R Z6026 u64 64),Z1500,Z1500⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6947 u88 88),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3311 u124 124),(R Z7691 u52 52),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,Z5003,Z1116,Z1116⟩,⟨Z1823,Z6406,Z1823,Z1823⟩,⟨(R u113 Z2617 113),Z7311,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3864,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,Z6576,Z2043,Z2043⟩,⟨(R u103 Z2829 103),Z7519,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4172 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u20 Z1415 20),Z5698,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2240,Z6809,Z2240,Z2240⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7616,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 Z794 16),Z4737,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1555 29),(R Z6080 u52 52),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2448 16),Z6990,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3351,(R (R Z7742 u52 52) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),Z5052,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1859,(R Z6447 u64 64),Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z7343,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3886,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1333,(R (R Z5188 u14 14) u78 78),Z1333,Z1333⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6620 u104 104),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2868,(R (R Z7540 u52 52) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z562,Z4336,Z562,Z562⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5784,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u106 Z2279 106),Z6830,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3198,(R (R Z7642 u64 64) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z927,(R (R Z4763 u14 14) u78 78),Z927,Z927⟩,⟨Z1606,Z6178,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z7085,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,(R Z7784 u52 52),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,(R Z7833 u52 52),(R u65 Z22 65)⟩,⟨(R u20 Z994 20),Z4897,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1733 u42 42),(R Z6292 u64 64),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2532 49),(R (R Z7162 u52 52) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z182,Z3763,Z182,Z182⟩,⟨(R Z1197 u88 88),(R (R Z5113 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1940,(R (R Z6492 u64 64) u88 88),Z1940,Z1940⟩,⟨Z2775,Z7491,Z2775,Z2775⟩⟩,⟨⟨Z372,Z4074,Z372,Z372⟩,⟨Z1370,Z5504,Z1370,Z1370⟩,⟨(R u106 Z2183 106),Z6684,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u106 Z2989 106),(R Z7566 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z589,Z4490,Z589,Z589⟩,⟨(R u93 Z1488 93),Z5992,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R Z6877 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,(R (R Z7673 u52 52) u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z4962,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1791 u39 39),Z6382,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),Z7260,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z257,Z3826,Z257,Z257⟩,⟨Z1216,(R (R Z5134 u14 14) u78 78),Z1216,Z1216⟩,⟨(R u103 Z2019 103),Z6542,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2810 u39 39),(R Z7507 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z455,(R (R Z4147 u14 14) u78 78),Z455,Z455⟩,⟨Z1396,Z5612,Z1396,Z1396⟩,⟨Z2217,Z6795,Z2217,Z2217⟩,⟨(R Z3046 u124 124),Z7586,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4576,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1505 29),Z6046,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R Z6953 u52 52),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3315 u124 124),Z7700,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨Z1121,Z5011,Z1121,Z1121⟩,⟨Z1831,Z6416,Z1831,Z1831⟩,⟨(R Z2675 u124 124),Z7315,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z3874,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1304,(R (R Z5159 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2047,Z6588,Z2047,Z2047⟩,⟨Z2835,(R Z7523 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4182 u14 14) u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u60 Z1420 60),Z5711,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2250 60),Z6813,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7625,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4742,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6094,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2467,(R (R Z7010 u52 52) u104 104),Z2467,Z2467⟩,⟨Z3372,Z7749,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,(R (R Z5091 u14 14) u78 78),Z1155,Z1155⟩,⟨(R Z1866 u104 104),(R Z6454 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2748,Z7357,Z2748,Z2748⟩⟩,⟨⟨Z356,Z3990,Z356,Z356⟩,⟨Z1344,Z5426,Z1344,Z1344⟩,⟨(R u106 Z2164 106),(R Z6630 u52 52),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2888 u88 88),(R Z7544 u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z566 16),Z4364,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1451,Z5810,Z1451,Z1451⟩,⟨(R Z2293 u124 124),(R Z6842 u52 52),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3208,(R (R Z7646 u52 52) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z932 u84 84),Z4803,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1645,Z6194,Z1645,Z1645⟩,⟨(R u113 Z2510 113),(R Z7089 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,(R (R Z7797 u52 52) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R Z7840 u52 52),(R u65 Z26 65)⟩,⟨(R u20 Z1001 20),(R (R Z4909 u14 14) u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1737 u42 42),(R Z6355 u88 88),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2552 113),(R Z7203 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3774,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1202 20),(R (R Z5117 u14 14) u78 78),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1957,(R Z6502 u104 104),Z1957,Z1957⟩,⟨Z2779,(R Z7495 u52 52),Z2779,Z2779⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4130 u14 14) u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1381,Z5537,Z1381,Z1381⟩,⟨(R u106 Z2187 106),(R Z6719 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2994 u124 124),(R Z7571 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨(R u93 Z1492 93),Z6002,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),(R Z6893 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3294,(R Z7680 u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z4973,Z1095,Z1095⟩,⟨Z1800,Z6390,Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R Z7278 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3830,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1225,(R (R Z5139 u14 14) u78 78),Z1225,Z1225⟩,⟨(R (R u103 Z2024 103) u104 104),Z6550,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2817,(R (R Z7511 u64 64) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R (R Z4152 u14 14) u78 78),(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1407,Z5646,Z1407,Z1407⟩,⟨Z2223,Z6799,Z2223,Z2223⟩,⟨(R Z3050 u124 124),(R Z7591 u52 52),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4692,(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u93 Z1528 93),(R Z6054 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6973 u88 88),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3319,(R Z7718 u52 52),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,Z5023,Z1139,Z1139⟩,⟨(R Z1843 u52 52),(R Z6426 u52 52),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7319 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z317 15),Z3878,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1321,(R (R Z5164 u14 14) u78 78),Z1321,Z1321⟩,⟨(R Z2052 u39 39),(R Z6602 u104 104),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2850,(R Z7531 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z546,(R (R Z4187 u14 14) u78 78),Z546,Z546⟩,⟨(R u20 Z1424 20),Z5743,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 Z2262 60),(R Z6819 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7633 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4753 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6118,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R Z2484 u80 80),(R Z7022 u52 52),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3384,(R (R Z7758 u52 52) u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z5097 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1871,(R (R Z6462 u88 88) u104 104),Z1871,Z1871⟩,⟨Z2755,(R Z7372 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z360,Z4009,Z360,Z360⟩,⟨Z1349,Z5449,Z1349,Z1349⟩,⟨(R u106 Z2171 106),(R Z6651 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7550,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z571 16),Z4378,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5954,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2307 45),Z6851,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3233 u64 64),(R (R Z7654 u52 52) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u20 Z941 20),Z4833,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6238,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z7093,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,(R (R Z7803 u52 52) u104 104),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3508,(R Z7810 u104 104),(R u1 Z8 1)⟩,⟨(R Z984 u84 84),Z4863,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6254,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7112 u52 52) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3741,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1173,(R (R Z5103 u14 14) u78 78),Z1173,Z1173⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6474 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,(R Z7386 u52 52),Z2768,Z2768⟩⟩,⟨⟨Z365,Z4044,Z365,Z365⟩,⟨Z1357,Z5476,Z1357,Z1357⟩,⟨(R u106 Z2176 106),(R Z6660 u52 52),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2934 113),(R Z7555 u52 52),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4422,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1474 29),Z5976,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R Z6861 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3243,(R (R (R Z7661 u52 52) u88 88) u104 104),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R Z7848 u64 64),(R u65 Z31 65)⟩,⟨(R (R u20 Z1014 20) u52 52),(R (R Z4916 u14 14) u78 78),(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨(R u106 Z1756 106),Z6364,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2557 113),Z7243,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1207 20),(R (R Z5125 u14 14) u78 78),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1970,Z6516,Z1970,Z1970⟩,⟨Z2784,(R Z7500 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z406,(R (R Z4138 u14 14) u78 78),Z406,Z406⟩,⟨Z1388,Z5555,Z1388,Z1388⟩,⟨Z2199,Z6754,Z2199,Z2199⟩,⟨(R u60 Z3009 60),(R (R Z7577 u64 64) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z607,Z4536,Z607,Z607⟩,⟨(R u93 Z1497 93),Z6014,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6922,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3305,(R (R Z7687 u64 64) u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,Z4991,Z1111,Z1111⟩,⟨Z1819,(R Z6400 u64 64),Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R Z7308 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z286,Z3860,Z286,Z286⟩,⟨(R u29 Z1267 29),(R (R Z5147 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2029 103),(R Z6568 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2822,(R Z7516 u52 52),Z2822,Z2822⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4169 u14 14) u78 78),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1412,Z5675,Z1412,Z1412⟩,⟨Z2237,(R Z6806 u88 88),Z2237,Z2237⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7610 u104 104),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4730,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R Z1552 u78 78),(R Z6072 u104 104),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2420 109),(R Z6984 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,(R Z7735 u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),Z5045,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1853,Z6436,Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R (R Z7337 u52 52) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3883,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1329,(R (R Z5183 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2083,(R Z6612 u104 104),Z2083,Z2083⟩,⟨(R (R Z2865 u52 52) u64 64),Z7537,(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4322,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u60 Z1429 60),Z5779,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2273,(R Z6826 u88 88),Z2273,Z2273⟩,⟨(R Z3182 u64 64),(R Z7639 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z901,(R (R Z4758 u14 14) u78 78),Z901,Z901⟩,⟨(R u93 Z1592 93),Z6150,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2495 49),Z7082,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3425,(R Z7776 u52 52),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,Z7824,(R u65 Z19 65)⟩,⟨(R u20 Z990 20),Z4875,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6286,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7146 u52 52) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z3760,Z176,Z176⟩,⟨Z1193,(R (R Z5109 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1936,(R Z6484 u88 88),Z1936,Z1936⟩,⟨Z2772,(R Z7397 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z369,Z4062,Z369,Z369⟩,⟨Z1362,Z5499,Z1362,Z1362⟩,⟨(R u106 Z2180 106),(R (R Z6672 u52 52) u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z2959 60),(R Z7560 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4462,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1485 93),Z5986,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R Z6872 u52 52),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),Z4955,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1787 u39 39),Z6376,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2586 49),Z7252,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1212 20),(R (R Z5129 u14 14) u78 78),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1975,Z6536,Z1975,Z1975⟩,⟨Z2791,(R (R Z7504 u88 88) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4144 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z5589,Z1393,Z1393⟩,⟨Z2211,Z6759,Z2211,Z2211⟩,⟨Z3042,(R Z7582 u52 52),Z3042,Z3042⟩⟩,⟨⟨(R Z614 u80 80),Z4556,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1501 29),(R Z6028 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6949,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3312 u124 124),Z7692,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1117,Z5006,Z1117,Z1117⟩,⟨Z1825,Z6408,Z1825,Z1825⟩,⟨Z2626,(R Z7312 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R Z295 u78 78),Z3866,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,(R Z6578 u52 52),Z2044,Z2044⟩,⟨(R u103 Z2830 103),Z7520,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z512,(R (R Z4174 u14 14) u78 78),Z512,Z512⟩,⟨Z1416,Z5700,Z1416,Z1416⟩,⟨Z2241,(R Z6810 u104 104),Z2241,Z2241⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7618 u52 52),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 Z795 16),Z4738,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6082,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u16 Z2450 16),(R Z6995 u52 52),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3352,(R Z7743 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R (R Z5088 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1860,(R Z6448 u64 64),Z1860,Z1860⟩,⟨Z2731,(R Z7345 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z3978 u14 14) u78 78),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1335,(R (R Z5189 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R Z6624 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2871,(R Z7541 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z563 u79 79),Z4350,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1440,Z5788,Z1440,Z1440⟩,⟨(R u106 Z2281 106),(R Z6831 u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3205,(R Z7643 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z929,(R (R Z4764 u14 14) u78 78),Z929,Z929⟩,⟨(R u16 Z1623 16),Z6184,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2507 113),Z7086,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,(R Z7785 u52 52),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R Z7835 u52 52),(R u65 Z23 65)⟩,⟨(R u20 Z995 20),(R (R Z4906 u14 14) u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1734 u42 42),Z6350,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2549 113),Z7165,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z185,Z3765,Z185,Z185⟩,⟨(R Z1198 u88 88),(R (R Z5114 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,Z6494,Z1943,Z1943⟩,⟨Z2776,Z7492,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z373 16),Z4078,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1375,Z5516,Z1375,Z1375⟩,⟨(R u106 Z2184 106),Z6694,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2990,(R Z7567 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z593,Z4492,Z593,Z593⟩,⟨(R u93 Z1489 93),Z5996,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R Z6883 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,(R (R Z7674 u52 52) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z4964,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1796 103),Z6384,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),(R (R Z7266 u52 52) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z263,Z3827,Z263,Z263⟩,⟨Z1217,(R (R Z5136 u14 14) u78 78),Z1217,Z1217⟩,⟨(R u103 Z2021 103),Z6544,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2812 u39 39),(R Z7508 u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z459,(R (R Z4148 u14 14) u78 78),Z459,Z459⟩,⟨Z1401,Z5613,Z1401,Z1401⟩,⟨Z2219,Z6796,Z2219,Z2219⟩,⟨(R Z3047 u124 124),(R Z7587 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4601,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),Z6048,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6960,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R Z3316 u124 124),(R (R Z7706 u52 52) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨Z1127,Z5015,Z1127,Z1127⟩,⟨Z1833,(R Z6418 u104 104),Z1833,Z1833⟩,⟨(R (R Z2676 u84 84) u124 124),Z7316,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3875,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1307,(R (R Z5160 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2049,Z6592,Z2049,Z2049⟩,⟨Z2840,Z7524,Z2840,Z2840⟩⟩,⟨⟨Z536,(R (R Z4183 u14 14) u78 78),Z536,Z536⟩,⟨(R u20 Z1421 20),Z5712,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u60 Z2252 60),Z6815,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7629 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4745,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R Z6098 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2473,(R Z7011 u104 104),Z2473,Z2473⟩,⟨Z3373,(R Z7754 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,(R (R Z5092 u14 14) u78 78),Z1158,Z1158⟩,⟨(R Z1867 u104 104),(R Z6456 u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2749,(R Z7364 u52 52),Z2749,Z2749⟩⟩,⟨⟨Z357,Z3994,Z357,Z357⟩,⟨Z1345,Z5434,Z1345,Z1345⟩,⟨(R u106 Z2165 106),(R Z6632 u52 52),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7545 u64 64) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z567,Z4366,Z567,Z567⟩,⟨(R (R Z1461 u84 84) u124 124),Z5856,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2297 45),Z6843,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3209,(R Z7647 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z933 u84 84),Z4804,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6210 u52 52),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z7090,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R Z7798 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R (R Z7841 u52 52) u64 64),(R u65 Z27 65)⟩,⟨(R u20 Z1003 20),(R (R Z4910 u14 14) u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u106 Z1749 106),(R Z6356 u88 88),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2553 113),(R Z7207 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3801,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1203,(R (R Z5118 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1960,(R Z6504 u104 104),Z1960,Z1960⟩,⟨Z2780,Z7496,Z2780,Z2780⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4132 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1382,Z5542,Z1382,Z1382⟩,⟨(R u106 Z2188 106),(R Z6723 u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2999,(R (R Z7572 u52 52) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z600,Z4510,Z600,Z600⟩,⟨(R u93 Z1493 93),(R Z6006 u52 52),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6907,Z2329,Z2329⟩,⟨Z3298,(R (R Z7681 u64 64) u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,Z4977,Z1096,Z1096⟩,⟨(R u103 Z1808 103),Z6392,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2604 113),(R Z7281 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z276,Z3831,Z276,Z276⟩,⟨Z1254,(R (R Z5142 u14 14) u78 78),Z1254,Z1254⟩,⟨(R (R u103 Z2025 103) u104 104),Z6552,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2818,Z7512,Z2818,Z2818⟩⟩,⟨⟨Z488,(R (R Z4155 u14 14) u78 78),Z488,Z488⟩,⟨Z1408,Z5658,Z1408,Z1408⟩,⟨Z2224,(R Z6800 u52 52),Z2224,Z2224⟩,⟨(R u60 Z3055 60),(R Z7597 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4702,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1530 93),(R Z6056 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),(R (R Z6974 u88 88) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,(R (R Z7722 u52 52) u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,Z5025,Z1140,Z1140⟩,⟨Z1846,(R Z6428 u52 52),Z1846,Z1846⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7320 u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3879,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1322,(R (R Z5178 u14 14) u78 78),Z1322,Z1322⟩,⟨(R Z2053 u39 39),(R Z6604 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2856,Z7532,Z2856,Z2856⟩⟩,⟨⟨Z547,(R (R Z4188 u14 14) u78 78),Z547,Z547⟩,⟨Z1425,Z5746,Z1425,Z1425⟩,⟨(R Z2264 u42 42),(R Z6820 u88 88),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3158,(R (R Z7635 u88 88) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4754 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R Z6122 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7029,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3385,Z7761,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1169,(R (R Z5098 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u45 Z1879 45),(R (R Z6464 u88 88) u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2757,(R Z7375 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z361 16),Z4016,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1353,Z5464,Z1353,Z1353⟩,⟨(R u106 Z2172 106),(R Z6652 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u49 Z2895 49),(R Z7551 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z572 16),Z4402,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1468 29),Z5958,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6854,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3234 u64 64),(R Z7655 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z962,Z4839,Z962,Z962⟩,⟨(R (R Z1657 u80 80) u88 88),Z6240,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z7094 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,(R (R Z7804 u52 52) u104 104),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34662 ok34662)
