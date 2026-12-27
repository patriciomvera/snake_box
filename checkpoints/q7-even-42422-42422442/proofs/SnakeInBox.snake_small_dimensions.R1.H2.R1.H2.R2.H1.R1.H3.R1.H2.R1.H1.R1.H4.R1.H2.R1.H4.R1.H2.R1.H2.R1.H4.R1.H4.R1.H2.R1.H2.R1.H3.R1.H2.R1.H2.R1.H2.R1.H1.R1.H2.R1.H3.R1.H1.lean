import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s36800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 8707754997987748134934) (lf 57349)) (node (lf 11068532865973856059404) (lf 1117015860944044048) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 112713566560397) (lf 9298059832039456702516) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590604) (lf 140754334023716) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9740205152082650513412) (lf 1597456) (lf 1107994371796418630) (lf 9740205152082650513412)) (node (lf 846776247694688404) (lf 9150449838557864919070) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 120960574963908) (lf 8265096213702441074752) (lf 120960574963908) (lf 120960574963908)) (node (lf 140204310421719) (lf 1044949473161969744) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12013723795) (lf 12885450816) (lf 1153051260938453072) (lf 12013723795)) (node (lf 12685058221) (lf 116559507521576) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 9371954913417183887446) (lf 6510321741) (lf 6510321741)) (node (lf 141303956119745) (lf 792711609138135052) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1351717) (lf 1144006672784883728) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 136350985551916) (lf 5839069255) (lf 5839069255)) (node (lf 7315726437) (lf 96767426281486) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 1044913185855307790) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3342701) (lf 936845490522816548) (lf 1597579)) (node (lf 8707709976289488437388) (lf 92369580261406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747531) (lf 136351522422836) (lf 7449747531) (lf 7449747531)) (node (lf 8523735147) (lf 11812429940) (lf 8523735147) (lf 8523735147))) (node (node (lf 11476787339) (lf 963877533244899358) (lf 107759924707384) (lf 11476787339)) (node (lf 31339772813353) (lf 8265105202209998159902) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 9372081002112122585152) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121032761) (lf 1130534364192292972) (lf 8121032761) (lf 8121032761))) (node (node (lf 117110136283269) (lf 13690830915) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575583) (lf 7084360466799689891884) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 1130480481410842632) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 936825693676175372) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682362613892) (lf 1135002771930857488) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535120453641) (lf 7379562416274619760686) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 96767426330644) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 1153035863346249742) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 8560181053094384680996) (lf 11074084997)) (node (lf 16040583343) (lf 7084333437505344225310) (lf 16040583343) (lf 16040583343)) (node (lf 5436448785) (lf 1008918473160097846) (lf 5436448785) (lf 5436448785)) (node (lf 1126035163082014898) (lf 138004682096696) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 918828891447050372) (lf 918828887084392492) (lf 140753326932024) (lf 918828891447050372)) (node (lf 1007679) (lf 8264916056523206393896) (lf 1007679) (lf 1007679)) (node (lf 8120967253) (lf 138551887888456) (lf 8120967253) (lf 8120967253)) (node (lf 14020088513050675216444) (lf 792711608869699592) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118208171532423) (lf 1117010363385823299) (lf 118208171532423) (lf 118208171532423)) (node (lf 17248559281) (lf 1144008871808253996) (lf 17248559281) (lf 17248559281)) (node (lf 17114587295) (lf 1130531058946473992) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 7674512145478718750734) (lf 3408145) (lf 3408145))) (node (node (lf 1333122668064743432) (lf 442384) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 110514274869385) (lf 116559910174766) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892551) (lf 137998776074262) (lf 1892551) (lf 1892551)) (node (lf 3342661) (lf 1071953478270435348) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 86865915133968) (lf 129754184122424) (lf 10134560903)) (node (lf 16308920467) (lf 9150395795362336374814) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 16912449590) (lf 14430150867) (lf 14430150867)) (node (lf 69827109511223) (lf 1130538759554515012) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 95668115988614) (lf 1116991671687995444) (lf 8560226107782356140102) (lf 95668115988614)) (node (lf 2056363) (lf 7379562412976084877352) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 9372081008709192351820) (lf 1810643) (lf 1810643)) (node (lf 141304358887647) (lf 74774575775752) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1288063580368977934) (lf 774706000279355408) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 97926681115941660810297348) (lf 9371846803936382615596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 96766419492876) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 7674584203072756809742) (lf 3408159) (lf 3408159))) (node (node (lf 90068884478223274941366282) (lf 13422362640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 876619) (lf 9372080992216517935150) (lf 876619) (lf 876619)) (node (lf 1117020816129425576) (lf 90170355810340) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424599) (lf 882802294054748182) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3195235) (lf 9076734915458884042774) (lf 286727)) (node (lf 130303739125925) (lf 1135043453861691408) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 112162266251316) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 107763951951940) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490004103) (lf 139646432993296) (lf 1071971072335528016) (lf 13490004103)) (node (lf 846776247694688404) (lf 9150485867354883948574) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990909030104334484) (lf 9371900858127027437632) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1144050661371822294) (lf 1130534362313244752) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1220629) (lf 918844280247222307) (lf 1153056758496673872) (lf 1220629)) (node (lf 1564735) (lf 123156577386536) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 9372062999808240975958) (lf 8389369941) (lf 8389369941)) (node (lf 1157564759124213952) (lf 7674512144379207122956) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88255274414891845003001860) (lf 918828887084204048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044231) (lf 9372080991117006307372) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 1130511268139532302) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 7305793436785970806798) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3482023) (lf 1107982276363206692) (lf 872488965)) (node (lf 11142328850567594852366) (lf 6641602572536254922782) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449698375) (lf 9372080995515052818484) (lf 7449698375) (lf 7449698375)) (node (lf 140203773485231) (lf 17181311131) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957195) (lf 1116979577060089886) (lf 108859436351544) (lf 1140957195)) (node (lf 66524279136297) (lf 9371909846634584522782) (lf 66524279136297) (lf 66524279136297)) (node (lf 999917328870719638) (lf 9150503904843137646664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712122600) (lf 1108015258960576620) (lf 16712122600) (lf 16712122600))) (node (node (lf 47830836371475) (lf 1135019264605519939) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325151) (lf 98967589650476) (lf 17114325151) (lf 17114325151)) (node (lf 6510338079) (lf 1130493675550572552) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 7674737324360576057356) (lf 3514795) (lf 3514795))) (node (node (lf 15503532167) (lf 900818886352863248) (lf 15503532167) (lf 15503532167)) (node (lf 5436416069) (lf 105564793733166) (lf 5436416069) (lf 5436416069)) (node (lf 7986864231) (lf 1130511268542185492) (lf 7986864231) (lf 7986864231)) (node (lf 3375425) (lf 1107963581578510350) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 8707800041680603316260) (lf 13221601413)) (node (lf 106114751783085) (lf 7895990176750040891422) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 1144026463994478646) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867093) (lf 17181139000) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 963864884029186092) (lf 7674737355146901635140) (lf 1171471)) (node (lf 1548467) (lf 8264925063722461151272) (lf 1548467) (lf 1548467)) (node (lf 1549291054145634376) (lf 116561923440716) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 141304224653501) (lf 1153003977105915912) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1237129) (lf 1144031961552699459) (lf 1237129) (lf 1237129)) (node (lf 614467) (lf 7896071249239915102252) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 1130534357481406472) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277077) (lf 675618013189423118) (lf 3277077) (lf 3277077))) (node (node (lf 11879653513) (lf 900825483422728208) (lf 11879653513) (lf 11879653513)) (node (lf 128107132035269) (lf 8265105211006091182126) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 1130517865746268182) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293511) (lf 936830091722686484) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1171591) (lf 105557613084688) (lf 17181311032) (lf 1171591)) (node (lf 31339638579221) (lf 918821190502891550) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 7822320312737077985344) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260727) (lf 936857584546742342) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 44531361898505) (lf 112155286855734) (lf 9076734941847163109446) (lf 44531361898505)) (node (lf 4362575917) (lf 9371810772940340330536) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 9371909876321398472788) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 8560172030501967134728) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613777367054) (lf 864777994168942608) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 9150503889449974857772) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 936833944040112140) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 9076536752677232869390) (lf 3522847) (lf 3522847))) (node (node (lf 11745452171) (lf 954875276826345488) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 12080037940) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925227) (lf 891802896575283236) (lf 1925227) (lf 1925227)) (node (lf 3277145) (lf 1071953478404653078) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 9076861016248450646038) (lf 1106053)) (node (lf 130304007577741) (lf 6420223629252828135454) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 116560312827956) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 114361021718608) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 900812293645844612) (lf 810734798842003486) (lf 1108013063494090856) (lf 900812293645844612)) (node (lf 65424767508503) (lf 9298077834343338311710) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839052823) (lf 123158187999296) (lf 5839052823) (lf 5839052823)) (node (lf 2039929) (lf 1062977065811017832) (lf 2039929) (lf 2039929))) (node (node (lf 5704687637) (lf 13423370312) (lf 1153056760107286632) (lf 5704687637)) (node (lf 8523358271) (lf 138549740404776) (lf 8523358271) (lf 8523358271)) (node (lf 1024093) (lf 9298276029010826690656) (lf 1024093) (lf 1024093)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075))) (node (node (lf 125905692598437) (lf 1135001672419213328) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 9297969756748374245422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1062934733740933134) (lf 7852564517) (lf 7852564517)) (node (lf 3408183) (lf 7674737325460087685134) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 936838887815708708) (lf 1409392645)) (node (lf 12819243183) (lf 7527046288075924013086) (lf 12819243183) (lf 12819243183)) (node (lf 12322920488879407054918) (lf 1008911876090232886) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 131407344877742) (lf 108862053597240) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 42334217707533) (lf 1144001175226966046) (lf 114356994572344) (lf 42334217707533)) (node (lf 11511308769138242404404) (lf 136350046027806) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9076798001593970114710) (lf 116561655005256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 140754334629998) (lf 1040507) (lf 1040507))) (node (node (lf 10256777044238822162438) (lf 963886881576763476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702584) (lf 900814488306368556) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1040479) (lf 137997836550152) (lf 1040479) (lf 1040479)) (node (lf 3211529) (lf 1044912087149379596) (lf 3211529) (lf 3211529))) (node (node (lf 126455515512966) (lf 1116991671687872528) (lf 126455515512966) (lf 126455515512966)) (node (lf 4899512329) (lf 109962840309806) (lf 4899512329) (lf 4899512329)) (node (lf 16577798375) (lf 1062934734143586324) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 738671706507608084) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 1153035864822644772) (lf 7231862348606289805445)) (node (lf 105564995961004) (lf 9297942726354516951070) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 1144030862041055286) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329300533) (lf 936856485035114564) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3154370575) (lf 98960543236148) (lf 8560226106682844512324) (lf 3154370575)) (node (lf 1564851) (lf 8264952085320225423400) (lf 1564851) (lf 1564851)) (node (lf 1549304248956256328) (lf 9150548943038434689100) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9445872513899808129212) (lf 96766150508552) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269907) (lf 1135030264486920288) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 9298023798844391161900) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 140746616168456) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326231) (lf 8559964868217642598414) (lf 3326231) (lf 3326231))) (node (node (lf 128104984289445) (lf 12885426192) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044949476249747652) (lf 9371909855430677545006) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 1071941933532561430) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457357) (lf 936830094138802196) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 112155286855696) (lf 1062957276011003972) (lf 1630343)) (node (lf 64325255864357) (lf 1116979577059983390) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933397) (lf 9371846814931498893376) (lf 5704933397) (lf 5704933397)) (node (lf 113039213253971786519593046) (lf 1062958374113345606) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1225023080250851340) (lf 548918) (lf 9076861042636729712710) (lf 1225023080250851340)) (node (lf 499765) (lf 109962437656616) (lf 499765) (lf 499765)) (node (lf 1728715) (lf 9371954912317672259668) (lf 1728715) (lf 1728715)) (node (lf 141304359002337) (lf 1153030365385375752) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8191210140077751713934) (lf 10603446288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 9150539918246993887276) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 137998105477132) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 936845489046421518) (lf 3309861) (lf 3309861))) (node (node (lf 1417261) (lf 1144026463994478608) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 105565196386356) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1044925283906158628) (lf 15906726091) (lf 15906726091)) (node (lf 3391835) (lf 891795194289520662) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1153056754604359702) (lf 1138823)) (node (lf 8707709976289488486564) (lf 7527028273677414498334) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 123157382692916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 129754184507500) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5033271307) (lf 918841536971112478) (lf 140753998577782) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 116558836432926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 136352327729216) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147449) (lf 1130538761970434152) (lf 8121147449) (lf 8121147449))) (node (node (lf 117110136283283) (lf 954875276826345507) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243487) (lf 8264925065921484406828) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 139654620758136) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 936845488912203788) (lf 3260675) (lf 3260675))) (node (node (lf 125906229502117) (lf 864786790262095888) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 1008901980485500974) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 140747891392526) (lf 15638241445) (lf 15638241445)) (node (lf 3277113) (lf 9076689875064563744782) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630683653) (lf 3277175) (lf 7674728330355460833316) (lf 4630683653)) (node (lf 11745452175) (lf 9150359766565317345310) (lf 11745452175) (lf 11745452175)) (node (lf 12322920488879407022094) (lf 963880277192015926) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7986913395) (lf 138004279394360) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552835723) (lf 11274616867) (lf 1108013059601662008) (lf 112711552835723)) (node (lf 499755) (lf 9372062969021915398174) (lf 499755) (lf 499755)) (node (lf 6510272585) (lf 9150548940839411433544) (lf 6510272585) (lf 6510272585)) (node (lf 2056427) (lf 792710509358055432) (lf 2056427) (lf 2056427))) (node (node (lf 10671546503) (lf 1117009263874179139) (lf 10671546503) (lf 10671546503)) (node (lf 175926223011896) (lf 1008900880973873196) (lf 175926223011896) (lf 175926223011896)) (node (lf 17114603743) (lf 1130512367248523272) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 6051198666989325418510) (lf 3195149) (lf 3195149))) (node (node (lf 31338833158153) (lf 109955995058192) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 112161863598126) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1130493676490096662) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 882802293920530452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 107763951239224) (lf 4764803079)) (node (lf 3691421747) (lf 7822230222052832739358) (lf 3691421747) (lf 3691421747)) (node (lf 15034097864) (lf 1117015860944044086) (lf 15034097864) (lf 15034097864)) (node (lf 112434528969722038816768052) (lf 1062957274601717828) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 783713206178758790) (lf 954870335466537012) (lf 1044942873474957380) (lf 783713206178758790)) (node (lf 1466539) (lf 1008898681950617640) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 9371954907919625748556) (lf 778315) (lf 778315)) (node (lf 14093884496544902398014) (lf 140749300629512) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 156136825651220) (lf 17046683715) (lf 156136825651220) (lf 156136825651220)) (node (lf 42336097181701) (lf 8265042159511796252716) (lf 42336097181701) (lf 42336097181701)) (node (lf 1153045214564942032) (lf 698140415009931276) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473693) (lf 792723703900438542) (lf 3473693) (lf 3473693))) (node (node (lf 1400875) (lf 918844280247222288) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747592) (lf 9371954891426951331886) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899561) (lf 140747891458070) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440975) (lf 7305649325995941199894) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40134926016521) (lf 117660831105040) (lf 1044943977013116998) (lf 40134926016521)) (node (lf 93091568025198314593337380) (lf 7527136360068471586846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433429) (lf 9150503900445091135552) (lf 7852433429) (lf 7852433429)) (node (lf 136905775538391) (lf 1130538759688732742) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1543675923) (lf 954868679756505152) (lf 9076843033735778336848) (lf 1543675923)) (node (lf 1024061) (lf 112161460944936) (lf 1024061) (lf 1024061)) (node (lf 1663131) (lf 9372062998708729348180) (lf 1663131) (lf 1663131)) (node (lf 141304358772929) (lf 9076861008551869251592) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15033958558) (lf 783718697226534928) (lf 15033958558) (lf 15033958558)) (node (lf 8412634141899923931268) (lf 123156845821996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 1130485979371716622) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 140749300678670) (lf 3309867) (lf 3309867))) (node (node (lf 59926403915789) (lf 1144030862041055248) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 7822320306140008218676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1071946881670430756) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 7305793441184017317910) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 8781541974282720559126) (lf 155653)) (node (lf 11068532865973856010252) (lf 16643981328) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886871693) (lf 9371846808334429126708) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 11812429880) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9740205152083120300038) (lf 136347495456784) (lf 140750777352262) (lf 9740205152083120300038)) (node (lf 103366241173668) (lf 9298023791147809767454) (lf 103366241173668) (lf 103366241173668)) (node (lf 990909030104334484) (lf 116561118134336) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323415) (lf 1130531063778312272) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14161207443) (lf 13087801408) (lf 1153052360450097232) (lf 14161207443)) (node (lf 16980091061) (lf 9298113868637915480104) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 136353804124246) (lf 8389402717) (lf 8389402717)) (node (lf 1157564759124410592) (lf 639588116658765836) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 29140078370853) (lf 810742494416699408) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 138550008840236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 138000521609230) (lf 7852597349) (lf 7852597349)) (node (lf 3506477) (lf 78073110659086) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3162479) (lf 1044931881579905060) (lf 1597587)) (node (lf 1433647) (lf 9150341752166807830558) (lf 1433647) (lf 1433647)) (node (lf 7449747527) (lf 138550545711156) (lf 7449747527) (lf 7449747527)) (node (lf 8523735143) (lf 16845766772) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 1008913529518686238) (lf 140750642249784) (lf 13624270987)) (node (lf 66524279136309) (lf 117658348077086) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068439) (lf 7822338331533634011208) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956300009) (lf 129752774901868) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 954862087049461892) (lf 13691805772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341567) (lf 7379508371979579588652) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 698136016694919176) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 76973599031308) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682631049348) (lf 1144009971319816208) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047028807) (lf 7527136368864564609070) (lf 7047028807) (lf 7047028807)) (node (lf 7449944167) (lf 96766956363796) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 1153049057485979662) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 8781541981979301953572) (lf 13221568645)) (node (lf 16040452239) (lf 7379481342685233922078) (lf 16040452239) (lf 16040452239)) (node (lf 6510223433) (lf 13690830902) (lf 6510223433) (lf 6510223433)) (node (lf 66528306159669) (lf 10402824248) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 112161729912970) (lf 918841537910636588) (lf 140753461166136) (lf 112161729912970)) (node (lf 417835) (lf 94569274638376) (lf 417835) (lf 417835)) (node (lf 8120868937) (lf 139651399532616) (lf 8120868937) (lf 8120868937)) (node (lf 14020088513050138345532) (lf 639585917635510280) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 963857191810515078) (lf 1117010368419266646) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1153027620231151792) (lf 7379562415175108132908) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843297) (lf 1062934733338279944) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 8559955861018387841038) (lf 3457297) (lf 3457297))) (node (node (lf 11879653541) (lf 136347495350288) (lf 11879653541) (lf 11879653541)) (node (lf 128107132035271) (lf 9150539919346505515054) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 882790749182656534) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 96766956306452) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 107213658325008) (lf 130853695766584) (lf 1122439)) (node (lf 133052988022930) (lf 9297969747952281223198) (lf 133052988022930) (lf 133052988022930)) (node (lf 16309199059) (lf 17046683702) (lf 16309199059) (lf 16309199059)) (node (lf 66528440279095) (lf 140750642962500) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 783713206178758790) (lf 1135006070465912884) (lf 8707800060372300988486) (lf 783713206178758790)) (node (lf 9224227824150015983770) (lf 7527136365566029725736) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 8265105231896812109908) (lf 1810635) (lf 1810635)) (node (lf 141304358887615) (lf 140746615619592) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1288081172555022350) (lf 783713199668314128) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 97926681115943859833552900) (lf 7822338316140471222316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843811) (lf 138000521592844) (lf 843811) (lf 843811)) (node (lf 3440927) (lf 8560027918612425900046) (lf 3440927) (lf 3440927))) (node (node (lf 11745468587) (lf 1117002666804314128) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 900818886352879668) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 137999715598372) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490135) (lf 891809493309505558) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548871) (lf 3228003) (lf 1153035863883120662) (lf 548871)) (node (lf 97318390243469) (lf 1144050653250650128) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960662733) (lf 9150503893848021368884) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590605) (lf 138001864065092) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11342520453) (lf 139651063988240) (lf 114361021399120) (lf 11342520453)) (node (lf 103366241058964) (lf 8265060166213724373022) (lf 103366241058964) (lf 103366241058964)) (node (lf 120960574849172) (lf 8265105220901695832128) (lf 120960574849172) (lf 120960574849172)) (node (lf 1117028513516142806) (lf 138002668879952) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 3556941843) (lf 918844288233209928) (lf 9076861061328427384936) (lf 3556941843)) (node (lf 4362592311) (lf 9150593959243499175976) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 136354475212896) (lf 761941) (lf 761941)) (node (lf 1157564758855778496) (lf 1153003977374351372) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 88255274414894044026257412) (lf 954857684640038928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575462789314) (lf 7822230230848925761582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 891797947900542990) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 8560172033800502018062) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3195253) (lf 140749300858916) (lf 1409359877)) (node (lf 1360147564766552078) (lf 774706000950558750) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 7449698319) (lf 900825483422728246) (lf 7449698319) (lf 7449698319)) (node (lf 140203773452463) (lf 17181925552) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3020005387) (lf 1116999920575774750) (lf 1107994367903711288) (lf 3020005387)) (node (lf 35737953542185) (lf 123155906297886) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 9298077857433082495048) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477928) (lf 140754334613612) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 30238650327047) (lf 1135019269370642508) (lf 30238650327047) (lf 30238650327047)) (node (lf 1144019871287591070) (lf 9297969755648862617644) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 778327) (lf 96767426232328) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 8560181039900245147660) (lf 3547567) (lf 3547567))) (node (node (lf 15503581319) (lf 918833285130780688) (lf 15503581319) (lf 15503581319)) (node (lf 57729796874309) (lf 9150449847353957941294) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 891797948303196180) (lf 7449927751) (lf 7449927751)) (node (lf 3408193) (lf 792716007721582612) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 8781587017975575740452) (lf 11074183301)) (node (lf 106114751783081) (lf 8264925058224903012382) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535388905489) (lf 1008922871206674486) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867061) (lf 17181925432) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 25840603766799) (lf 13087637548) (lf 8560181070686570725444) (lf 25840603766799)) (node (lf 1548459) (lf 95668786282536) (lf 1548459) (lf 1548459)) (node (lf 1549304248956272724) (lf 9371900864724097204300) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153060609606910172) (lf 792723703497785352) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1220745) (lf 15033172003) (lf 1220745) (lf 1220745)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 141302345490641) (lf 137997837041672) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293461) (lf 7231799294908138962958) (lf 3293461) (lf 3293461))) (node (node (lf 15637815465) (lf 918839882200645648) (lf 15637815465) (lf 15637815465)) (node (lf 114912455598217) (lf 117659421818926) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 1044920335768289302) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342663) (lf 140747420925972) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 109955994902544) (lf 891820490170613828) (lf 13355835527)) (node (lf 29140480991253) (lf 963857187447685150) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 109964048269376) (lf 16309182611) (lf 16309182611)) (node (lf 65428660084791) (lf 1130517868967493702) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 44531361882121) (lf 117653516083254) (lf 1153035867104346182) (lf 44531361882121)) (node (lf 532541) (lf 7527172394363048755240) (lf 532541) (lf 532541)) (node (lf 1827019) (lf 123159530176596) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 1153029265873731592) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671546511) (lf 900806791724777488) (lf 10671546511) (lf 10671546511)) (node (lf 125908377215173) (lf 9371864818334892130348) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1130517865075179532) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 96766553161742) (lf 3178789) (lf 3178789))) (node (node (lf 15772016811) (lf 13690830864) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 7379562419573154644020) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1130512369127571492) (lf 7449976939) (lf 7449976939)) (node (lf 3293529) (lf 96767090524182) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1153051257046138902) (lf 1138821)) (node (lf 130304812884133) (lf 756691602441043998) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 9150539922645040398388) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 138002669371472) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1138699) (lf 86865915330590) (lf 1108015262517346412) (lf 1138699)) (node (lf 65424633258007) (lf 9371864810638310735902) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986667543) (lf 9150593972437638709312) (lf 7986667543) (lf 7986667543)) (node (lf 8121147509) (lf 1130533264412213352) (lf 8121147509) (lf 8121147509))) (node (node (lf 10182981059645083369476) (lf 1117002666804314179) (lf 9076870070726705397868) (lf 10182981059645083369476)) (node (lf 4228309039) (lf 139649252048936) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 9372063005305799114848) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 7674584201973245181964) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063557) (lf 1144008871808172048) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 900815587817996334) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1071941932995690510) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 8560181040999756775438) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3162487) (lf 90167738564644) (lf 2483134469)) (node (lf 11879702671) (lf 7822194193255813709854) (lf 11879702671) (lf 11879702671)) (node (lf 12322848423588385046542) (lf 12885426230) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139654017663150) (lf 138001997414456) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3020005381) (lf 1144021518340046878) (lf 1107999865461932088) (lf 3020005381)) (node (lf 11511308769138242404392) (lf 138549069316126) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510272597) (lf 9150539933640156676168) (lf 6510272597) (lf 6510272597)) (node (lf 2072827) (lf 138005219033204) (lf 2072827) (lf 2072827))) (node (node (lf 10256777044239291965446) (lf 1008922877850550356) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1441187619047702584) (lf 918828887084285996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 882790748243132424) (lf 778271) (lf 778271)) (node (lf 3260681) (lf 1153049057351761932) (lf 3260681) (lf 3260681))) (node (node (lf 15436415110) (lf 1135006070465789968) (lf 15436415110) (lf 15436415110)) (node (lf 57729259970569) (lf 9150485876150976970798) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 137998642348052) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 7305649324896429572116) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1153049058962374692) (lf 1105927)) (node (lf 105564995961000) (lf 9371729702649489375262) (lf 105564995961000) (lf 105564995961000)) (node (lf 123159329734856) (lf 1008923970718318646) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329169461) (lf 1130517868833275972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81604190059559036492267526) (lf 864790088998453300) (lf 8707800059272789360708) (lf 81604190059559036492267526)) (node (lf 1564843) (lf 98967321215016) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 123158993305676) (lf 778333) (lf 778333)) (node (lf 1139548160517701820) (lf 891809492369981448) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269899) (lf 16643981379) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 9371810775139363586092) (lf 1728707) (lf 1728707)) (node (lf 15101305041) (lf 140754333794312) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 8781325797102559870990) (lf 3375389) (lf 3375389))) (node (node (lf 128104447385737) (lf 1116998268757737488) (lf 128104447385737) (lf 128104447385737)) (node (lf 936859236700815496) (lf 123156980039726) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835915945) (lf 1130534358420930582) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539277) (lf 1153035863748902932) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122313) (lf 112163272884240) (lf 1071964475265761348) (lf 1122313)) (node (lf 64325255864341) (lf 1134993975837900830) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 7822338327135587500096) (lf 46734814781461) (lf 46734814781461)) (node (lf 113039213253971786519461942) (lf 1130533262130511942) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1225023080250851336) (lf 138546787147830) (lf 140750776860742) (lf 1225023080250851336)) (node (lf 8389107765) (lf 9298059825442386935848) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 136353669906516) (lf 2056403) (lf 2056403)) (node (lf 141304359002305) (lf 8560226073697495678984) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1581215) (lf 1116979577059786768) (lf 1581215) (lf 1581215)) (node (lf 125908377182341) (lf 9371900847131911159852) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 1130538755796418572) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 1044931880103510030) (lf 3326245) (lf 3326245))) (node (node (lf 24741897609229) (lf 14227767312) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 9150449850652492824628) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1130531060825522212) (lf 15906726059) (lf 15906726059)) (node (lf 3473755) (lf 936831191234314262) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 96768029556772) (lf 1204359)) (node (lf 8707655931444491223180) (lf 7822176178857304195102) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 9150593965840568942644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 138004548419692) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722763) (lf 954849988058832926) (lf 891820483057057848) (lf 9597722763)) (node (lf 11437512781245968695318) (lf 9150539910550412492830) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 118211661586583) (lf 138551351017536) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131113) (lf 140753058881640) (lf 8121131113) (lf 8121131113))) (node (node (lf 12147925125) (lf 954875284275494988) (lf 12147925125) (lf 12147925125)) (node (lf 8523341871) (lf 95669054717996) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 139654889193596) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 1044931879969292300) (lf 3285391) (lf 3285391))) (node (node (lf 810742502202318980) (lf 918829986595848208) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 40136939708425) (lf 11677384750) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 698140415546802196) (lf 15906676933) (lf 15906676933)) (node (lf 3309881) (lf 1153030365788028942) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630814725) (lf 3309943) (lf 8560172045895129923620) (lf 4630814725)) (node (lf 16040452267) (lf 9297933719155262193694) (lf 16040452267) (lf 16040452267)) (node (lf 12322920488879004368910) (lf 13422362678) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577880275) (lf 129752774836280) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552835717) (lf 11274838056) (lf 140753058463800) (lf 112711552835717)) (node (lf 1007677) (lf 9372080983420424912926) (lf 1007677) (lf 1007677)) (node (lf 8120967255) (lf 9298122893429356281928) (lf 8120967255) (lf 8120967255)) (node (lf 2072701) (lf 630578718380752904) (lf 2072701) (lf 2072701))) (node (node (lf 14429708439) (lf 1117009268907638868) (lf 14429708439) (lf 14429708439)) (node (lf 17248559295) (lf 11543167020) (lf 17248559295) (lf 17248559295)) (node (lf 15101321375) (lf 936833943771676680) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 792714907807285262) (lf 3244301) (lf 3244301))) (node (node (lf 57728185999397) (lf 112155286749200) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047028745) (lf 9150503890549486485550) (lf 7047028745) (lf 7047028745)) (node (lf 1958119) (lf 96767426347030) (lf 1958119) (lf 1958119)) (node (lf 3227973) (lf 891809493175287828) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543626759) (lf 3473791) (lf 108863462883384) (lf 1543626759)) (node (lf 7717969971) (lf 7896017198347805163550) (lf 7717969971) (lf 7717969971)) (node (lf 123159329734856) (lf 1135030259721961526) (lf 123159329734856) (lf 123159329734856)) (node (lf 112434676557187076642734132) (lf 1130533261996294212) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 86871016292486) (lf 963869282075697204) (lf 1153049061109858372) (lf 86871016292486)) (node (lf 1466523) (lf 11274731560) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 136353133035596) (lf 680011) (lf 680011)) (node (lf 14093884496544365527102) (lf 882780298319167496) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 156136825651212) (lf 17047249022) (lf 156136825651212) (lf 156136825651212)) (node (lf 97926681115943860034904130) (lf 109962706092076) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 738675560435449868) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 738668407972724750) (lf 3490077) (lf 3490077))) (node (node (lf 3154485291) (lf 954873077803057168) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249731208) (lf 136351119769646) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108474212521) (lf 140754333909014) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457359) (lf 7674584207470803320854) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740061023700435124228) (lf 123158389325840) (lf 1062958375522631750) (lf 9740061023700435124228)) (node (lf 93091568025198314593337364) (lf 7822284265248361283614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 9298077853035035983936) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672231) (lf 140750777180230) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10134659219) (lf 963875879145463872) (lf 1153049061915164752) (lf 10134659219)) (node (lf 12953559221) (lf 9371864816135868874792) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 9372081013107238862932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224751841) (lf 140746616111112) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 303139) (lf 810740295393411088) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 9150593961442522431532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 738675560569667598) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 882783596854050830) (lf 3326251) (lf 3326251))) (node (node (lf 11068316684945203691532) (lf 14362001424) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724082885) (lf 7896107282434980642868) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1130534359360454692) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 1153029266813255702) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 9076689879462610255894) (lf 548869)) (node (lf 97318390292621) (lf 16912449552) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 7822338320538517733428) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 11812167736) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9740205152083120300036) (lf 138546787147792) (lf 1044949474571255888) (lf 9740205152083120300036)) (node (lf 103366241173652) (lf 9371810767442782191646) (lf 103366241173652) (lf 103366241173652)) (node (lf 120960574963860) (lf 9150539929242110165056) (lf 120960574963860) (lf 120960574963860)) (node (lf 9372063017957968363734) (lf 1062963871671484496) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14161436819) (lf 1135012667535679552) (lf 1107999865462227024) (lf 14161436819)) (node (lf 16980091053) (lf 9371900844932887904296) (lf 16980091053) (lf 16980091053)) (node (lf 794717) (lf 138552827412566) (lf 794717) (lf 794717)) (node (lf 1157564759124410560) (lf 7674485122781442850828) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 29139809902597) (lf 864785690750451728) (lf 29139809902597) (lf 29139809902597)) (node (lf 127008023060679) (lf 139649520484396) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 85221681070094) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 1107963581578018830) (lf 3359023) (lf 3359023)))) (node (node (node (lf 873778601320824964) (lf 3244399) (lf 1071953479344177188) (lf 873778601320824964)) (node (lf 61026049810447) (lf 9371702681051725103134) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436399631) (lf 139650057355316) (lf 5436399631) (lf 5436399631)) (node (lf 8523735087) (lf 135251742646390) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 10603749406) (lf 936857579513495608) (lf 7453250302387237781643)) (node (lf 35737953558569) (lf 9150548917749667250206) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 7896125307828606435400) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200477928) (lf 138004547928172) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1237015) (lf 1117004865827602499) (lf 1237015) (lf 1237015)) (node (lf 12819226783) (lf 7527082324569524437036) (lf 12819226783) (lf 12819226783)) (node (lf 794719) (lf 1130485978969063432) (lf 794719) (lf 794719)) (node (lf 3449251) (lf 140746884055052) (lf 3449251) (lf 3449251))) (node (node (lf 11745435783) (lf 98959670804496) (lf 11745435783) (lf 11745435783)) (node (lf 4899528713) (lf 7822284274044454305838) (lf 4899528713) (lf 4899528713)) (node (lf 7986815079) (lf 85222083723284) (lf 7986815079) (lf 7986815079)) (node (lf 3522875) (lf 9076861011850404134926) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 1153030367264423972) (lf 10000375941)) (node (lf 8781505959783715651726) (lf 7527055295275178770462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436416017) (lf 1117004865827602486) (lf 5436416017) (lf 5436416017)) (node (lf 68727329415253) (lf 16845275192) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 918828891447050372) (lf 954857684640227372) (lf 135247850012728) (lf 918828891447050372)) (node (lf 11585104751533025017898) (lf 9150359772062875484200) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8120967241) (lf 9372081006510169096264) (lf 8120967241) (lf 8120967241)) (node (lf 114852565098911132447113276) (lf 1152999579059339272) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237141) (lf 1135024762163740739) (lf 1237141) (lf 1237141)) (node (lf 565315) (lf 7527136367765052981292) (lf 565315) (lf 565315)) (node (lf 6510338129) (lf 1130533257969762312) (lf 6510338129) (lf 6510338129)) (node (lf 3522833) (lf 6051207674188580175886) (lf 3522833) (lf 3522833))) (node (node (lf 11342749833) (lf 138546787041296) (lf 11342749833) (lf 11342749833)) (node (lf 114912455614601) (lf 9298113871936450363438) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004680) (lf 1130511268676403222) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211591) (lf 1107982275289464852) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 94562496643088) (lf 11812110392) (lf 13355786375)) (node (lf 1482805) (lf 9371756724247253647390) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1144052852273938486) (lf 14295916691) (lf 14295916691)) (node (lf 66528440148023) (lf 140750642700356) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9346855575561) (lf 1144013269854871604) (lf 8781587036667273412678) (lf 9346855575561)) (node (lf 1548349) (lf 8265006128515753967656) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 117661971955796) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 7305793433487435923464) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1288081174635470870) (lf 810734797835190288) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 117111747322053) (lf 8265060173910305767468) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 85221546852364) (lf 942147) (lf 942147)) (node (lf 3473695) (lf 8781388847497343172622) (lf 3473695) (lf 3473695))) (node (node (lf 11611234443) (lf 1135017065582231568) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 918833285130797108) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 882795697320525860) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3178841) (lf 936845489583292438) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3309923) (lf 9076843001849941131286) (lf 548883)) (node (lf 130304007577765) (lf 1144052852273938448) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 9371864822732938641460) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 108863463579718) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13490004101) (lf 878294296917508126) (lf 1107999869354557520) (lf 13490004101)) (node (lf 34638441930775) (lf 112160789856286) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 117660629778496) (lf 1761367) (lf 1761367)) (node (lf 1144050661371723990) (lf 1130538760359821392) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5704425491) (lf 954873077803057187) (lf 1108013059601760360) (lf 5704425491)) (node (lf 4362592303) (lf 9371954888128416448552) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 138553498501216) (lf 8389369933) (lf 8389369933)) (node (lf 1157563659344150720) (lf 792723703766220812) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 99517413531813) (lf 11543085072) (lf 99517413531813) (lf 99517413531813)) (node (lf 963880284776317062) (lf 8264952088618760306734) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 1130512367651176462) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 8781532962685419290638) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3228021) (lf 882795691481956388) (lf 2483101701)) (node (lf 11879702699) (lf 7084324430306089467934) (lf 11879702699) (lf 11879702699)) (node (lf 7449862215) (lf 918839882200645686) (lf 7449862215) (lf 7449862215)) (node (lf 139654017663206) (lf 107762541953080) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3020038157) (lf 1134993975838007326) (lf 140750776483896) (lf 3020038157)) (node (lf 66524816023605) (lf 9150593953745941037086) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108003719927611542) (lf 9371864833728054919240) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17181909224) (lf 138004682145902) (lf 17181909224) (lf 17181909224))) (node (node (lf 47832447049751) (lf 1144026468625399884) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581121) (lf 9371756731943835041836) (lf 1581121) (lf 1581121)) (node (lf 8523604055) (lf 138000521560072) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 8560226075896518934540) (lf 3383707) (lf 3383707))) (node (node (lf 11678318726) (lf 954862082686615568) (lf 11678318726) (lf 11678318726)) (node (lf 44535120437257) (lf 9371810776238875213870) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 1044920335634071572) (lf 7986798663) (lf 7986798663)) (node (lf 3440961) (lf 1153003977911222292) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 936838890231824420) (lf 13221666949)) (node (lf 106114751766697) (lf 95668115193886) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750395921) (lf 14227767350) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528306044981) (lf 891820488761327684) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 2080514063) (lf 1135001672419401772) (lf 891820486144081988) (lf 2080514063)) (node (lf 1548443) (lf 7379508369780556333096) (lf 1548443) (lf 1548443)) (node (lf 1549304248285167688) (lf 8265105227498765598796) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1153060609606910140) (lf 7674584199774221926408) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10067542152) (lf 15033172035) (lf 10067542152) (lf 10067542152)) (node (lf 1614019) (lf 105564659515436) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 1130538755527983112) (lf 15101321425) (lf 15101321425)) (node (lf 3162391) (lf 7305586271203111387150) (lf 3162391) (lf 3162391))) (node (node (lf 15637749897) (lf 954868679756480528) (lf 15637749897) (lf 15637749897)) (node (lf 128106595131529) (lf 9150548926545760272430) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757367775272) (lf 1130531059885998102) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375437) (lf 7674737328758622568468) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 109955995164688) (lf 936856486444400708) (lf 1237127)) (node (lf 64324987412501) (lf 1008893184392478750) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 9150485886046581620800) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 1044943975603830854) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1224988445433233416) (lf 123158389325878) (lf 9076843028238220197958) (lf 1224988445433233416)) (node (lf 8389140541) (lf 7822320299542938452008) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 9150593983432754987092) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 7674737322161552801800) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12819095695) (lf 918821190502694928) (lf 12819095695) (lf 12819095695)) (node (lf 117111478853765) (lf 8265096202707324796972) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1044920335097200652) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 882802293517877262) (lf 3195173) (lf 3195173))) (node (node (lf 15771984011) (lf 1117004865827602448) (lf 15771984011) (lf 15771984011)) (node (lf 42336231399437) (lf 7822284277342989189172) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 936838890701586468) (lf 7315742763) (lf 7315742763)) (node (lf 3342681) (lf 1107982275423682582) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1153052356557783062) (lf 1204357)) (node (lf 130303739076749) (lf 7084306415907579953182) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 8265105214304626065460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 127555161251944) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1006739467) (lf 900806791725080606) (lf 1108016362028974190) (lf 1006739467)) (node (lf 11437260579666835947542) (lf 7896161313535881281566) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 65426780905495) (lf 9298167925027583557696) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147497) (lf 1130534363923857512) (lf 8121147497) (lf 8121147497))) (node (node (lf 12147925139) (lf 1117002671837872200) (lf 1108015258625015916) (lf 12147925139)) (node (lf 4228309023) (lf 9372080988917983051816) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 9372081019704308629600) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 1153011673955860492) (lf 3219847) (lf 3219847))) (node (node (lf 125906229469349) (lf 810743593928343568) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 954858784151748654) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1130534357884059662) (lf 15906709733) (lf 15906709733)) (node (lf 3506487) (lf 8707754993589701623822) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3228023) (lf 140748494667812) (lf 4630618117)) (node (lf 16040468655) (lf 8264916051025648255006) (lf 16040468655) (lf 16040468655)) (node (lf 12322920481182422974478) (lf 1116998268757737526) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139654017630382) (lf 138002668585016) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5167751181) (lf 92362600939555) (lf 140751447654456) (lf 5167751181)) (node (lf 11511308769138242388008) (lf 139648580960286) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 5839167561) (lf 9371900862525073948744) (lf 5839167561) (lf 5839167561)) (node (lf 2089211) (lf 17181925492) (lf 2089211) (lf 2089211))) (node (node (lf 10671546515) (lf 14227767363) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028284) (lf 954857684640120876) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523603999) (lf 1130511267736879112) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 9076861010750892507148) (lf 3293449) (lf 3293449))) (node (node (lf 15436464262) (lf 1144013269854748688) (lf 15436464262) (lf 15436464262)) (node (lf 7047094345) (lf 9371846805035894243374) (lf 7047094345) (lf 7047094345)) (node (lf 1908967) (lf 140754333892628) (lf 1908967) (lf 1908967)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 9076861023945032040484) (lf 1006706695)) (node (lf 105564995944616) (lf 7084360459103108497438) (lf 105564995944616) (lf 105564995944616)) (node (lf 14027423944) (lf 14362001462) (lf 14027423944) (lf 14027423944)) (node (lf 112434676557187077582389332) (lf 1044942876092203076) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 96217938911371) (lf 900818886352863267) (lf 936856482417868868) (lf 96217938911371)) (node (lf 1564827) (lf 9297969753449839362088) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 9150593979034708475980) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 936845488643768328) (lf 2089087) (lf 2089087))) (node (node (lf 156134677839884) (lf 16912449603) (lf 156134677839884) (lf 156134677839884)) (node (lf 1613893) (lf 7527172396562072010796) (lf 1613893) (lf 1613893)) (node (lf 17248821469) (lf 698136016963354636) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 675618017215954958) (lf 3391773) (lf 3391773))) (node (node (lf 128104984289417) (lf 1135012667535654928) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 9150593962542034059310) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 137998776565782) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359055) (lf 9076861015148939018260) (lf 3359055) (lf 3359055)))) (node (node (node (lf 22541129293831) (lf 116553870237712) (lf 1107993272284790852) (lf 22541129293831)) (node (lf 64324987297813) (lf 1144001175226859550) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433477) (lf 8265060184905422045248) (lf 7852433477) (lf 7852433477)) (node (lf 113038991888536552793096246) (lf 1130534361642156102) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1225023080250834952) (lf 918839882200670272) (lf 1153056757825585222) (lf 1225023080250834952)) (node (lf 499757) (lf 7822338313941447966760) (lf 499757) (lf 499757)) (node (lf 1728667) (lf 138552693194836) (lf 1728667) (lf 1728667)) (node (lf 141304358969569) (lf 1153035862943596552) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1843359) (lf 1134993975837704208) (lf 1843359) (lf 1843359)) (node (lf 8412670172896167502018) (lf 117659287601196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 140747891376140) (lf 1892547) (lf 1892547)) (node (lf 3375401) (lf 1071953477867782158) (lf 3375401) (lf 3375401))) (node (node (lf 59926403964965) (lf 1117009263874179088) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 9298023803242437673012) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1062939682415673380) (lf 16040943819) (lf 16040943819)) (node (lf 3490139) (lf 1107967979624529942) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 882802294994272292) (lf 1597575)) (node (lf 8707709976289488486540) (lf 7895963155152276619294) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 9298167918430513791028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 130853696135278) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11476770955) (lf 954870333990141982) (lf 936856480001851448) (lf 11476770955)) (node (lf 11437512784544503578646) (lf 9298113863140357341214) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116164759) (lf 139650862661696) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077753) (lf 140754334580840) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14295408773) (lf 963882476215304259) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 9150368781461153497132) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 11812429947) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 96766419435532) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682631073957) (lf 11677319184) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5436416071) (lf 1116988373153005614) (lf 5436416071) (lf 5436416071)) (node (lf 15906676901) (lf 738675560972320788) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 8560226076996030562318) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3342711) (lf 1153029267752779812) (lf 9463472261)) (node (lf 131403384971407) (lf 9371720695450234617886) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 1117002666804314166) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 138004547862584) (lf 16577880243) (lf 16577880243))) (node (node (lf 94567463469188) (lf 13087604776) (lf 129750157590584) (lf 94567463469188)) (node (lf 516147) (lf 7527046293573482151976) (lf 516147) (lf 516147)) (node (lf 8120885321) (lf 123158724870216) (lf 8120885321) (lf 8120885321)) (node (lf 68727329366109) (lf 7674476113383164837896) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 14362001475) (lf 14429642887) (lf 14429642887)) (node (lf 12953559217) (lf 1116987273641377836) (lf 12953559217) (lf 12953559217)) (node (lf 17114587351) (lf 1130517864806744072) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 7231790287708884205582) (lf 3162383) (lf 3162383))) (node (node (lf 57727112224777) (lf 116553870131216) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 9371864819434403758126) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 138000521674774) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 936845489449074708) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 114361021104184) (lf 4764917767)) (node (lf 12148170899) (lf 8264952079822667284510) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1144037459110920246) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543))) (node (node (lf 95667109314694) (lf 1008913530995081268) (lf 9076861041537218084932) (lf 95667109314694)) (node (lf 2056371) (lf 1116985074618122280) (lf 2056371) (lf 2056371)) (node (lf 12765696389844770111562) (lf 138552156323916) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304358953199) (lf 891787497708126216) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1279072875734794252) (lf 1144052856904466556) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 97926090784102505085681668) (lf 9150485875051465343020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942181) (lf 1130493675819008012) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 7231862345302922264590) (lf 3522845) (lf 3522845))) (node (node (lf 3020251147) (lf 963880277192015888) (lf 3020251147) (lf 3020251147)) (node (lf 1663051) (lf 138550143057966) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 96768030367780) (lf 136904835670185) (lf 136904835670185)) (node (lf 3539279) (lf 1153011674626949142) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9740205138888510980100) (lf 286736) (lf 1071965574777389126) (lf 9740205138888510980100)) (node (lf 99517816152213) (lf 7896071241543333707806) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 9371864829330008408128) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204444672215) (lf 140750776918086) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12013707411) (lf 1008913531800387648) (lf 1062963869054238800) (lf 12013707411)) (node (lf 12953559213) (lf 7896161319033439420456) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 123159664394326) (lf 1810525) (lf 1810525)) (node (lf 141304224751809) (lf 1153056753664835592) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 352291) (lf 11274616848) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 9298167914032467279916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1089999768121016514) (lf 738668412469018638) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3375405) (lf 891790796243009550) (lf 3375405) (lf 3375405))) (node (node (lf 11068532865973856059428) (lf 1117010363385823248) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306155323595) (lf 109963242962996) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478765) (lf 137999716089892) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408225) (lf 7674737329858134196246) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 1153030366324899862) (lf 155655)) (node (lf 95119232770189) (lf 17046683664) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 8265060178308352278580) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 16845766712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342520455) (lf 138551552344080) (lf 1062963873080770640) (lf 11342520455)) (node (lf 99517749035156) (lf 109961766567966) (lf 99517749035156) (lf 99517749035156)) (node (lf 117112082825364) (lf 9298113881832055013440) (lf 117112082825364) (lf 117112082825364)) (node (lf 1144050661371822310) (lf 1130533262801600592) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 7748434236364146507923) (lf 1144019866924638272) (lf 140751447949392) (lf 7748434236364146507923)) (node (lf 1135012671898681516) (lf 117659019165736) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6241820749) (lf 139652339056726) (lf 6241820749) (lf 6241820749)) (node (lf 9482770506747171569856) (lf 1152999579327774732) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 88255274378863047984037892) (lf 900814488306286608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118210990497927) (lf 9372062976718496792620) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 882790748645785614) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 140747018272782) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3285391) (lf 96768030048292) (lf 1089541)) (node (lf 1360121175480811534) (lf 6420241643651337650206) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 7449747471) (lf 9298276004821570879540) (lf 7449747471) (lf 7449747471)) (node (lf 13503584176538450182190) (lf 138005219508342) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1155085) (lf 13087522846) (lf 1044943972181000248) (lf 1155085)) (node (lf 66524816023607) (lf 9298122870339612098590) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951430) (lf 112163608428616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17181909238) (lf 1108015261108060268) (lf 17181909238) (lf 17181909238))) (node (node (lf 30238650327059) (lf 1117004870861127756) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114325167) (lf 8264952087519248678956) (lf 17114325167) (lf 17114325167)) (node (lf 8523620447) (lf 738675560167014408) (lf 8523620447) (lf 8523620447)) (node (lf 3482023) (lf 7674728317161321299980) (lf 3482023) (lf 3482023))) (node (node (lf 15503581353) (lf 864790088797028368) (lf 15503581353) (lf 15503581353)) (node (lf 57729259986953) (lf 8265006131814288850990) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 137998641856532) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 9076870019049658892302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 8560226089090658467876) (lf 11074117765)) (node (lf 97318524526761) (lf 7822203200455068467230) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510223377) (lf 1135019264605519926) (lf 6510223377) (lf 6510223377)) (node (lf 68727329415221) (lf 138005219033144) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112161729912964) (lf 963864884028997667) (lf 17180819512) (lf 112161729912964)) (node (lf 1564861) (lf 783718697763455016) (lf 1564861) (lf 1564861)) (node (lf 12691900407449786155080) (lf 8265096220299510841420) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 141304224653533) (lf 792716006916276232) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10134659209) (lf 1135024766928781398) (lf 10134659209) (lf 10134659209)) (node (lf 581699) (lf 7822284272944942678060) (lf 581699) (lf 581699)) (node (lf 6510321745) (lf 1071941932593037320) (lf 6510321745) (lf 6510321745)) (node (lf 3195157) (lf 792716007318929422) (lf 3195157) (lf 3195157))) (node (node (lf 15637749925) (lf 139646432886800) (lf 15637749925) (lf 15637749925)) (node (lf 128106595147913) (lf 9371900848231422787630) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757368004648) (lf 1130512368188047382) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260743) (lf 140749300727828) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134610055) (lf 95662008287248) (lf 135251742343224) (lf 10134610055)) (node (lf 31339638579237) (lf 864777994169139230) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 7527172407557188288576) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260759) (lf 140754334285892) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 44531361898509) (lf 109964249595958) (lf 936857581929496646) (lf 44531361898509)) (node (lf 4362575925) (lf 105564391079976) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 9150548947436481200212) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106302) (lf 7674728314962298044424) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1288081174635470862) (lf 86865042718736) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 125907840344261) (lf 112161729380396) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 1130512367516958732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 738668411999256590) (lf 3490079) (lf 3490079))) (node (node (lf 15772000427) (lf 1144024264971190288) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 1008905279020384308) (lf 15772246155) (lf 15772246155)) (node (lf 1117020815994978472) (lf 1130511269615927332) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211609) (lf 1044931880640380950) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 1153049058022850582) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 6346436652957855711262) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629957) (lf 8265096207105371308084) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 138001998282822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13490266249) (lf 878296495940796446) (lf 140751448440912) (lf 13490266249)) (node (lf 65425170178103) (lf 9150503881753393463326) (lf 65425170178103) (lf 65425170178103)) (node (lf 7986667591) (lf 9150548936441364922432) (lf 7986667591) (lf 7986667591)) (node (lf 1144050111280365782) (lf 140754334384208) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 3556941829) (lf 963880277192015907) (lf 140753058562152) (lf 3556941829)) (node (lf 4362592287) (lf 136350717116456) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 139653010145376) (lf 761933) (lf 761933)) (node (lf 3162371) (lf 738667308461096972) (lf 3162371) (lf 3162371))) (node (node (lf 95119098552453) (lf 1116987273641295888) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035937878814244998) (lf 98967723868206) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 936833944174329870) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 9076680867865308987406) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 891802890870915108) (lf 4630585349)) (node (lf 131403519221931) (lf 7379472335485979164702) (lf 131403519221931) (lf 131403519221931)) (node (lf 7449665551) (lf 954868679756480566) (lf 7449665551) (lf 7449665551)) (node (lf 1144045712696983726) (lf 138001863180344) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5167521805) (lf 1135014319085289502) (lf 1044949469739221048) (lf 5167521805)) (node (lf 66524816023593) (lf 9371954882630858309662) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553853078) (lf 7896161336625625464904) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1024123) (lf 1130538762373087342) (lf 1024123) (lf 1024123))) (node (node (lf 10256777031044682629126) (lf 963886874261880899) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1441187619047702584) (lf 864785690750533676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054815) (lf 85221278416904) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 1153035863212032012) (lf 3178761) (lf 3178761))) (node (node (lf 15436464296) (lf 12080021520) (lf 15436464296) (lf 15436464296)) (node (lf 7047028805) (lf 7896107279136445759534) (lf 7047028805) (lf 7047028805)) (node (lf 16040927463) (lf 1130531059751780372) (lf 16040927463) (lf 16040927463)) (node (lf 3473729) (lf 792723704303091732) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 9076734923155465437220) (lf 13221798021)) (node (lf 97318457409704) (lf 9150368773764572102686) (lf 97318457409704) (lf 97318457409704)) (node (lf 53331750363153) (lf 1117009263874179126) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528305913909) (lf 1130512371275055172) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3154255887) (lf 918829986596020270) (lf 1153030369411907652) (lf 3154255887)) (node (lf 2056381) (lf 7822230227550390878248) (lf 2056381) (lf 2056381)) (node (lf 1549304248956272712) (lf 117661435084876) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1153060609606779068) (lf 1153011673687425032) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 9150449846254446313516) (lf 1630403) (lf 1630403)) (node (lf 17248821471) (lf 140747891343368) (lf 17248821471) (lf 17248821471)) (node (lf 3277079) (lf 7674521152677973508110) (lf 3277079) (lf 3277079))) (node (node (lf 97318121808009) (lf 1008911876090232848) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 9298122879135705120814) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757233557544) (lf 1062934734277804054) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391821) (lf 1153030366190682132) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355901063) (lf 109964249595920) (lf 1044942877501489220) (lf 13355901063)) (node (lf 31339638464533) (lf 10603642910) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 9298059838636526469184) (lf 1744981) (lf 1744981)) (node (lf 65427854778423) (lf 1130531063107223622) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10035389073414974177288) (lf 442403) (lf 1153049061244076102) (lf 10035389073414974177288)) (node (lf 4094074925) (lf 7896107275837910876200) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 9298167936022699835476) (lf 1826971) (lf 1826971)) (node (lf 141304359002361) (lf 8560181037701221892104) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 14966579343) (lf 954849988058529808) (lf 14966579343) (lf 14966579343)) (node (lf 125908377247941) (lf 116559775957036) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1062934733606715404) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 891809492772634638) (lf 3260709) (lf 3260709))) (node (node (lf 1053937981860438154) (lf 1135019264605519888) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59928820162629) (lf 8265006135112823734324) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1130517866685792292) (lf 16040960235) (lf 16040960235)) (node (lf 3359067) (lf 140749300744214) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 140747555635222) (lf 1597573)) (node (lf 6936768500368374268044) (lf 7379454321087469649950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 117659824472116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 138004279984232) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885787659) (lf 918821190502998046) (lf 140753461706862) (lf 2885787659)) (node (lf 11437512784544570728498) (lf 8265096195010743402526) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 103367511432038389123694614) (lf 9371954901322555981888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440295481) (lf 138004279492712) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14295408787) (lf 1135017065582231619) (lf 14295408787) (lf 14295408787)) (node (lf 8523341879) (lf 7895990184446622285868) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 138555109113976) (lf 16980386013) (lf 16980386013)) (node (lf 3252619) (lf 96766418944012) (lf 3252619) (lf 3252619))) (node (node (lf 99517413499013) (lf 95661135872016) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528773) (lf 963865983540707374) (lf 4899528773) (lf 4899528773)) (node (lf 15638241477) (lf 137998239694862) (lf 15638241477) (lf 15638241477)) (node (lf 3178809) (lf 8781541969884674048014) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 7305793448880598712356) (lf 2483200005)) (node (lf 131403519221903) (lf 94568603549726) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407054862) (lf 1144019866924613686) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1990771) (lf 127553751547960) (lf 1990771) (lf 1990771))) (node (node (lf 81000834017446539126980612) (lf 900827139132686376) (lf 127551134302264) (lf 81000834017446539126980612)) (node (lf 516157) (lf 9298275992726942973982) (lf 516157) (lf 516157)) (node (lf 8120885333) (lf 117661166649416) (lf 8120885333) (lf 8120885333)) (node (lf 2056435) (lf 140754334695542) (lf 2056435) (lf 2056435))) (node (node (lf 14429642899) (lf 14228676692) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028280) (lf 963864884029079596) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101321431) (lf 891797947497889800) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 140746884546572) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 105557411676176) (lf 1384489) (lf 1384489)) (node (lf 5436416009) (lf 8265060175009817395246) (lf 5436416009) (lf 5436416009)) (node (lf 16577847527) (lf 738675561106538518) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 96766955814932) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 140748495159332) (lf 1543577607)) (node (lf 1466419) (lf 7527082316872943042590) (lf 1466419) (lf 1466419)) (node (lf 15034097868) (lf 15033172022) (lf 15034097868) (lf 15034097868)) (node (lf 112434676557187077582258228) (lf 1130531062973005892) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 96217938911367) (lf 918833285130903604) (lf 1153035866970128452) (lf 96217938911367)) (node (lf 2056383) (lf 954855485616865320) (lf 2056383) (lf 2056383)) (node (lf 1007709) (lf 9298167931624653324364) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902529086) (lf 1044931879700856840) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 156136825323532) (lf 16913031292) (lf 156136825323532) (lf 156136825323532)) (node (lf 46734412161093) (lf 7822320301741961707564) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 1130481581190922252) (lf 17248821457) (lf 17248821457)) (node (lf 3440925) (lf 1153003977508569102) (lf 3440925) (lf 3440925))) (node (node (lf 1044931881915941000) (lf 1144019866924613648) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1044945627757707400) (lf 9298167915131978907694) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 1130538756467507222) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408207) (lf 792723704437309462) (lf 3408207) (lf 3408207)))) (node (node (node (lf 40133315338247) (lf 117653516083216) (lf 936857585956028486) (lf 40133315338247)) (node (lf 93089501971846011145191444) (lf 7379562407478526738462) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5704818709) (lf 112163071557696) (lf 5704818709) (lf 5704818709)) (node (lf 140204444672243) (lf 138001997791302) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1204243) (lf 954868679756480547) (lf 1044949470544724048) (lf 1204243)) (node (lf 8389107757) (lf 8265060171711282511912) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 139652204838996) (lf 2056395) (lf 2056395)) (node (lf 141304358969537) (lf 1153049057083326472) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1843393) (lf 1144001175226662928) (lf 1843393) (lf 1843393)) (node (lf 7822338331541218279556) (lf 9371909854331165917228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 140754333827084) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 1107982274886811662) (lf 3244331) (lf 3244331))) (node (node (lf 59926403964941) (lf 1135023662652096528) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 9371810779537410097204) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1130533259848810532) (lf 16040943787) (lf 16040943787)) (node (lf 3539291) (lf 140747555143702) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 891809494249029668) (lf 1204363)) (node (lf 8707709974640019669132) (lf 8264898036627138740254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 9371954894725486215220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 138004682637422) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 963857187447791646) (lf 1044942872669356088) (lf 13624254603)) (node (lf 35737953558581) (lf 9371900839435329765406) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 9298276011418640646208) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131065) (lf 1071986464089030764) (lf 8121131065) (lf 8121131065))) (node (node (lf 14295670933) (lf 963882483530252364) (lf 14295670933) (lf 14295670933)) (node (lf 12953575599) (lf 9297942734051098345516) (lf 12953575599) (lf 12953575599)) (node (lf 1135030266232471756) (lf 698134917183275016) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3318163) (lf 140749300662284) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284316102788) (lf 1116988373152940048) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729796874311) (lf 1144009971319881774) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 1130493676355878932) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 8781587005880947834894) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 7674737337554715590692) (lf 10000343173)) (node (lf 12819226767) (lf 783713200205316126) (lf 12819226767) (lf 12819226767)) (node (lf 6510223437) (lf 954875276826345526) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 130852286480440) (lf 16309182643) (lf 16309182643))) (node (node (lf 112159649513604) (lf 900827139401121836) (lf 1108015258624950328) (lf 112159649513604)) (node (lf 516139) (lf 7822194198753371848744) (lf 516139) (lf 516139)) (node (lf 6510256201) (lf 136352864600136) (lf 6510256201) (lf 6510256201)) (node (lf 14020088513050675347516) (lf 1152998479547695112) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118208171532435) (lf 14362894422) (lf 118208171532435) (lf 118208171532435)) (node (lf 17248559293) (lf 1135001672419295276) (lf 17248559293) (lf 17248559293)) (node (lf 14967038111) (lf 1044920334828765192) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 7305577264003856629774) (lf 3375377) (lf 3375377))) (node (node (lf 57728185999369) (lf 123151745204240) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 8265096203806836424750) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023655) (lf 85222217941014) (lf 2023655) (lf 2023655)) (node (lf 3293509) (lf 1044931880506163220) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 127555160834104) (lf 9597689991)) (node (lf 16308936883) (lf 98966650126366) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 16643981366) (lf 5839167571) (lf 5839167571)) (node (lf 69827109511255) (lf 138001863573572) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 95668115988618) (lf 13087703092) (lf 1153056757691367492) (lf 95668115988618)) (node (lf 1400987) (lf 1144006672784998440) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 139651667968076) (lf 1827037) (lf 1827037)) (node (lf 141304358953151) (lf 936823494652919816) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1302559) (lf 756691601501437968) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 9298059827641410191404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827459) (lf 96767426265100) (lf 827459) (lf 827459)) (node (lf 3359007) (lf 7305649321597894688782) (lf 3359007) (lf 3359007))) (node (node (lf 7181017131) (lf 1008916274136809488) (lf 7181017131) (lf 7181017131)) (node (lf 630859) (lf 139649654702126) (lf 630859) (lf 630859)) (node (lf 1117020816129425608) (lf 138000521789476) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359063) (lf 96767090032662) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605864921497911300) (lf 548880) (lf 108863463260230) (lf 79791760605864921497911300)) (node (lf 103915996881045) (lf 105563719991326) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 7896161332227578953792) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775440087) (lf 140754334302278) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14161191059) (lf 12885426211) (lf 9076861048134287851600) (lf 14161191059)) (node (lf 16980123837) (lf 8265096200508301541416) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 9150593984532266614870) (lf 6510321749) (lf 6510321749)) (node (lf 141304224555201) (lf 6051171644292049518604) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 417827) (lf 1116985074618007568) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 9371954890327439704108) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1130493675953225742) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 936826793187803150) (lf 3391789) (lf 3391789))) (node (node (lf 11068532857727317475340) (lf 15033171984) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886871749) (lf 9150485879449511854132) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 1130538757407031332) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473761) (lf 8560181045397803286550) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p36800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c5258aad03c60a8c8b58a5c8ce319c417e834304920934564467182e628d2335c51508a2105a1f6c2fd06850f8641b873a857b168c8cd429b87c20fb426c84d505820adc075807700b20154338866b0e2e1cac8e587950d860c4c18b82bd056e015c02c805500160004422884f0e5a1ca43c787d50eb60a6c21c81590cc611dc313835d22fe208a3cac4db09b2135416082b700ae016400380010d321a7c15186c1108a213c39687290fbe1d6c3ca47d9955e05cc64b47178ce20fb41ee835506160c5c15b80eb00ee029c02c80550e2e1f643958b152343334c3788cdc962b2c548db91b11a19287642a87d48fb3468450e471780ee0fb4335867109b213541ee835506160c5c15b80eb00ea029c02b805900aa002c0038001234a1f6438b82a30e5a1d4c0ac847706ba044c3de8749904e1d2240fc837103d470e0e381b2a36f34343088b78a34b468466c817718f946866878515082e11446614b158aae2bee28a84168f2b125c3ca8158943b336467086ff18f920968d384c88f2b11dc08984c90e8f46943a3466b80ee0fb4338879508ee0adc26a80eb062e0c4c26c84db07c219ac14788250e5a1d4c0ac482580ae016402a800b00021f543ef8439092e133c3f287e70e221c5441187b90c4e156c1af471789b22872335c07707da19c43ca847707c2136c26c84d505820af415b866b0b16163c38b86c5109e1ca43ad81588e2f0af426c83ed0ce201dc3ca847709aa0c2c18b8309056e03ac02b805900aa2bec0ac87530e5a1e3c3ea829b0872197430f87170d6a2094376853919211c5e38b8c9c8fb30c543ec85390a822aaa57dc2bd09b2136c1f683e10ce219ac2c780770f2a11dc26a83dd06aa0c54189830b062e0c2415b80eb00ea029c02b805900aa1cac0ac87530e5a1e3c3ea829b0872197430f86e715f62c52897c6b30da11e56005800109a2469c1ae466f90861ee2335c07700ae0164005800106be1ee438a87e7099e1e54337866b225d1d562e081b28ce30fb426c84d5056e03ac03b800b000e000433884c106ba1ef438d87492342015402c80eb238619c61f083ed09b6136426a82b701d601dc02b80590ce20a3c2a487fb0ffa1cb439187df0eaa46da8e5c00b0002162c301835f103e20dc3dd51c990aa1f7a50ec7d50fbe287430f84388ce301dc8e08670a3430a8c08991a0a38f45c43fe51c380020fb403b800b09820d743db87111046471c26c84d5057a015c8e151c787c2136426a8313062e198c2a486270ffe10e48e2c7270fb51dfe424877ea3870a6c3c791c18e5a46fe3fd8548a37b152436191bba28a1ff241ac85510891e5614d8795092d19c61898317057a015c02c80550f1e1f5414d86710871209637986f71a2d1c5e68c86fd1a3519c600580010b52189c41188250e221c5c3db883506be0d742ae84b30ce11f8639287e08fc70d3c25283928f2b1f8c40187948fb31ad418482bd0dd21bac32e861f053610e43c9883f0fb12a9e305857c943b136c26c831506260c2c18486b50dce1bac32e853d0a82125c53e8aa7143a292417f91b984960d0a8dbc497235611dc0ac51b580160024000859306be06248d9c7bf0ff21dc258acb15236231f40b98a92a363147420e4b1599422f8458a8b89049646be17e9180a35b17741ed51ab801600041ae91a9899a469e3dc91a590861f9a8d1c78d107e1d5a897c00b001200041af8567225e1eda8d0c5490ffa2ef6391875502b12bee0ac872b0eae1c943c6827b23422ef45b58afb18fa468c60651a1a34232843088b52a343469435991a0a34b2f8458a8b891852468e12581e322d5468628e82ff0d9d467e2ee86aa8dcf1ad4373519d9576184451e519b801600042c2835f0b9646663dc884310251d160a7815301b51cae056912301e2134c26a87450e5610ca8cbc64b05e61b028cac5ef0c29464e3c6883f109546462d885dea31f078c30781910431179e2b486868bcb17942b485e6a31b15cc2bb862ca31715a42b5862ca313085c171818104ae09e28c3d125109d461605385fb2301460e4298844a2f30bc48bc472b8e561f728c0c1e3043945fe42087b6a2fb0f9427d517b8d660c1430886d28c6b1abc31a51798d5e144432586c0a2ef0c2c8aa51758e4e1d0c07851738f5645c64248754a2df4564198516d8602078c123818d22d6103410c516b831a0c0410b478b8f5621243c5516986a20d4c27d486f90de00928b3c0bb032e087a8b1c987145e458c8af5165821212128b1c0cd145d4586066915f8a6645028aec1e306020b8a8adc51102b145668a287aaa2af08740c6825297270c341858b92a2ab096414c46358a221b02319c6330ae218d206fc0df003203828a9c85f22a30cc43d9c72b0f65453e38888070acd452e8a586daa29b20a442d514b90b61e264148788a2930c9c18f87048f0b21543c240fb81f600928a3c461090945164248846a287017c06d5141861e44fe19a913d82ce44ee3d4913990aa1d7a89bc167226b2174899c8030ecd214e42a8852a2630c0410c512f9082201a896c3352257214c42a87a8a2530c34893c2eb066a02b43d8815b224b1ca43ad5123815a056c890c0f10eaa21243a0511fa23e2da4057898ea23f02b405a89ec867314942a4433786720adc19b511d8a0a0bac0ac511b8a520c3c0b2511987c6105288bc43f19b5) (ReplayFast.packedGroup 6 0x5ac09d88471f22283e1a7838c911f08cc7a747678ece3f923efc17508b20fac1aa807300a61f7c4478325029e08cc0b8853f0fc5223e1aa807300a6211e09d87e3962a069c0e591bd07ad1f7e03a807700ae016402a80530ece2e1a3edc6a11fbd1d9e0b5813b0f2a3dba335c0ad0cd51ca61a7838e8cd708ec07580a70cd61c92393c1cb162919ae28a835500ea01dc02c805500e6014c3358727082e0d441f280db1f2217040d9838f03960f6a393c4510e4e091c5708a1705d6457a335c35500b20154029866b0e5219c483b472980a601541aa866b0aae1ca2396cfe3069e283a394c05900a619c4841472796860bac8b14725847605e2338c34f108d0a3e11981c303963d8a11dc173014e01dc03a80eb051e02b4057823b00aa015c0bb87df0e4a115c02a805702ee1f7c11d872500a63dd418f867105fa223a392c05700b2014c83b8fe5069e17041c98145091a12947de908d08ee19848d5467180ae01540bb87df0e4e0bfc19f82fb0fb63fbc02a805702ee088c18f8671145e0514111831f0ce20d5402b805900aa01cc0298ac3034e1c940b0875f0ece1cb439487fb10ba291c2ee919f0fc60f5a523c6b10a921b643308b7a8e4f015402c805702ee1f7c18f83430e4e0f7426a84d9145e2e1c0a2914c945f2d645238a2ea29b1b541aa805900e62b0c8a6905b07ae3eec0e3901f233709bc8da514d87860d3c02981a707261284252849b15d2385c7e3c29b1c4d3dd63a28d8095d313ec28e86a90e052b8e0c780248477015402c805702ee1f7c1aa807300a608ec57482fd03c6085c22b8ae295d305dc5188ae916c908ee02a805900ae05dc3ef831f06aa01cc029823b05fa078c10b888f15c741dc1a785c115c60e3a447c35500ae016402a807300a611644478b879fc63d1c7ef83c304863f9c3918fe8911f223c58ac1b30b6a17041eb488fa3021824307888f034e1adc8e78e0e911f46041fe81e3042e45b40c781a7038e0f5c1a78393026e12840128153162908ee02a805900ae05dc3ef831f06aa01cc029823b1c263dc483b8fe520ba090c1a785c107260e3c0d984a1094a0f6c84686ed0bba1a645c3423b80b2015c02a817704761c9a3edc5110a0a2df2338c5330a4a19c2393c88f02c21d9439387db0a6610ca447d1cb14691c96029888f14523f1c841906908ee0e4c151848d235508ee029805900ae01540bb87df0e4a11640f480db1ede3dac1e1823b1ee61c8c7ba472580aa015c3ef8725158529068e9875e8e4b136426a831f00ae016402a8053034e28dc0b0875f0ec61d9439687250e4e1fec3c987db0a922dfc5208439175b187c12247df84921f7c1258ac115d30584282852914892b8e8e183da94af10cc529d1c50ec9291e0b08a45a3821d7a335c66b08a2475a521d14d0fb5290618f874501b6007c01081e90486290429e839302863f8a520c6b50dd61bb419f865d05c6095c14e4a3385363dda391c6a105791c5e2f7862c85371a542d2919a851f03ac03a807700ae016402a807300a60a6c147831506260c2c18b8309014e1c8c53b8a15148202b451681e3048e45ac38b91dd14aa05140bc80af14f211441b28fbd022229ea50cc2331e951c8e0568723175a15043eac6b5036a16ec2df86ec8e471c8c8ed91d9069a1f54507cfe3108f17041c747d582d604ec1c68f6e8e47029c5748541015e05d43ea87228fb316fc0d947d5869a15040a787d903c6091c5708ae515c60da43ea91cb02d604d41ee80a500491f661a6814f16862d2c5a283690faa472c0b5813507ba00940f480a48e471f540b58f89069e1c8a3eac14f046605c2391c16b02761cec7c4428f815a0c541898317061205cc1478a53144e290c50882fd02ee09340578a4b0e2e0d0c52286f706ca293c2608a46851f02b40b980a7015e0c543ef830b062e0c2438b87d50d6a1c8c17e81e323020a3c50c916b0686295c37986f715222a3c151864b20c90a3e2cd834d061218242038e1120ee0b8c2e0857d20ba18f4147908c8e4705dc18a87df06120adc5188a35145e283c1b3836506d2477451981450fb20bec1a185250e451f6651481a30222075c1e48fbc8e47141437986f70a9228ec51c87fd0c921c8c42386348fab05dc3ef82c1056e1f6451e8a930faa0bf48c085fb234a467238bd06b069e1c5a8ecd1db23ba05ac8ec51dd9fca0ef47f151db9eda05ac7f051d99ee20ef47b74717a0d63f8482c85c1051e0e4c252907485370c54189830b01d601d403b805500a60d5438b829b015a029c057817514ee28545208a2d14f21144123866b23af3dc41f280daa3ab078c123824485371c5c14d830b01d6016402a91cb1921474e42a87fa95d32d4c1238ae8a3a3045c08e80248e2f05dc38b51cf869e15f2451c1e304891c5e029805500b201d4075829b015a0c5418980a7015e05cc38b91cb14951c5e18a831306160c5c18482c1056e1f7c3ea86b523962a2c4518a1f146a0bf40f191810ce245ac37b87171c06417482d85c107fa0e4c29e8b14a39b146424147d58fbe1f6451e8a930a4a141417e843323021f542fd919d0e5a211436151cb8a4a141421991c10fa946f61a78392a34b136426a82c1056e46f28bfd1bb0a912c560f1918105c6102c27d81058c7e041413147df8492092c5074795869e1cee2e083928e5717040da4717862a)) (q (ReplayFast.packedGroup 6 0x1d403b807300a61cac0d98243047208fc3a381d702d60d3c1c987df091a1284252849b07191bb638d87e909990e367098e1109f6189c847855520ba4214350838d05921bb4354870a8ddb013c2cf832d02ee0d0c1598ae90f360df438f846f0fd613321c6c59f1c22384c1718f430bf219042be429b851e03ac03b8724851f291c14d85c100a606cc0e181cb046a0a3c1c6807500ee01540a280530e522d6458a428f8b820d3c0298393094a0a6c1c685c100a628bc395807500ee0154029828f0365189e35a86ec851f0514147438d846628ca14dc05500a60a6c6c18d810c4e0e347b6462780aa0a6c2e08077069e014c51783931ee612342528f770d2a05143f18f3a853717041a7823b00ea01dc02a805302d628cc3ef8f750e520e4c12183bd0942129424d829b20ea41cc70584fb145e41bc34a85a902d6189c82c476785661c9e19681788c4f154c0bc832d0b9a0acc40a840b904e1e6214dc0530b820d3c1c98a33048605ac25284a1091a014c517807500ee01540a287670aa6102c14d90631f82425434b87e288173efc82f883521210a6e205829b07d6115a205d0670e4e3f1211dc0eb00ea01dc02b805900aa014c00480010476102c3138ffd1e9a3fe47f18233036a06b42b485710b4216fc2da81c3200a3ffc7ec8ff10b0e1a5c2e588130e2a1db40c381f103f23e04800462780ae01540298627100f3f94447872a8c4f015c02a80530b821cac4038a191fc1102e075807500ee016402a80530816189c7c89077046606d40d685bb0b6a070c0a290e521c240fc8528ae11f993e561a6804f00493d3e1a683c90b2e3d3c1bd8f8f88c213ea313c40b047601d403b805900aa014c00480010c4e06d40d685690ae216842df85b514663e247b78f991f26070c7af8f7d0b0e1a5c2e588130e2a1db40c381f103f23e547c0c4070c2d189e205823b00b201547c08f891ede088c02a8059046a3e5c03a807700b2015402981451e7e3df47d381b30ad215c42df85b51f323e4c34c86271f2a101c30b820d1f1d3e9e03a807700b201540e581c31f263e3e7af8ae184de2b827c0c2330486088c7c04f8d880e17e2570c0090002168c350858715c13e0602c840b028a08ec835834d20fa05ac03a807700a6036c3ef8013003e050c7c083c90b2e3d3c8a3837a9f03016482d8e0f1c1a41e43508f811ef6153425190810c4e41ec20384569ef73dec27d4f81869a127423090810c4e41ec2cd840706f93dee2a9840508ad102e029840b0e550e361de834f0e520e342b485710942126c7a784fb07f60fa400983789e9f154c20284529b2b0efc4234b15877a3e2a205c0530b8206cc11d80eb00ea01dc02a8073001200040a2840b1b2a3dc47a08f7f046a072c0e18f9f1f3a3d8435085a31629365602985c1046641b47de8d95210a1d1e1df8728800f001c00087469b2b08cc121908920ba05ac02985c10366088c2e181d70b3e013c6ca4f43809e167c207821306fa068c2898f3d85f605e26cac6a11c22384c1a7805307261f7c24684a1094a126c84684fb0c4e421c207837d08de133484587eb04e6160c31c86591b271c7c418440b80a617040d9823b00ea01dc02a840b0466072c6c988071f15364e02985c1036601dc03a823b0816070c1198235028a01545ac4b879b2a364c27d4b59869e014c00480010e520e4c1de84a51e7a3e347bd8f5d1f1e16a43508b158b0e09bc570c5cb0312208e56188128817014c2e0805508163db4403c3bd0e5119ae2cf804f06f1102e02985c104460d3c02a816b04863dd451787df0e520e4c1de84a1094a126c705905920e641bc83a84fb0d42154c31390710816115a313c5a9001600242c085eb0b96204438888071046159c3348626857b1fe43df423b847601d403b805700b2014c3358ae11fc606d40d685bf0b7616d40e1900520063ffc7ec82bd1fe12b8611d8a468cd705145238a330cd51f8e23b87e28e8f044c3a384cc9587210c3b642bd8d2e0af2335c07500ee016402a80531e7e3df40da84770b7616d47cb866b1f25291e029872a946705ac06f4a2f8786211e2d987288ee703f417142bd8b4616140048001057a172c0588819030e1c863908772814b054c052472788ee19aa118c231045a0b8a335c00b000216142d186a1108d08ee3358727047605d422b472781d601dc02c80550e4a1c9c51782331f2128be0298670942f1614423c5cb23320d82393c35500e6014c39383da906b11dc34c87e3815e46aa392c35500ae016403980530016000483b8fe5069e05142e08fbd20ba1ca41c981b308ee0f6c24684a5038e423481086990b261c8e26691a706c108ee335823b0e46015402b84570aae08cc7ab4723847619ac0a2845506aa01cc02987230e4e0f5a391c35500e6014c1e187e3046612941aa807500ee01540398053162a0a3e05782350e460a3c7c0919b1e851c8e14d8fa70e463e1211dc66b00ea01dc02b805900aa014c11d84530e5a155c2a9854d028a420c029834f071a1ca42d98766847708ec02b872502f2155c7f7473b904e1fa2392c059028a1c942ab85530a9a420c03a807700aa014c1a783c30e761d9e24684a5093602bc0298f750ece3f1c27d8a330fbf028c06d475f906a1d7a3b3cfbf20be424423b8699235519ae1aa80eb00ae016402a807300a619ac3ef8767111e) (q (ReplayFast.packedGroup 6 0x19546c987bea3f301641a3849123f20e0a8fdc09b01b90816022809d040a02f28fcc7c30f8e2104413872f0e9e01f40018130810b007c06240838bde185a000c083000202128fbc3bf0bbd47d62f786309f2f45c43b04ded83d60b8a339cf970f7104ce26684cf026613fc294830f1bda413431c86750ce616a41c951f3805e475a8f6d1ed208d47c6825842f1ec147be0e585e0a3db16d47be81b2a3d70d1c2d6848f070547a6026814ca0a31a8c82847cb8f96018c76647cb8f96479e0df90308f970eec03891e7207e169c1a3805301021cdc3d387cb070601b42488fdaa3cf40fc0158fb50b4e0d1c02990310d42425440888410f860e0c24881451fb5479604087370f4e20642e451e389d610528f0c011003216048248585042240e420980c0a3bf16042e551dd9ede20428edc42f2095476601581451f69475e1a2858f08ea0d827bec1cb204112be1a783c11ef912b625684e9095d19c60388670a3a7118425551cf82963ed28e1c47706c1470602b8131000602028dac0451fd146ae01680291e2546961a38383025e452c3e3519d8b5a12541c1519ba12a01648b1c8170102457e3fc8734a29b16f403283909e9b05ec7a6438b869e0e2a8a5c8270e9d0a2e035838e850f0a2c1648286a1f344d40b2475580e21d52872c13b0a7e12aa862d0c517ea0bdc59050c585da0b9c1748b2a9423011c0cd461d819a033c50846198c3a15ac30c50b38d5e14340588b150bfe0804426c84d0f0320a43c050af8c96193c64350958b4e172a848c59f0345422623e84faa0fb026c05e5073a0e641f483990aea0ff166c209861ca0fb1a7c87b507b84521ac48a550758b364652798c6a10d3e3cc20c3c17b006607e40c350738d421a6c858507181360362837c09b01811a3627682e28d131a242b9868ca0c716fc0da4833863e20ca802c0dd03ca026c10f5003869a144c28a837c8f4b0b143da87a4a0030a647fcc8590f2720fc3c94feb8b6e1b743434fe9813602fa7e6c153017d3f1e23186409057210c4154fc58136036a7e0c1e500493efe34d86a1218920be3b78827105d3e9e2dd857c9e93017c7a44f9f9f3e26cc32489ac9f3f192c32789f69f3301fc3b6c76d1f2f210c3984f8d80fe1f0c420872e911f006c447439f87720e7c69c4f819c8a09bc6d94f7d80860dea7bdc5af0bc13dd60bd91b303150d7e1a2835e9edf21043e14f6d89ce13e420b4f5582f6061a35fc6af05e61afa7a9c5af0bbd3d461a2858507560d7a7a7c63103c60b8a7a6c26f0b0e00dc0c44f4b8b0a0ebc2e54f4983c6028406c4f4387be14041fb4f41827614fc0b840c78a820ca437540c38186004c0634f3f889a03c279dc51906ca105a5acc31901a2059a1c6c30d07192c5617b85ff0d852ba617685030a462b862a48add866a291e40088030f61285e37c82ff106b145c367483383c6092412248078d66146c36947e386461baa3edc47902b11b4628e86d08d9f1acc367474b809a0dda396c01f003614fc06d47158e621c4e00787150e251c8e2fa83e8851f01bc147471f8d6a19dc37484e90c810e4e2a486db0567214c3fd400b80160004391428f869e12942de839284770c9c31340e18b2e0dd203bc599038e178a03ac587030d002602b805900aa014c070828f1e9a3f8c11987671ffe01d480186331fe2002434b80768013038402b828f00b2014c7f180551e9a08cc3b38fff00ea400c2dd81b10c6600242d28077a00a1b74803407581c2015c147805900a63f8c02a8f4d04661d9c7ff80750d423fc203ac0e100ae0a3c02c80531fc601547a682330ece3ffc2d18009200e0d04129400981c2015c147805900a63f8c02a8f4d04661d9c7ff823b00ea01dc004800103863f641598ff0851f0384075805700aa014c147880689471c7c3a5428f851e038402b805500a6128c3958233046a3d4a251c28f01c2015c02a80531e8e3fa4121872a851f014c395828f01c2015c02a80530466128c2e081b303963d443508f4889470a3c11980e10b8201d403b805700aa014c51787291ea20ef42d18f4b106a11d47aa428f81c2015c02c80530e5a28bc1de8fe71fc21f6c070805700ee01d47f385a3106a11d47f540e181d6016402a8053051e128c7c8907702d603823cbc54302f1128e147805900aa014c2518f6f0f2e3e5c11a87998b7606d238dc5b503650ace2c385cb1026205438a871b0eda1e640c382b303e20cb41284797851e016402a84a31ede08ec03a805900aa051479f8f7d1f4e2b6a3b3c5b5039606c2251c4a300a605ac388c0db003e050a251c05302d60384251828f00b2416c34f907e8947014c0b584a301c308cc07044a3891a0a3c11d807500ee01640a28fbb0fc641ac5198239048601647078e0d02d6014c06d87df0026128c1e48f4f0a9a1162251c05920fa416c7dd805320f22b8480f84a315ba06cc2df86a88947167c83e90790b46416c7078e0d091a069c50b8f7b0a9a128c84087670f2e1e64388871b1066205450cc6750aba172a50bc34d08ce11842be8f8d06f9223e00f80da906b002c0008a168e8f146420d4725948a058a1c6c2ed06690a6e14d90af0d2a42ca14dc6a10d3243e2147c29b051e1704075807500ee0154029872b036608cc11a81cb03863dfc7cf8f9d1ec205145708f4085370a3c075829b20da01547b885c10476) (ReplayFast.packedGroup 6 0x6260bd818886b70d141ad435d868a0d721b1c34506c5200614f917687070d1c1c146d78d621b5a36cc6b10db11fe6123918e8fef1abc8cb46c18d5e1b02361c6af0d851b6e35886da8f6b0ebc82747698f6a1da23aec7b50eb91e8640187a08f4f200c40047198f4e1c6239bc7a70e6d1c763fc871c8fd71fe43f547c98ff21f223e8c8290fa11d0e41487428f1b20fc3c6479f90921e7a3bcc8490ef11f3e42487ce8f4721543d1478f90aa1e3a3fac82710711dde41b87768e73210c39c470f90821c3a2b3c80f0acd1fce40685668fe3202c2b344dd8fee13723f7c7f309b91e8e3f784dc8f431fd426e479f8fe21372162c7a305891dee3d082c48ef31e7c16241e18ef207823bbc77703c11c663bd81e0801f1c64007470f8e1e003a38ec71d001d412e1a7914c9f8f0e948ff428b869e0a2a2c6c6b71f8d061e2c681869e83053c7a0472386a21c8a368c6b30da12d662998b589e9b06ec7a6474b869a1d2a3f1c6b50fc503861a680e080ef16d403b410782a2041a320c6b70c811b9635a86e48dd31ad437446eb8d6a1baa1f4c35107d10dde1a6837686fb0d341be45f98d7217e2366c6b30d991b2e35986ca87230d3c1c8446d86a611b20b8c14f02e11b4e35986d28c6b0be431a4379869a0de21bac34d06e91f6603687d8a07f16f48ed476780d21d9a063c6b5018d1cae038872a8cd70d3433550398a3a45ea810c40906f13f6e1218632826711842534003800605240994f61826a00923e5c1c901210ac61d787ca82673f6c099805d207e000c02d8f610b824084110c063039208cc0d841338006018c15881330b820e3a10dc21b05960882818c3c10e511ee68eb91a709a11cd61d787348267000c15880650b821ca481082b1000640c41e090390266161415885c1000601940e481b1046a412c2d186a10b8a204c42187b9209e473a8b1c0650e51413e01c8734a09316e43944fb58b3648323adc75b058a200c3d142b18006052c1584ecd87ca106a50cc01301b91f0e29e823a856340fc09990310d420e8c7da85a7068e28647ed849107061f0c42087e5056128660a480028fd316dc2f7857c8f9700e47a591990e691d4640b85c4800704cc76691e71d9a04cc1dd80028e9b01c43944735868a16148e14697805e0202001d0211d9a40c450c800300a601547b085c1046606d2001d049028a40c450c8071026640c43508a191d9a3f6c34b904f0b7a408400187cb0b46412c11a81b4800728640998ecd1fb61a5c82785bd0d421d4424690211022205440b8841104e1fe43a687e90e6a133c040854300061d540da812f049641360af8178a09340c476681330d421d442468fb524621cdc3d387ed05630ac48264a199d9a04cc3508751091a170c81f83d9068e169c02c838314321f243e190390ff2210440b872f0b96477c040857f209248348d55089a2e60cba5d7c3472449286601791631e9520f610882548d2f124c34b4751a4121d4240cc0ff09f511fe23f90888f9704cc2e5858320991d46766903102661a8481f80590ea23f6c8ec81330b4e1cdc3d388190b991d4681f81330b860f6481084910f9628645d746978d2e0a443a885a510790d861a283608f97088c09985a7068e3b3402c83830f86210439780010102000c8d591a50f96057c0659226a3e316dc8fa51e181ca01fa8e0c06d20c52866119823523e11f2e810813323c21f2a41ec819107a28623a8c7a70e6e1d448e052338b061a6c84a5231805602028ecd1d9010148be03591bca42717bc36e862ca41301c43ca51f78b2e178a8f6c49f24110e3e1a7838ea3b70d3c03784a50721411e28c8484871f0e541c74133a08e476c2d9834f02660e54038838e8727149c1c951dba07e47b48fb8ecd00be3d8482392130b5e476a909d1f71d9a40fc0998395208e0e5c81c90210b2e47e60ea85e2a3ef40fc1d28132903b210c40e51eda07e04cc1ca9047074a0e5c766903900864084828c1d501213df62cb8f13839a178a39ec8410e7937be00f80e28f3b21543ce82c48e9f1d3c4138732826747b40388132987316cc8fb4133a3da04cc823483b88ee00e4089422f845e0b8a158c479099904ce0318132841f1654041413380da04ca102c5770c6104ce7669031207e014c008801b003237bc7ed8c391efa41440a683d30922165c03492131ec21a4407290211e26081405e80bf041e08441b28401024609948fc904f23fe0a443e487c30f8e1fe442088270f3620ec3f2874f02660ac28fcc5b5003a0a0c0d7863d046a17e42be5051a07e3df47ed8ecd206247e48279051242716d49094c39a0623df481f8fdb09221794828904f095a0a4461c51f9852247e2245c34f0b660f1c1c74487890e1384245522d85fa085a1bdc34d06f548ae2b58630a45313c427584a6a44f41c47b0522589220e0a911c8410e9948860db8754a43f0114091520d869a01249064d938f92364c33a521d8b6a178290dc7b908ee210c3f384d0a43317ac301521781f204c23b3c2330ecd48562ba8024a42717842f2859707a548460b58fc4a41f1ee44218731010148362098378a417104420084faa3ef165c8fb5209893213ea903c045017d481642187b923ad480e31692018cee15f28ffc05923d547f61df85e2a3f316b48fc4809908620242b34d938ff220ea3dfc5b10bc11956017847523ae)))) (q (q (ReplayFast.packedGroup 6 0x287fc749231e3be42148f350052493c0405011809e0dea7eac72f1d533dbc5d74749a42e442c8c783bb1df110a690b910b231e3be41dd84288a0f1d240c44429a126463c77c842900aa3e94029823323f510a690b910b085241542c385072226168c927918f23ca3be2214c507249e463c77c84291f4a01540408ea9212510a60238507085243c41a7924f231e3be404d806b004a03dc7e2815f21fe020439792231faa123409f812f202143fe8c78ef900ae404409f87949fab01ac3ca4ea9808e457c40b8ea88a0f10a4878918f1df200bc86e802d20aa167c22f90ff2226109c7d2809b00d60374119909288bf0ef4283442988520124023804521ba41547ea924f231e3be402c845f22be48c222fd217221616149278771249a42fa214d1130852117a754d113242e442c2d1924f0416070c0cf857f217e172c34e911488bf10bc7d2442d8b0a117a214d18f1df210a4016905520fa082c8494429813610a486e925d21fe102405f4429a31e3be402c924f241e485c8858585231e3be402c80a72226168c9278ea901021cbc7b78383085210b4211845ea42f485c84948398b2e0f24283c0491071117e1b0835f0a0e117c1fc92758fa21fba939c1c70e35495e2cb9256a4e312348de4d9580e23652934c27124d149be8af807aa4db01bc423526b8b260d7a92dc5b324b549a62c88188a4cf165c2da9262a4cb1cdc04052638792178a930c11f0509497e1f185f8a42f072c88987671f4a10bc90b47498e92044a92ec4232225496e1e1828aa49f493c88952598b66178a92ad18f074a3be2928c06d0e35493e8c78ef9249e43c492a8fa524a201c42138a2f21fd495e1df8378a4ab01ac0db90930466494e2e081b0a49f463c77c842f1f4a493c928d10b037e42fa927c7672125493601c826f0311208e01d83990312208c84a524b89be12aa924c5690e51491e1809180a48b047c8a35243826e041a920c1d3247f018c38d523d8b32067a91dc03b0b2648e413787c10e42062291cc47706c1463e8c79092a46f12441ce8382a44f167c0d052178eaa43c28c7c5452226463c7d29227242d48d602183cb012148ce2cf819ea44f07243aa52258416067a245c0650915486e5d784910ddb1bb43e35217885e43c2906c065108d47fe03283c701211d263a4876ea3df010c1e68090a31f0724810c05f046606b27bec20b01793da635090be9ecb155c22c441fa12608dc8fd44198832138c20f4f5f93fa280425989f48f33090c3cc4f5b848640827a2d18f10a93ce6409866f08823d4204cc0631efa02643ca8f5e81333df404c8395011e47bc7b285ab02923d1402e8491175e1f1c8a5806302963ce47ad9217052206cc2df8f68a3df023c03191e78b7606ca5d7c05d175d476e3c0877aa3b31244820c1491fad3df67be9040a08716fc0d85041a086410480f517783d615f2859d1990ab5410e03180030392413c3ca9042a083018c3ca503b8bee02740f7502fa33217127ecc5af1f6716542f04f7d884a000a7b3c73b0f8d3c468f5848f1e213d8e8c6868e9ebb145c3654f438b021712788c7c70e76133a77fc5b9237935f63d18752994b486c3da490f8a26120a486c5150829046608c81069213160c34e85ca90ab00d48bb48278b1e0d823e2c49320510e46021828d8b2e0de204cc099007a151c828828d013200f40a4806307223d147b18f5f0b4e124402e83831ede20440488f5b036e173e350855a8723018c8288099007a000c04881c907210a3600188550519151e0e6806301210e46212901e813302640a48003051a0e4477f8f5d1e8a0fc48288f5f092232940a58f3908ee158c65743918006026414681490a8e470c0a5839100b6000c21290371e223ecc1a28035012a0fc407c847706ba1edc3878909121a158e28c848309e2105a2a3c00301320a340a490510722016c0a58425206e41047888fb3205e0d1401a91770b0a1a8404a80f90f6e19bc38788130ac617122a2c1c900c6413a1c8c4251fb10a367a18065072240ea04cc1490b9e3bfc42a800301323d8c2cb91c31ebe42cc4138f5881333d146be90511ebe0d1c02e84910b4e243c1c187c50f8e452c39d8f670a8a151c0a58f391eb603e401892170d4204bc389828d099a02640b384710ed213727b3c4cf0d363d9a2e7c5cf2386000c82185af1ef9173e0a5905110aa010c0a48003084a3f648208f11205e3ecc02d80e7012a1a8407c803100c621b443580910e1e06dc408855b8b9e156c2e6505180ca283a42ac00310aa41448e1839d1ebd470e0328390a0a34144032808710aa165c8e191cf8b5e178a8e1d0430005414682888550722000c1ce901ea33b15040b85043884a109c821505190aa010c8284855800646740328854a3570f9405251a59bd237ac27d519d8006283c42a519b8b2a178a8cbc70f0f6d463e8cc917aa0770ed41d4903aa2f716142e4517787e23d428a6c59b06f1448e2d785e50bc61bd48c550b3884a108c7b2504f846a40862dd81b09e870ea41ce9036962b1d240074855876a0e7482043918b660e423edc5050fb521262df86868cab0ec432a4843874e466a420c2f5224520fe17b90b290730d34810483780d21f2a414c3a32465209e2d791f8901f16548f7480d868e467203ac17b00e9202e3578b14900710fc7a146c58d5e1b120c5c17b0315) (ReplayFast.packedGroup 6 0x47cc7104b63885e36022b3cabd0b2a159c1e785b51e25159e0418e09007e368423b84f509ce120c6af8e111eda0fc40e68af481c31c842b34083957a357c16f82cd009e010c10b8ddd1a56485c070859506d20f241df8e111c1a108c0418e1c81c3010c695804d009e377427384f516c6101c24280e096c7009c70880eb076e00043988ac31c4249a47014abda62638646af8abd1c12010c695927b072a0e941dd8b62a4f7010c695804f1bba009c90b927b030d485e0dc8e02957b357c70c9313004e13e427384f506aa162c1fa841d157a07e46ee8041009634ac6d084830762485c23b87c119461cdc05691e500fa06dc02c8e0d0f2a0e140d94b63a642385255ec4e709f20d5420e8d5f1c320fd498982cd05be087455e804b1b420d5427384f516c52af627384f906aa10746af8e1907ea4c4c01382cd05be087498c8d2b1bba0fd42c58e030372061c55e877103ae0af41af839507364c864238e0ca633377401f8da1263209bc7015319859a0b6c98c531f80ae01ea98ec39500014c661408b2496c7120c23b8b62a4df49bc3b85317a62e013c0218d26a62f34cc0208de4a6270b3416f821d09f2054427381531c32357c98b93132632107298dc0d11b014c4e6ee81f902a2054c98983f51c124c661a68024a62f357c70c82cd05be087427c815109ce054c7ca8025083a38241fa88c3015a21ca98ac30f06654c4e0a8815311860092988c51b23d70c0c36746ed891e1bb48f5530f816a056a986c11f02994c2e25f84c113c54c264f993078982280a982c353069e12a2981c59b09011eb6185829506661e4c3d653018d7217d427d41218242121a0a0c13f0282009297fc5270d6214143cf52fd88c2120a97dc1e904894be61a68351082941ee0ed80cf20f54bde1ed83d30b6646f283dc31b0c4a41ea97ac50525dd495618b9254a5e7111c29292f18a0a4bbc15cd1c70a91080e27884eb095507fe10182b903fd4bbe17a80ad02b50c8619083290e154bb68688ef307364382975c5f107d14b0e17492c2a5d30c9c973c67d25cb14f43744c3d987a2ffc1538be2987b0ab414f8c3ca5c714e437a92e1864e1baa198c33125bf44ac36c52dd8f0a089a96dc5bf035d4b6628187f6907f076c41f52d788d2041a96ac2ff225d4b4e03481aca5a30c7429a86daa59f14f43f152cd8b3a067a965c10905094b2631e8dee975b03245d652c784b20a8c13c52558a4e4952962c3170db14b0e0ed82009017143440542998ca60a621fcc3df07f14b0629c8626a57f0c44951c52d25454af618886d8a577214494052b985e6194c36052b78b6a177a95ac59b06f549e629a9278a5670cc48ac86c2a5631214957c4f108354ab618292ab8df620d27fccff90db1464e08f848485330bcc8c986c082d30c54297812d0cca05a414c92a98f261d8a953c5bb035d4a962328106a547197c36c52a1842e16740d0529f85f24a7628885fb0d854a6e0c68282a5331184254529780d2009294ac6490c962fe2529ca53086d3d8e2db8f62909b21340fe5293863a44dc36c52918b7a0e2a947c0a70302085a946c6250db5464e8c9827a94871b6c5218436a5170b6410c528988c21202943c2d304314a1628486490d814a0e2989278a503192431a5183a3061b0293fc7a110b949f633686d8a4f30c5c92ac6610db1493e8e183f682bb04440ae51fda316473a8e1c7d10eb146a62de9162a31f0fa427d514d842e442e0f38612a1e31204026914ca17f15dc3095093816a28da79fd1c5086502c605880cb02ce3cfc82ac7430ec93da623b803923520d8279ac5991df301040cf474d878e470a214c59723f9107e01d92692366475a1c7d0bf0852107c1c78f35249e463c77c9093010110a6214874d1ed248c492a90f081f7019c07d40ff81fe00927b4c3951e6a493c8c78ef91ed202041c7c38f24f2463c82a8ef89ed30e3c93c918f1df23da482ac02d20a93da685f838f24f23da482ac1c720a93da63988ac3249e3da2849c73115863da279ac4290e9a463c77c805921e2090c3954def81fa098a3ccc0690f311d260b580671bde050a1c7c38f083f415493c81c321250e3e3a6806922160e3c878841f1e6a463c77c924f074e00b485f91e50b0e493c3a4441f8e9a107c214438f8e9a10a4035838f1e6a026c87fc24301b90e3e21485b90e9a01ac1c7918f1df200b492790ff24f71dc48af91e4a1ff463c77c802d249e43fa8f2d1e5010149e63a68f5b085149de3c38228a4bb14e4374523180d64122907c02f241e475a339c02b246219cc39a482788f6209a927c74d085206dc7adc0691eb508162b98204a42f00ac1d89238a3f71ea419a50118b3e40428f0c76d031144560e381a0a22701241bb474d8e9a424a86ec59f009e0df2391c09f0e453e963d583328e9b3e943a645f78bee07ba7d2c429046a16ec0db81ae8e9b10a411a85bb0e9a442c0e581ae8e9b10a42dd8fa5231e3be488990dd072a0e9c3a690f0a1bb463c77c80550b9a3cd486e9055005a020286ed18f1df2070c1058047033e167c34b90dca22710a411a85bb222641540e181aea227463c77c802d0e622b0c87fd0bf1ed349a488a4749a2be205c8c78ef9074e1a8484a45cd805201548f044298852457c40b87492226485c88585a3249e3da42e644298e9210a479a924f231e3be487f91e58012)) (q (ReplayFast.packedGroup 6 0xbc1d6805301021cbc7b7803300da373c0388e7109de13d42488baf0952169c57781cb1d210eb61d683b11a8521be2cc81d10bc50eb60198065072e39c2019c3ad1d2200cc72c83af23de35bc1d68e910066396443787451b2202542c28035068a139c27c841d05be0b345ab8d4301ca2764435821f0096065c6d889a90222042c1b08055232d2d5e43780331cb2139c27c91ef083a35bc16f82cd09ea00fc02084831b62087c23b8ca3016a2d5a437c745006639641d68e9102a2054c6c8886f073239c41a7802490df00cc72c91ef157a35bc0a8815310de03946a18091036e073c0a58e3b1bea48ec6d8403382a2054c1a6802523de35bc0a981511f2a37d41d68e91008601346a18db1037a49941b887451b220eec02a80e5012a00cc0bd85cd10da276c398810d0e2549960218d4305be47bc166815302a23e5410f8d6f075a3a443a28d9101ca0eec4ec51ef875a3a4406c8e85269a39649328027007a011c0228d431bea36c40de873501b23a149a68e590f821c848f78e3aa4cb49949a8ce7124d70d3c7be5265875a3a4406c8e85269a39642c281531c324d449a983eb24ca02f40f8820b1bea00ec93587c10e423d540db81bd1b1e350a932d35101b23a149a68e590b0a009c01e804706be350c6fa87c100b206f49325353a6a20364742934d1cb2054c05f803d008e01146a18df51b6201640de8672a69b01249a6535181b23a141d383991a86396401e934d88123f327ccc2df059a054c05f80c3008e086274fc7451b210eb606c8e85145e0eb47388d431d3e3e6441c8e59073600bc22a83eb1c32036474288391cb206dc0e88df51c7649ac8d991ee9f333a7c0e58abc9d3f03647428a2f1ce2054c0a7934d1f3239642cb92630b5e3a7c21780db1b213e6606c8e8509f2139c1aa8f98a69b036474283ad1a8628bc73884e709ea20e472c839b0e8a36442178e9f0b5e178c2cc8ea31bea120423a8e3b03722bb28f7c59302a63d5492681f11b62011405e43ad89f2139c1d68d8f23de3e6620e84549b1f00f404843ad85be0b340a981d303aa020c10c803d017903666c78d6f075a01241a680d91efb05440a980710049036673880d9084a36421d6c43d09ce13e420a8e5901b236447be8df51b1e35bc9a58fcd03e200f46a180e9075a01547cc81b91c753e662c9803b1f323d5206cc153029e38649a6806b01b14d3670c814f269a4d3e11b80dea69b39c42118e9ea69713e42738153018602f402484149efb363c6b7804702a63df470c5349837e00026c7c0a71b1e36440a9814f00d22af406cc23301b1038e11980e29b1f363c6a180a700c62af42a293489b1f029c6c7808300e24d2a6c7d3491c7600a41db8d8f036e070c2e68df50e622b0c9348ea29b1f08d46c7934b884a39c29a4c4271d3d4d1e1ca807ca68b14d40b340e382a6053c03480e2a687144417c86c2a68338442118e0ca56738541d38e0c9b1f01c49294d8b8a221b0a6b4c7810f5d355628892b29a3f355468f80e501ce34ea68fcd1f01d235a26aacd231aaa03ac6c74b8789f213bc27384f51b1e2e1c2118d8aa637053c0bc4979a63625e258acb1502254cfe33e84a6a67b020c6af80691b0203940318d2aa677033c5244e6da6760ebc736533b9c9a0e8c72a4e6d872e39b245fc59b00860f2c45f5339869e13bc27384f5029605242418da5095236fc7168e3108ee4cde2488930a66b03346aa5333878248c2998c15102a60d340218024a65f1bbc36749d993b202d44c3532d874a0ec4726532b805a00a46ad4f8d80b23e347e353298b6e484a8f2c02923c94c8e02c8382a63317bc7d340839abe020c70a8e030d424c8c6958029037e0eec8f2873122be19bc561881726320d341a78e091c1a169c7a55319a63238248eb8e20a63305440a9931900494c8e0418e151c062af499193290d4205440a98025069a0d3c7048e0d0b0a052c0a48da11b7612447b453298086010401f8e091bba36840dd923aa6470ebc9918395075e0ed4993ce091c224c962cd88bea647010c70453218b0a161c704804f1bb94c66027804d1bba3d346d0491982a2054c2bd8024917f101c1bc40839abe13e40a884e702a6020c012834d1c1222fc708841707e20d3470484e709ea38842408475123522fe6af815302a2020c012834d1c1200d41a78e0d0af22af42ca82df059a0e5c48c82171bba185c2c983eb06be1f0439b88bf1a564c4c70148bf82a2054c1e788bf015a21ba989c059242b06e40404919923201da657c1c70bc124661a78e0d079e34ac02c834d1c120e5c01a8153029e49ec03e80e501b6360232ac3950bc5159e0a881532429020e55e80170ace06dc041859505b613d42da85e30bc20f0c70687450bd217bc316857d0c6f19dc32045e99b0210bc70e4083810638246578d2b0762159c0db8027002e2af42ca8d5f1c223db41f885b50bd217bc7ec857d0c261a4431b86bb1c42163c32a45e99c120d142ca84e705b613d470e85e11c521a8c71084810c8238942c7847523ae18e42be85a912321edc2f4914e995f2af40418567036e3824020803f1b420b3416f82171abe139c27a8477090632bc7088f6d07e24c6405689e8995f165427784f5079e178c2d985b11c1a38942538397091e32ba93dc3b124f5159e0418e090ace34ac1d880271abe479493dc7310cde) (q (ReplayFast.packedGroup 6 0x34e6dd880d1c49014e4ec8e0d01a6020c029933d01c638541d3806d0bd200a403f872f1ede3604041806d0002167400e82db09ea10bc3898dd10bde16ec7d3862d1bb21b7432047138b4e2eba2f4c5a7074e35647ea93491ac904a62c2835e81a7276404192b31c1a17a4111806d034a38541a3933d0106014c071932b00fe1cbc39e8f6f0b4e0e0c3898d7b1ab636dc04a80d3025204b445a870e8e274cf4041805301c601fc3978f6f0b4e0e0c1a3873d0e6205ec6c08d5f1b760254389812901a517a6041895f035227642f491f5000117a62f48e0c92bf4cf4071814f12f2257a691c3bd26492e1e70a83b31c112d5e2dc863093b301c4041483ba2fe1b0a071c00101c620ec46c818b1a55236670a81bf1c0520ee0db859510761734041801d11b216c44ec85ef24063f624ecce1d036e20ec2e6808300e238340348b6291b316d40db859510761734041801d05be0b5416d84f500d206bc12285ef0c8215f22e6c0470b9920ee0c58d2b242e3772071c001107623642da81b7035e08d40d9801100662d5c27784f50eaa038c27c84e713b206e46bd842f23492d5e6fc81b91c7d2766718842f1b0923660db85b50316038c6918755035e34dc11a842f1a8d21e60278032907720ec000421184221034061483b8316276443c883b11b121e669788791a7d27660db859d00660834025819d059a0b6c142473582a61cd246cce37037a378241dc1bf107521e60dd81bf1a4d20ee69f81b91be11e562da919a8e6b084405e45cd8b3a08540cf418b8292052c0c5873502a213bc27a81530f2a20ec1e783cd078e12a4031802511b221e427a84e7090606dc6cd8dc308ee36ec16682db0b99236627a84e7090606dc16682db1b56393423b8e0d0b9b17344ec828104de236243cc4f509ce120c0a9815100c600940a78491126221e44508b570a8a1d9c0668b8696af368423b8e0893b317343b3809890771cd42a347958a8e36946df815109de139c27a8153079a0f1c2418e2d095238c423b8491126202240124735836e16542da808d0bc5062e4ec803d0082010c01381b703161e546df8da5002200f404185451c7e168c0218e2d004e1cd41d787b71ede2ebc3aa8e308f2b00440208073037636dc6ce93170b0a1a841d78f69091a12443ca8de883170b3416d82811b9636b471b8df11ada03e41378e550b2636b427384f5090620ec23b84a3135a1dc4056818a93b306dc0a882cd09ce0b6c27a815313b236b471b8e150b9a0a046f8826f00c64cc40128e55090611dc46c49d9836e27640a8815300c64cc40128083069e208c55ec3d1012127660db815102a617344ec81bb00c64cc499c802493b313e40a884ef09ce13d40a98db71b3a018c9988025090637941a7930508ee4cdc8d24823881a3f322e6c0410065141e2ca925881b305440a98579004900e62db863080670834966400181b23a1401980011bea00e46a183cf1d22141c0dd8e3a8a0f00cc06c8e850072350c1e28e71079e3a442e68e59000237d42c98395104619bc40985072129208e01980d91d0a00e46a183c51ce20f3c74885cd1cb200046fa859300760e540a88361247211bc6d8803f0246099471d86a1104500e601c8e710b9a39640008df5007600cc1ca89d9262638ea4ecc0330b9a39641ca87310cde47cc75140398b9a39640008df5007600cc1ca80d91d0a0f0c74881bd007202044ec8db1000237d406c8e8500660f0c74881bd0b9a39642c9803b072a0544398866f15860d841af818900ea11bc132921f016a35ba4ecc0011bea0364742803307863a440de85cd1cb20e54339803980a6015474f40018b9a3964019839501b23a1401c8011004e011c020804b157a350c6d889d91ce20f0c74887b516ae1f0439b807d000201540db9253046636425abc0390082350c008804716ae35ba4ecc0390082350c02c8011008e35bc0138033072a276403e8b5781ca3a7a4ecc0390066173472c804b1b62009c1ca87310cde209c75149b98d321bb201cc0391d2200cc06c8e85078639c41e78d43072a173472c8ea323e61edc7b78fc71d4e1f0439b87bd0e7611d402c802f1c761a7c04084cd036e12444ec40398b9a396401980d91d0a054427784e709ea054c4dc8d43078a39c4751848108ea00e40448147004a373c98293368073036474280331372350c751869b0b9a39641e28e710b4e16141ca8151059a0b6c0a98db1007248e415887b7036e3dbc5d78dcf00c200942b78285034127663ec8dce93734d442e680730b8600cc435c37f07ad173606c8e850b9a4d346b745cd81b23a1401983cb1a860f24748919701b23a1401983cb1a8617346fa815302a23e5401483bd1ce201641e48e910b4e0e54040872f1ede2ebc0368dce8b9b036474280330796350c01480d91d0a00cc1e58d4307923a440de8587077a39c442185078d4238ea214c59104ea141a1d6c5b3085100ce2e683ad1cb200cc06c8e8500e2018c7388d43074e3a442cb85b524c6072c70c45cd806601c4738834700da373c0348d9116ae350c4ec83ad1cb2014c06c8e85029e4d346b7802901ca173404a896b10d61cc4389812713712d5e031803293b300cc4ec919716ae3a428cbc1bf1c752d5e0db83ad1cb203649338e84875b386401983ad13b3018c6a143ad9c760eb40df81b91d2201dc6fa43ad8066) (ReplayFast.packedGroup 6 0x12c0cf535f86160cd29aec25f0e3d3e367c68aaaa6b71b0c7becf7d10a14d668ea87d88f8719f43e1535784ba00929aac54126a704e40b853498a824d229a8d15d04be15f29a4c14502e14d068ae825f2673253c2be53378a320d947a18480a6573a8c18a8753264f44e40b3532585ee14342ff86c3109e44946db5321a56609120f7c3e307ca07ba98fc6b5047613ec2de863b09321a2a98bc4e709f24d2c20d5177a2ee0b8a989c0cd14d94c3e023923ca59b011c83e5293861a4a4a965c30b20a94ae66e783d6a56701a40d95297819a3dc2949c30b1731228e19388a2a4fb097c171527b8196059a0b0c12d02c1331e5b18cc69d0b15b42b4868a85133a14144526795922d6450f526588823352931c06d0fa9496606780cd1495494e5ea8b59155949465b18af6a49b01241be52398c7615f291bc457211d48ce1ed83d100ca46f2912c0630359487e6af91f1018d485e05081eea4271eac8b8920d9d462de2901c0cd0a66059a8f9cd5f0072031a8f7c5410652189a8d9c23b233b18ac2be51978a5e3f521fcc44107f145fe0f3925ea2f70c2c8b751418212121a88ac0a71a4d42462978166a0f70c3c0b3505586663f663d5917116c53f5606691409f7f18a492f4f8d819a059a7bec7b306693d560f385f89ea3011c9124f45825a14bc0b24f4389e2105279cc3651e6b047c2434ea786160cd43d591711d4714449774e9f83c644c2748c365090d3a1616c821e9ce309f410f48098c8a2022736c10922b539a610d821f03c6094a72cc18103fd395612b82849c7f06340eb40b1863202c21c9c6b107250d861cc836092bf0eec4af4e3b874a4c4a339c3af0ce538de0e392509c630eac7a24ca5875e3292716c5a31e8518de2c886369c5314c483d4e1d80564c7a70cc53525253856180929a9c23165c9314e0980ba48da0f0c17d03c11c660be87188eef05f43bb4df985ea36da6d6c5351b59368618b8da09beb0c0c3664d2785f2349a413c065104d1e560e587949be3017c3a24de98a124ae26f2c3b123e537862cc9114901f16d4407480d80ba20326e8c6951f7d068e2ce81a29b9f013c9194dcb83a63cd21c8c3cd0721283e0388a0e9b87013c84847e986461f8c3f486e89b7f0c7489c88530a6a36b40b2865d024a12aa6dbc50f261d36c6287833322e64c3a6d6c31d0db136ae17c851122e24b2c0ac4da5860649826d0c52d24f93676174832e9b37142c9774d918a6a44e4429816505221b625b1c50f16c5361612f915c9b030a9419b4d6f9eb61f2a6b6c16720aa03ca58ac09500622c526b2c2b30db1357e2a083290dd1356e26f84e92325356616c82c9031a08626a3c24501364a5a6a1c30125160a0a697c2ed2509349e288815a9a3b19f43534b878c221b425b1c0af02b5277629986e90dca0c2430f8a5302cd210e33d92008f970ca48ce41cf80c61f2a019c041039e00ca0d1c047042a068a207c3ff081e13ea1b0c02f0b0a169c04088430e621cbc3378f6f06c212dc99149d982da0c9c06f41638a66295c0b14979805a161c4214085808a021490f495f8b0a47cc34d902e904f0f146c74823879a4832216c15102a610b239ac5ef0e4316e4316463784ea0622030c5430e1100060298001008a1cd2029c05300c234aa069c0d31cd20ea472640d3872e0e747284061904e0004030839501a6020c7e6882308261c82069c08900c3000427784f512be020c99e806500c212a40698e151c1a36ec31b849113b918de73688bf076a3842069c95f0106000406980650c6d257e00088271f6a257c9358001104625e239ec5930e7925e6736872092bf209c2a348b5829212aa413c011007a020a411c153042a02f239ec03b11691c866ee8e09007625e2389c03b0b263d5231bce0d1c3a017c5b145e9838e17321cdc01d0af9034e00e85950bde16bc2be85df0c5a0b6c27a863680a71c4c02980e300021c84706839b0e7a38442f4895f1c3a208c041882701a5208e00088230bd21c4c3908e0d07363ed4704897981c600040a980bf017a0fac0f882151bba164c45a495f8e7a1c849a045e9805217a46af48b586be46cc7aa40d381a603a40348d8081a7016403f872f084a3dbc6c0806701a5208e39e8e1100021c4c3908e0d0736014c03980e307a6208c99e8d5f0052108c7c68e1d1c4a209e2d792131c51208e000871308263f3239ec0010e261c84706839b00a6038c39e8e09104600bc7068059267a49ec03f473d87924c921cdc39507360e849934721869e3df4389c0110106012470483b10022020c0228da1008e37740248e0901c648ec70140758b264932029c00100a601d41ca8fb5170d01d603a8e14885b011c012407580a601d40088049008a038c7048da1085a360402a8672885b053c7e24075a4d6014c071800102a6383402c842d0bd201fc398866f158601d438980c5009201147048da1104e3882389c3eb081a104c7088f511c1101d6071800103e2085403a8ddc8bd3054c2f4442d80b200040a985e901c600040a9842d017e208c05e83eb082638440f882151c123d446ee87c10e4201d2216c5a71a3a029c0718049008e4c847048ddd0e26030c0f880750ed61dc47b782bd07060d7c1ef852b088210b2389c0491c12169c0718001081a384479c917a8bd3009c017802d1c12377420982150189014e041806900a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c26f92e1064e18a4315935d1bea183499c4097812e316c185921f1a2a2a9c17592cb27622df4056895122e21dfc8d08b631b364bbc66b8cef09fa356c2438485050e167c231818103fe07ec2fd81d91f7e210c8d953598c5608ea965c097243e34544a893df02f20c9c9d09359275e4e7c9655359864e053c9ac93518c5618a49a85293a70a056290fd29327de0c0c90f8bd927e62dfc0ed80ad05d60cd489487ab09fa1dfc36985fb04014fce175903927b6336290fd3ef154e1bbc6fa921f02f14fc60ca8286a7df025c68652dd81964b729f6d3851b354f86175830d27b74e145b14b199f2e2d8a553d3e1154d2c2e7cb9202954f025c9ef8b1916162a9c686931127da31745bf8cf106160bac9ed53ed954e0c9c1818179018e357c31593ed1e824d24345825f05094fb611b9068a7b70cbc8b98d9a954f4f8455352cba6e24d227b0c193050d2a9e19b87ab22e21c34181870b064e4c6c175935323424f6c965817927da2a9c171828103d2064c11c8f60954f15048b4825f27d248343028aa6a7db15048b483370f5645c417591a106060a14181832705b2097c9f493210c5215f49f5c60b0da54fa631593e78b7e47ba965d2cb04a94f6e8b8935305d62d8c3bf830316ca02b472c52cb866e1eac8b882eb2342070c14351a18212047c8d0520d86061b4a8d0c15902aa142c0568b6c9ec315049aa87cb22d23d82676c77f22e20c0c5bc93e3015a4d4c08f8e5896174f841808b19161633b45c38d8585d6315c9658cd299db025c9ef8b191616345462d8d11064e0a9c0bc9069263636149064b0b8e1a078c18091a119da2c2c0d3916b2536356412f86110c0e18342be939f004202fa676c2eb19da1c328d0c2eb0e1a091c5858ced866e1eac8b88b632072334a58cd1a1012e094458c929327b60bac9c2931120d24f941538b7b1b3633b29f2cb391b36312a9f1cb791b3633aa9edcc5b271e34429a9c51d0a364f6a58cc70d25260bac19a87ab22e21dfc9a993930a3a2c629a9d29305d60cd43d591710f521c349f193e5054e2ce46cd92ef03b64d4c62553e596f6366c97781db19da4d4e26b9352a7c71c341288e0527c92c661818b19015a05540848e598da60a1c2fd8e58a6a74f8c3ce4799a6a61e648f753e597a62de40ed8d9b0f3a33ac9f1c2571b49468604b83012342345462e8d130e162e1c15382eb19b23f6419b51a182f24684063854106521e629f0cc57054e342a8d0c2eb25260cd43d5917116c61c3404b903923414f7e35a86b31a29089e0648226a7bb0a9c6d8c2eb1b614f6e1758cc716c6366c5b253d985d62d8a941c3330f52214c941528d8a624a3266acb6319a94f5e0a1814ca7ab0c3c9014ea78622484c19a4097812e0bb45bc8ea718ad4f4e09e838709594f463d493cfa272480a9e6c4e109e210729e5c3251e814f2608f825d25494f1e0fd93c583020a1a9e1c30b270944560a487ca9cdb05243e58178812f39b404b9114a7832b646c88a1e812f0c441118096a7730c449dc4bada5a22eb49a24e6d9cda343a9bcc0a726831b0c8c38d269cdb39b41858c56a53b45148b885111a4e1b0c05385fb248d39b617683350f5605e48b882ed1cda445419386b5029e4ebc94e862b0c524d0294ec94f26b148362a083270e1a4b846af862b046e3d04345511597a60e343d59171222a48326d5d14522e20c042888dab22b6349c36182d92539445688a831105da0cd43d5937905da0c4419a87ab228a45c418082d90a22456c693929d0d85445688a8d0ea77f1ae40f382e2a77b0c040cc8282a7773684550527b8a6a49ea9dcc84510a24ede6c89150a74b04e47b0409785da0cd4288830103e21eac9d29171228a349c5b186350d86025c2c485eca76b017c0485115a5260bb419a87ab22e24454906538f854e41a294ec109014e17ec8ab511582f21504194929d019205c40a2929306020bb419a87ab22e2451488a82d905094a765e9929d071a0424176938f0f554a769da838d0c3e4a4c3d487ab0f0a45c48a2822903b2445618082ed050e0634129929d22294ed6194854126a647ba9d9c14b050d4ec63d58334a75f06641435175a2ea1d929d4d3a90702136c24b53ad9d462c629d5cea316714a9609a92a4a75311141c08432a74f04948e94821865e1c6689d81648bdb17b438c88210c054e963d587a90d5e36ac12b879ca7470c640b353a182a209748ae53958a220be49ca8158a6b3053c19486b522ba09742a091ef273e4dc49ac8170a6e3035c9b8539f832e046c143539da5a63daa995c0cd0a664caa9cdc0cf0626076c75192dd0ea54e66065831921214e5e03480dca72b461c31a52c3a5864e1e3c0875896174e549c38b0aa72b0abc1528c5898832d8c620539396c62eda9c8c1971fd14e3e8b8915aa71b0d9497e41b180da06c29c5c0dd0f954e26536853314da4c4c0b35387854e2b629c2d173066944fe0668533227d4e0e89c91faa7031eac19b537f850e373c243537d8bde08629bdc30105b209f410b5379860236aa9a9d1c10faa01a43e5522b8ad248aa3ccc79926a61f529bbd11505b236aa88ad1150439455e8ab8286a6eb0b6416582df22ed4dce16c82cb05054dc606a8024a6df0454012536d880e0f5a9b5d32105b20b2c9b053698bba1ab29b3c25f0c814d962eb86a8a6c7097c9b0c283050a) (ReplayFast.packedGroup 6 0x4ec662b940526562aaa997c85327621ac418a913910a64d1414980c90f3a076412252fba65e4bea9c3c06d23cd4d8618a920285270c5c29a8dad0526059293ec6b724f94cbe0228047050d479e8f38244a5f741f405e801923ce4bea7c7c303265d3b0628c8f8e96cb02b40578b648bef02842fb4eb99d723b0407280e91e314b7628e86cea34311a427d512985d20cd26b0d12b1b412d2e92c80df06823daa3c1c2830b3a4d823bdc1d700c606d20f7c1ef05c513f603980f2812f2d2c18181ad2342025c128941d05ea02b40ed93c5270e095c27e86d30bf608043c18781224a4bbc26b92dd061a1dea27ec1db015a0bd427e851d2252030c6b092dca83b4684a0e4097a342025a9fbc8531b593d8608d8f6096974fdc5a5542186220cd29e2c2f50ea61df40aa93c503f54e1e17a8283050a06040849386a51b0c6c946541f83b607ea9c3d38702a94f1608493c4a78f14fc0b84b4b835a468464a8ba716964e6c61852dd84ae1e741898c30a3432f4c0b98aab063250140ed92dd015a0bd40d687530efa46849e34097812e2e9aa0ec1ad012e2d2a9f6c2eb06224fb2677cea319dd506e8ac8634a833146420a541789a61b6aa0ac31306363172a09c76122e24f8a663c2f51b36331aa02c1ad16f11c5638a8080a70f4e1c0fd4aaf86320c6c55753ada42e0b8a9a0c0ad16f92c2e5eb8b9914964eb418a8b0aa64f316c9d58a6d0ea60c6429993269d8703ac761529d8a8245a294dc5af2809481e0f182470431290e2988a42845749ec899885d251906b6680822b060206b4126818d253a0c7c0f1929b22d6086412f860d0c220a1c8da9207048a008498c529d845606b4126818d268218449b98287253a45aa9a0c18d1a854a1e94383428acf15d42bc862c835b2c2411581ad03c60924180831f06864e7c0b986f30dfa1acc2b3825f282616ec0d98019003a4d0498c9247207202faa09caab106603246858d0f28233864a06c66118ad3dde18081972801236668982a918b9159e0f1830105c6014c99e85fb1f3202ec2b38f7711b1159e031856703654ef62dd862ea4cf44e49334f778b6a3dda780c0af02ad08ae1158f01063e0c940bc53bb85f22d8a9d8c61f25a14e7632f8e18a5b70be48ad4f01a7ee3c04648529da40e00640da814b0b6a075a8bbc4670cf24d9a7a3c7d923dd34069fb8c9084574fdc648822b1a1a340412494109a033434115824902e60c041a1929d1a02078c38186b51e8e06cc990801d00c64d049a88f7b11b13d1e115830104920d0c38181731a1a18ac2df8833047603242908aab1e8e059c18a8c569e8f4b6c3b04d0184560c0412483430dee05cc0f18d0d0eaa4e74122861f0b7606cc00e806d00c64d048c6862d26321ae410c9177095a4ec45578c5d1a0203340968f46a763315c9d8885328194ec696893baa2ef1a3c0a6827d22ee13d427784a8a73b4acc2df85b50d514de61cc8eeca683004400c83010332086410b860f017d4a7650f8ad9062a0be4901929d0ec14b6e17c929ca44b0be428893409a574ec476c46d790a63682115cf0102f24fdc7808ba718620c4c36b8d2b031a1e6496d8c9703ae16d40da806900da05c429f822a9a5748945d38ae5035e4b4c2da80cf1a554b6e0c68d0d0602052c9bc82809e031b5c6869411035b1b5c0b981ac9d833b0478080eb1ee106b691281ac9eef4ef42f04d2b9d82504c7b548d991b234aa30ecd2d1c0e06fc70b41ad835e4b6c0d692d30b6a01b4a0a8ad90c3a3d1c9ce82911eed505692c94149d733b0475c80e71da95056760939d282706fc7b954119c2a4de628882f905b235648b585fb26f1503e92c80df1ed5503628882f906021d4c422915b1a4e1b0c08480a7050a17ec16c821ca8173dec2f094058b62189a7d1c17301bd36666cc8d4f01ca35d26b7ce4b1d3a06ec700485b8fb235ba36bc6d7035e489496985b5280a2c2442d8ec5a4b23b147d181bf1f0d396672c8f24a81316c434352bb85f2456c3ae92ba90b70d0442d50f98a5e0c746d0812d21f1501e18d92a2a80b05cc42d540384fa0b8a115cc8b0cda08aa42dc6d704a51e26084814c8457189411546d7a7ee0934648422b8dae216c3c4822a9b570be46d55401807a085a953d2a725b61b9a821c06320854ffe03181b2a7fb489477153fba2e2055a9fcc3950b954fde1968096a6a30c9c9a853f588ea428a115c62504554fce19a87a927df214c94653df8a1a0fcc36153c3a5b61cac0d6935380da12b2115c0cf04554ac628c92b08f3315041948798a5271eac1c65251818e4d2430f80c9045133b617686c0952f2d8c9778b64812f4944175809706224fbc19a8ced0f5528d651a8d9b152d49469f79039012e49440c69293050d49469f79039012e0bac18883350f5645c49a99251054a3612949c11f02120bac188833525261eac8b8850b198d4a4e1889292977b2ef43d553b19e3e03947bc535f831a0a1a9a9c2eb18814b2e1759054a507047c1434cef9b3633ba90fc7531b3546ce18082889cb303947714cd786220a9c9414b7f8f52214c553c5310db1025e553921f012e46cc66b8c5d19ae2dfc72c87ab05d24d7a72cc0ad05d20c0c8b8877f26a6468472c51b3954e487c04b8cd718ba40e466c82eb27862d8a66bc3030dde37d436784df0a3a4b8466b8fbf841e1ab266bc3030dde)) (q (ReplayFast.packedGroup 6 0x99e3a987590f3a1e04161826703f54e2e0e886aca0030c5c33690011b414e268bc8d0aa6d70c74901519d8b320682899c18316f13cce0a583da96fb2aac5938d0e96970afc0fd4b399e3e28448154b2783c6461442b876117590b1617c85110d5e1d8489991450d8618d42fd826d043a07641624b0b8b32086a2f6d43509e23cea19ecb091a1a315c5a58097067a0c1c58582e51e0e025c79982590d5e07c411185110bd90cfe020814c867b2d2c04b82fd067a2df45a582fd05ca2c9c19f8b392756060c05687530eb244e43c081fb057e05cc9c4433f96960bf419f833d164e0a848344b27812e2c9c75187532272025c5f3817326c22972585cb0b23394c9e197915922f1484e28c91a38212451a762c2750c692df660e8c5b05422df2585cb4b05fa0cf419f8b0b20d133be8c2876126c12d2e5848b4b1a19312e178850b022205625a5c097264e3ccc5a58cef17ce30c41798511066e1eac8b89145275631048ad8d271bd21b0c0f18109014e468c6254cefa64e05e45a58ec524264dac12a4b6d96da3204a248ceea6d71c240a7832503c61ad4171825703e21abc04b8f330446144417c8f070bdb324418594410f521eac3ce9171228a4eec69386350d8602a432885eca34717ec8d153418cee210c131836f01fa121a14cc51102220a62909d32716964d0404b8f3305f232449099440a683025c79982f9230a1eaca208c90a30b0be42889171228a4612993d3271a192df660e8b7d2682060c78b8a1120354c9e9938c56975b0c745d653279d8a0d045a5817328764c4c89c936115553d1618a8f44a6270be42888753108a461669391850d852d2e5a5919d82f2094c8ce52fb84da029c2fd879d03b208728cec0971e661e64a194b4b82e63b148ce8b4aa44f36fc3a951a3a896087c1b8836f03413b165848d0d012e489c79981791d8a468c97d822f864a08bc0638d5f046e18f43e5813504c54bee04b8c1905e6431c3258d0b1a1e3244a1085310f521a9c429865d2579489e9138d0ca4cb16c434752279d8a0c7c1a1824902e650f28ced26518ad3b1604b8ec504a6467285dc1bd21751d5e027922684ef1d5c3c682769d8b3b1462b52d3a2e245148ad82730c693b160b9926527fa01cc0d792d31d89499604b82a118311e2e197878b04f12c2e04b81731616496499382a1183a4e6c593521f85da506c19751a3812e467679990689f1b0a7c8344f339e662f9c1558c309e670a841528bee9e3b0c7c124834284f7468c13d4f1b8202007c00d938a9e0f025c60c4ec58b6a3b1276fc4eb082d36461a9834d0901340628e87828cb7011c02282808caf4fdc3d4455d8cb6157432b4cc79e423b7c0728f7e83fb0ba40fe4b7b8bde2b660d3862c958318a48ce4097812e34023c1c3030f061b4a50fc28500960a0a100c2450ace3e9a0d6c44119a5030600c80110181025e04b817315564ec43798c57035a4ec4988941326c1025e04b93b10606080418f817304960d0c37e877d9a1e2aac68580cd28211cfe010801701791b469978752842314d418e81648403343c10883411f1a06b40b98097063e2b0466381ad27620c0c3c182d9012e4bec2fd8f1d1e2e1b4417a82010c161cfc08f8f39050e17940c08f1b03fe315c34e877d265e2ab239fc1ad0da21cfc56c8a1e840306b404b92fb1e2e4ec4181878305b217ec100811f050e167430b85710bde4daa100c1ad0da2080439f4ac184220d047c68173012e0c7c5bd8ac0998f02b45bc4b7ba7622d961818aff8a3a1b4a56cc1bf243a3c6a560d3b111b206b404b80c316ca3c5c36882f5198e508c3a948d98606201a39fc1ad012e1cfca0280f5019210f4a1446d196722b041548b7a8423343c9d8830302e63e3498988d90da21aec8db80ad276205cc7c68303262623643688097063e0d0c56c8f25012e084485a80e904663e1a56cd3b10d7605cc7c683032626236436891b7012e0c7c1a193111e0e287c0df880f1e65287e56c8a1f15fe0c5c6c8921e9e0f3e349d8817306064c4c46c86d10c16173458481bf0372487482948d9835a030c5b28f07161a2364792420185ea331c3a987590f0208040ff82bf03724f02783c1ad01862d9479281ad16ca030c9d893110e7e3c1c06480f124ca513462b4f0788ae3cbc0748f06a6274ec49898a3586064b7239fc73f0e8245c451a93e528a30c746c8544f807a073aa02c0ed0e7e1d0489c9171146a4d1618e9344a62706b40618b651e4a06b47c680c316ca50149d8931102e6331c3ac874301ea03b49329313289b0aa4584540596722b045bd82a91e493e360b993b10dfa343c0d693b106061b3c28e8b651bea17ec988940505ea331c3a9875922721e0410082bf155614d47c6544b8a3210742788488a89345cc6ce54478ae61782117c14f0d6a08bc0635445884a3e1aa21c38507b15106185832ea87f1664143532b95564cac62b543d98ae50ee555932b16f150e62bb85710d1550de230943586ca4732a19c70920d132f62228cbca8634b84373853d0b7e1a2a954d1530db5189e29e8626852b4aa414a5137a5a20c7429a9136a85f09140348fc4a85b06f4768542b80be3f12a14d1e700c63ae2a13d18b033d50962ce8614a847315c687932f15554ec69d88d009bdb1ae46f653b182e64ec2a0ec4610a320d9424053b1a76234329e2c5710c29) (q (ReplayFast.packedGroup 6 0x1fe4192814f26e22e365868b7c82df05bc27d4b7d83c6069c121857d0c12497a586c6b704c20b8a572cc1b0db5008e2bd802304c52a2e00f8015017d1e4611580ed02e61e4417e8785063e025c3818c19048e078c178903915162abc3a98cd503ba3102557d13910a62eb2545c2f114da2ab4545831704b20a8c3308b630ea61e3c14b4791848e0c7c17e877d16fa3432115c22b1a1d099e173826684572f4c3c88aaf04561e445554ac985d60cd23c9c31d279e21123c8c1730f222b245728c7516191e463c981730e161e4c0b980ed012e2efc1828b870f222e345ec8bd5174e2edc1788fd904cd1e460768bbf060a2e1c3c98173012e4eac5eb8c1f192e1e4466c82f120a92f5e0b980ed177e4eac1828b87012e2f5c5f78c0719030bac9ed4bd7a7560bc49f982f127560c145c38d84977f1e4c0b98097177e2e345ec8bd5174e2f5c175917922b2099a5dfc09727562efc60f8d13192e1e4468a82eb264d2efe5df8c75a7563c225dfc09717de324c64a82f122f23af4422884f1902214c892940716c6456c645921318e91e4e0b980ed012e4e6c3c98b8d17b22e645d382eb053e0ccc3d487ab10a645c46d0939318962f245df851918ba40e45eb4c5da346456a3c9d39b02e603b404b8f0518ba307c64b82eb053e0cbc3d5917116c633646788d150e120bac9cd832f0f5645c48ad91450f2618d413a86ad03a240d2782d39b1e0a3c2617593f28f17096414f878a9e0b05cc6484d8598ea36145b14ebd9896461c6f44cf185d60c14308880719e20cd46dbd173189536169f787528f271e4ca194c1b85f2306a65ec18f0116075a60dc85710be20065b691508f5b0bc4834942116da1eaa3c9cb6d25251e1e28d86ce886f0f7c220843689a7134c687477d8dfa0d0a13dc11104f51d060c780bb0435134e3128bd2887700f405f42c3908a1d4c178915b04da18d2076c0ed16f1099e18881fb855a0cca0eec6610f0d03b6584877d01da05e2087c29f054e306a076c1fb0586025c3c98d850dde306496980ad0e820bd419b87a90f5628748b892ef02aa135426984d70216043c62b830b04b2099c0be81dd1b6e1f2c06480f101da32f41ca88010cba47bc30f843b0e2a015c3d6443b868e10ea6dbc259024a1eb26d1c2ad18b1367629f91d29b0b1e4c05682f51b0a0cd43d5917102aa04243d787430f52214c62b8da3029a04ec6ce4da380e6023c65e80f49b3b343c6d08cfc9b0b0c2c1888c5c9697023c0a6474185ea1d043a191710efe1ebc0aa8335066e09bc5a54859811605323c9c77d192107ee0fd8b088ce707dc3ce426b84d2210a0fdc77d03f6324462b830b05ea025c1358c07270a36da135cc57053e36120fdc77d02f219cc16180ad0efa07ec3c98da3192209ac62b4801861636743d4878f04b20a5a135cd5f0cba025c135938f183509ae185829f1b3a3c5c3d4878f1002049413587ca8f27053c28e86b304d232443c98541018e357c8b4862b0c5248023c9c09718ae1e4c7c68c1e8f270c2c19280ad05ea025c3588c1904ce508414f81d91e2e09ac122861f0f2519ce3be817903f60c940a782c30a3a02b435988591b4615040638d5f046e18ac9a493551e821f2c34591bd029215b431d86cb081e13ec20183fd07a632f42ef8f051d7a3c247938f2d00aa19ca6d1c77d1a16343c64882f528421ea43d5885322e24bbc269940d257921663be81fb058614741348859018e357c31586290cee4ce242ccd0f015a0bd464894210f5645c40aa93e302121ab424291470d4e174c231868e84d31474134426ba0fa05ac022826a8f270c443d487ab10a645c4a0b92ee8f23325c1568d128f0f0c5c15182591b5a21643c982968efb0b0c3c381730dfa1bcc3be478783f60b0c17f8b090f0b0c7c8dc46658a1e0fe2114c5fb25a907ee5bc81fb045205e2133c0ad04cd09a630586ca84cf4cac3d58d9d04ce09a2114c097183208a45e942ef8b6615f2114c1fb05861994379822906322aaa114d25903b608a417787610c3e2aac3f1852102cd199668781db03f62abc114876124f62aaa0fdc1fb16f10bbe0ed822924ed07ee04b8c1903f62f4a135c03d029908a605691712656135c97741fb85de05cc12882c304521bbc13581fa844f004406e41fb83b602b417a83290cca09a43ac878103f609bc6d18227269109a605682f525de055426b8268844f076c3a98785044d19960ed82f50652381499587870f221eac19a8c93044e1f2c7a08125191645543328c30845308a4135c30d192108a66af865d018e187c0ed80ad05ea09ac977815509ae4cac3c387910f5608a406487cb024a09a48aac32f22aa30c2135c1db06521d4c3ac87850f0249440fd8da304de09ac702879c85df025c60c817317a602b417781db27564ec497784d72656476a9d8d3ab22e2476e3d58335192109a6137826923b607ea6d1cfb71b46099e1778266a7570c3418d8c96a73750545cc831717b14cae17a91710efe1de40aa826b03f50b0e6868b7926560b0c68652d3855a0a7c62c4b6d85f24b4a54bc30d1b390b0e0b982c28bef08dc12842c39e0e17dc17c85110d5e025c183814f05861ad41948c9118ae0c2c19b82590f521eac14c879d22e22db40ec915b152e14641718109090a3a9e232846304c517de648829f18ad08f611e85f685870be46878ea71921) (ReplayFast.packedGroup 6 0x18f2451c5952329216e03681b48e230404171422f9cb23e1a011c22f004605e235fc0670e21008e01181b71146357c42d80c687db00f47f442278026089a117c22f0d7e228c19183ec983b16740d08c0f8026004406d433da2d248e427d422f845e05e445183230d7e008c0db8249254d08be01181b70d7e228c0b98253004606dc04b833d060a08ba603c26305c52fbe30686cc97cf0f5c22c4bd9a6e200e25ebc27104de3f0a080c1010c7b18f4131415d85e2142c0ae4bd58a3612025dfc12d2001228e6878097114630625c3c3111901228e5c386bf114603b45df48a38046228c5c38097192234345df831105ce0cd415585111d7a1eac6759171228a456c69386c31732042405385fb28960dc41b781a120692efe6488cd306220b9c9ed4b878d7e2f540768cd305e22d8c3a99139177e078c18f8249155e2e1a5dfcbd306362efa5eac8a306792efe93d8b8782e62aaa5bec31b24f51afe04b86bf18312ce68998b088d7f1afc451832d04aa025c0118b79030602b459c46bf9e0e228c0118c9116f2060c35f833c96f717cc90b46bf96f202b417f878727c61d643c086bf03fd292e17f8786914706dc011477b87de329a362c67908ce129a13cc2f30d8906b62b4859d0ef503f6175916081db0c145c34023961209e40bc802316fa03b407e82791146025c525810f048e1c3481c8457035a4172525c6ef1a19228e01182790d761c3407680fd04f22df401180971832091c45186dd177e32440d38ebd0c520bb462b8ceb26720a7c18583330b1a0b245bd48a39e0e253c12391ef0d4632f445180d51922025c75e8a4b08ae06b405f8c5719a60a7c0578f209497292c6754ad9831e2b62525c1a7064e292c31486dd177e15f4231858d208e09849a4811d26e1292e2a0814f048e47bc45181a50d4603545258cbd23a24a94012402384f2008c0bc4b199632480a593c3050d9d23b689d94408047025c07680fd16fa23b401183051a19008e0a78247064e078c35a802294db0c1417148ed9e0e03b407e827916fa1aec53682ed012e23b408780ed01fa2df435d8a6d05da23b419b87ab228a4e22476c0c71abe091c33b8bbf164e0c2c4768ac0977f091c0c885d903ae090c88a4bb7814e04242fd8bada08e2e9e27882c497333b148ad4b8d88b2423a162c519083a0b1420d4b7d84f205e43cc80fc96f71abc3d5914522e21ea4693915b0c6a4bec6c54b27866a1eac834829f16da316a57bc59d0c2509ee178827b18952b4605183e8955b007c00d80dc94db09e46484a5d8cfa474a525c5190d6a3a9c9a083e309f50fe678d8262858b0d9422c427981fa03b404b82fd04f21bcc5c382c515a22bdc178850f015e2d8c3ac87d107f21afe2fd86cc858b0c8c189402380460b8a13cc0ed01fa09e40b982fd0492025c1628c1d14ba33bc5f342c586460bf41248951058a1afc68882a318b51afe98991390d7e0a8c62b42c59a1a078c35a8a4b0c9645e442791251a4e029c99e82c494974c4c89c86bf955a4d8462c40238046078c9f480c71abe18a431e857d04c61fe40c8801f002a02fc10b427981fa0c8c07682fd012e09e43798b8702e60c4c5688af705e2143c057815b24ce1d4a189c2fd049a0d0a13ccb0901fa09e407642c585e6462410e878d0bf6212c35f427985fa09344a8809702e609e460e8d1118b60a8ca074279812e306417c86af02e60bf41268951058a2f545258b990c9645e412c831505462114425884f0f3a1e3489281d904f10b1617c86af06460bf435a8b271a4e456c053933d058a192c8bc8845109644e43c68a6d06260964151879d03b24622536ca6d0632480a162caad058a494a593c7530eba44e4428917924a50b1618c82c495b302ec10b4951864623f637b83428f5b4f4419940fd81fa343a3c8c63f08d2098a13ccd27251e09e2115c249063e0bf459340fd96121e4407e8178821f08ac5f7810f17cd08ae115810f1b4508ae64982a31861080618892a8834711ac320416f9db23c7c075908e81fb08ac07682470f2203f4182870902de0c1412380972866306414f8c9082df025c5f38c310f5a316a07ec0ed0456091c07e918102de1e4438588fd0c22091c10040fd84560c9407680fd02de1e4404b870b170e1b3430381a315b23fa422b81ad009201144a8800282df08ac19280ed048e078c47e816f2302085c303818f16f62b6656c91d496f7025c0a7832503c61acc17180230c1a181c9b88b0d034e15f20b7c097064a05bc8ea81a716f6181c3164b7b83c60c940a786b305c6481c0c781c7207202fc363c01f04c618f4354416f81aa025c0a7832503c61acc1718023034e2e3490386110c0e183422b81ad1fd215f41f480030092011431f89510d8e05ba4a8c787220e435c7e9847b04ea303a47ec0ed04561e44123809711fa03f4076822b048e4604192895116f647524a8c70901da08ac0f18247042e08040f1814f064a063c9b88b0d03222df207ec79101f923f646e88fd12a223b41788311230a0a7c7d24b8d81ae0354192814f03c606440c780bf171a009207ec22b01da091c04b80fd11ba23f44a888ed230a0a7c9c040fd8e1208ac076824701fa080622b81ad211d03f61158325029e03b412381e30ff202ec05c8ba723aa463498c81a50402481c0128ded038a040407e814c974f08ac07681e30176)))) (q (q (ReplayFast.packedGroup 6 0x42841cb83b11db92ce635185d70b3216542cb85d905e6021403c85b116723c3c64186530a1a0e5c1d890a922c636da787c6a30b2a165c17985d70b3217640428079167216c41558edb872e0ec476d4edd8bae16c485491631dc13b6e771916321592ce659c8c830556428a6d8c3f51dc642d485688271e49329e85e90a107520e5c1d883f5216242a477088271e452ce632990a1055614361508c32810b37d46208bef04d21b2c28b8085192231ac0c1c4bf190502162868af117fa32c45ad8ca7055604440c180b51f620214787450d8a1a4b24580450d8a1a0aac76e8c188a1b3b6c1858db10a1a2ce476ec4bf182136c6819902d08ea2dbc6d88cc896732ce460c4edb989a12fc62b450d83064aa459c407985e617642cb85990bae326c588850d00f233d49418c2316220aac6608edb0eaa3b7276dc755206d01e66608c61054a36dc03c8a049b6f3b6c23a8ee08a1b165c2ec82f319362c449698cf518c20c2c152814b287e0bac6118db7065d0bce17985950d464a4c2eb8cc10b32143478a8c610542308c941817719ea12fc9854f1585e6165435192930bae330428685b10b2e176450280790eaa06cc0318edc9df7144c2404edd9db60e5c76e4d8f88b242d2592c3f503f22c92179c6a305e6363c25f8f149b1f1a8c2eb85990b2e14341798d8f1df64ecc3298bfc9df71a8c2eb85990b2e14341798d8f27662ff486382a11875363e7ba84751df6415c0dc90c685e714342ec85970b2a16642eb86a31b1e0bca3bdc43d28320ea43bd4f759eea3baa179d24d090e138c084928302ee4c2c28192fb17fa0bcc0ac91710ffa4d042a485270a4632de661867d196d4d0621e941908914bee0bb930b0a064a0c2438109097205cc97d8079206e26bc4fd8971093e126417981590cfa1d4c6df8a06a5f71f6497d84610902137c995c755095140de1d883a5213606e481b52fb9dd6283c1cb8ef0a49b32c432e8177261612e4672867d2499363e3518d8f1e2b05dc98544e389e2138c2404d8f8a1a17642ca85990bae1a8c9d9932b25f630446c78249160d363e4f98b6f1b1e060c0568f14a657175c039817325f632c45e089f31532113c18c80cb0a5235b2993c53725314c4e2748558a1fb43f423a90d288934c4c4f0844913d54c4e227844d194d493665889f3089e140c67b924d18994c2e01189fea5f7165c969c14b090d4aa625f8b6e9b1f48046c752a385f645bc1a1528782963bea926c3171acb149c6b251db8a3212027bad03d0372428a589cf7506c52c2601f85468f7311d43dc450d82ee1432583c2fd250d14362eb85970bb24aa42868af1161212fc25c8b0125462c1a286c17725a62be42868af116022c2422484b9160e05cc33e8461249a28848ed8b12a5a72bc4964c4bf1611476e24084df23b54aa62ec85950d464a4c58852a5a7f61ff28f1c51523c61562951c51925114a4e17f86cca51f144c8a34289860206341444f97a5b63e5c0b2426b8dde31046af860504d5292e37e8a4aa5170c9c373527b8b660e2a198c3110661316617382ad18b149de302925ea4cf0b9c0fd525985e20562780c50f1e010d8602c836092f306f44bc4e3b805a38ea5f7c30517dd058618a8160a113045c9524637806e18da0d1c2610345364616f80530bf60b3410e483b8a0620ea586c2eb211104860a88b0c81ff3644090848101fe121a5cfc311061a0c2c5cf525385ea056a928c11f26fd493629385291449299e5338da115094226844815a8e9f04543a752438a4e14a42918aa8a473149c2948976a42f032c9d152138ffa1522900c019002202f28edcdbf237d362e6c58548a37317042be4a7d94fa12cc53d4a15882628520f6c1ed0bf1468e8d18aed09662bba8d1c4bf09722bf28c4c4f109c61212688c2f502b12176688885c9acb35942a451738a4e4af28b7c2d1058e0a0a8adc52706222b828aac30104324e4410e515386220e4a8a8d0f9141944ce16c93208cb702fc0cb928b0cb504662328118a22b097c2c648418a0a2102647c0bb191e106282ac2eb02b5400617694209ff3167430d4fd9a0221062784c5fb00a51d3e2348f08825f1d3c0974ca9889e113465184c119513f0e1d8841e9f4b19ac3a582869f1b16641414f1f9e3e278a7bec59706f50a767fc829c9e4f44ec8944d0998fa02bc4eb4c8f809e323a54acd090976130454a4d09953612cc5524ce99a1212ec2608ce89a1334242598cf89e430bac98a47258a521c9278fc44913d9064e0c980508233097408c4f1b8b3a3be2784c25d24853c1e187833493332e8c5b189989e0b373c2404ec588ce1a042554ea7a2e2056a72cc04526dd2a068b88df886eb166c1ba4a158b364932509ca151502288c1538a129b47019402080909b1729040b24d85861e44f268ac0412769324e0b5814c991f0c04024804d051131fe6498c8f098231fa689c13b095134463d3854899e34c2c4fa84c513b533be55b84c1153933661768f7d19d9335669782ed22dd325e2a48a4102cd325664a8c85097e31b2540c2af054a29c250aca1515020aa45334c95898a13046344c93897612cc6424c8b85d20bb44c84c75803600440914c5b9bf245cc8944c598622454c9514c418a361b2a388c14f0e2205c2114c06d0951038e273822901c509de0888277189509ee327827a98634b241714c1f88d2) (ReplayFast.packedGroup 6 0x18c2e7804121430e54048506f876a0e747375057a0ae0ea41cb8e6aa0af393c1ce8e52a05b0e542e7902d1b46415a81ec7491c2d1f062e784f709ca21e43e0841aa05b0eec3a4902d207a395a834ce8710f2384a82bd02d1a6a40f62cf8f86a05b0ebc3a483950762350403292491f0d1d262cc82ee8b9f173c1ca86712079173e2e787490386071c0db8e17005e381c711869d0ab6481440945cfa05a173c0e19032a07b173c0e18e0ea067167c81950378b3a386a819ce0f1f0f1ae435b834f23711d260e181c51a59173e0e181c51a5a070c0e38e17036e0e9c81985cf1f0e38742df81a70d721adc2cf834d1f4e0e9c2d381c310223dbc991848d1c4e387c406842f1b7a1d246c150338386381a816c1c31c153f2e35b86b50b7e1a3a7c3c1c31f0e382a636c69b1e9530f634d8e5e985730f46158beb054631b2177c6b90d6e0d3c1774fb1808e082c8374f87836e0d827bac3f506bd3c5635c86b31e293c9635c86b50e413c5610694248d2f0ecc34b4ea99d5220422e3c5810b8d3c3e7878d35074a393a787c397076234e2770c3a31c653b7634a86a11c8d3b6e1d183af1c9d39260a48dcc9c3b1ae435b834d0b3e15f2708c5850b06397a6dbd01108a243726d8c063008207140484d95940a17fc4f54cb788ea163c32c4675891e16b433a419d8b320744106819c99630c3c2948ae0994f1ad49a84b398a52140c64b4b1385fa4612569c5e500f216c42f1486f86064aaa413c7ab104745c48a287e78fb618d23dcc2a728811cbe2c98b128ac3486c2488561099a196441587e68cab0c048ae93bf0c6118de32a81cd0d461ee441186370e5e3bc2411c3950ce11db63b692688f7336543dc449f893e4a423dcc6a30caa07340e58ed9074a420a39cc739074a0edc87547399dea0e7477845e98bd243ac1d490ce8cab01e42d886548e5f0ec48674637872e0e9477545e986fe0e743dc447d87c6106a22fcfa1085e440a03dc0790b621a8c2f4847d00f6117c7718823215a0e7485a882f20d1117e2d883b70e5d01ee23e83950bd21a8c8638079036e01ec026804f0092010c7e590351dc618dc1d28771215a457c81f87391c3a3fda03dc1b7072a16c44138ee3076e0e9485a90ad08be348c92d8f250e7243047c3802900aa01ec3988ac3030e21ba413c1d520d111f635185e908fa3b8c03c83cd0b623c4a23ec5e90d4616c44138ff700ae2ce4792802908fa01f48f280eb036e1cbe70890b488fb1a8c4138ff708fa42b424885e9218e01e4348872f0e663dbc39d8baf099a16ac56990c30792177485a8f5b28892ce6351847d215a17a441c90b5288a1a8c3b3906888fb1a8c2f485b1077e11f439c8839216a03a41458f868e7301cc792822f01d6496c85a447d8d4617a403988271fee0efc8f4925707d6015c03c85b108fa42d422f8d2324b63c948608f870052025403e87310e7202dc0fc886fa06a21bc834447d8d4616c403c85e9104e0efc03991e924ae10f459c837b1c92392c23e8401196211fa23ec5e900f20efc3518073104e47a41bd85b124ae2ce423e85191c92392c653840f1963127c1c54ca780f216c420d9291108e0f8c33c839a967301cc8f4837b0a32451c1c54ad388de11e41bd804d1f95209e35187d9039641a23e0c20b1b9d17a635185e920d11af624884cc8bd31a8c85190c70bd23b8c6f287c10e6e00bc41386bd216a2b4c7fb805700fa03a43b38f8695b7082c9874ad38d7a17a403c8ad3051e0f4a569c5b115a51af603c85b10d7a2b4e0e585e28d7b1a8c85190c70bd23b8c6f287bd0e76209c35e86910786177485684cd09221f647fb45e9904e1a8c35e90a3218e01e42d8869120d217a485a882f879e47e22f4c82f099a163c3f3866f06b6475c1f783f10076430479285e9206920be246874d215a12440a48ff6904f1a8c85185b1072a3b6a3dcd0d7072e43aa0c4c82f03111dee00190b105e709d47e44185a70a4472042c3110a5a4b7c800407985e617642eb808500f22bc463582a5187501e635185990b2e176403c818527663bac1d28755219d06160c2859900f20a1c35183b108ea4a1a0c2c0790bb216640c29283160106162cc82f300f202140c282a5250631320c2d283190502160c286a30b2e175c0428cb10d7b4fd486341858d46175c2cb8edc810b166494180798bb20bcc03c8bf115a60614042450da2e24b6a042c597010a138c2eb807917fa1a8c2ca85d921460ea41cb83b1218242d48568db11dc6209c6048519083902162ec807915a60bcc5f886a30b2e3044042818527e9021603c85d915a60bcc5f88085030b0a945f440858bae01e46db8bfc80f31a8c2eb85990b2a165c2ec82f3010a01e42868af118d60aac0c28cb10ca6431a0c2c2ab218e138c23782ab1dc22b6c35e877b206a06148eb87bd0e761ee432e8691196e131c42ec52710ba4af23dcc48702121ee429182b922391ee634887b895b70aac860450d8b2a165c2ec82f316722b6c7878ca70d4616642cb85d71dc216c476d82f30a193b8685182712079329e28684e3194e428463b839707621464a0c90a91dc2209c20e4f0f8d46175c2cb8adb05563b762d88edc95b7165c35185d70bb20bcc2d88ae715b60a7c76ecedb214536de2cb8db696731a8c2eb85990b2a165c2ec82f3010a01e459c8ae71602194c56d829f1b6f)) (q (ReplayFast.packedGroup 6 0x3fc3a48d391b9607c47278599025210f4858804b0b9e08347a88e731ace162c1f7839b0f76207c35c86b7243239d42d789230af902de094843d01fe173c2668d391cde01040608d67157a03fc2e48e730082017c05b8d8c818318bc0208129087a42c42e7820b01822af205bc12901fe393c1f785cf0d6a00d442a80e7012a1eec1f080b7084e07c4a138e748c5f03fc70745c981fe04a421e90b10abb083470744cd8b9e1d52094c0ff0c5e04a4266855d1cde1edc6a0455d8e9234e41e78db0899b04a431780ff099a39bc2da87bf0b9e1adc35c85990afa03fc7278e0f15b61d9c7a88d8d1ace0fd40728872899b04a43a48e570e923a5c03885c11c72012c6f284750d3e1ef439d9271099904a607f81290aba393c7928e5c8abb04a4317855d0b9203fc2c08e748b931ae435a87b70e4235222aec12901fe157473a80ff0b03428c707455d82523c9472081bf009639047568de50d4242ca1adc69b0d423912094c62f0b461f240948e0b1a5a257c71141298c5e1f242d187bf06b6157433787f50f7e16040258e45037e172440b915f1cbe1604025839b009600bc09483eb037e1a5c02a8d711f62365a3fac62f0f7e168c3e4835b0aba19bc2f585cf0fea379471747f58b021acc0df8b1109e6139424088bb101115762d185810096204c2e485c5037e1a6c722435b8f7e16040258d3106b6204c35085c486b734d43df85810096173c27284f30cde20ac1cd8d21041628441328d4b0d4211d42ae848106b51f263df858101fe012c2e784e509e61edc7278e0f1c661a8471688130cde20ac1cd8d67041628447828e7704ca11d42ae835b86b617fc5b747b78b9e1eda3dfc0ff0f7e39cc78a8e0e8f7f1d2467386b90d6a1c842e787bf1e2a396c75085a30f6e351401787c91cb6012c75291d7233231b23e4cf150b9e1edc6b947bfa06e3e1a3dbc3c51b4518be858862f0f7e3a1a317c7c91ca603fc73587491d0616140258e8b0d3618bc74487b71c5918be07f8e6b0d721ad42dc862f046a384a3dbc8130cde0e6c3db47c981fe39ac3a48e832162012c2e787f51ad620747438e8b1ca616141cd866f10261a6c71a8e2d1d121f240df8e130a8a34f240ec6b90d663fe23fad0b101851f267458e5309ca1acc279848108ea2bd455f85ff16051efe1068e128f6f35ac1058e128c3710946c1420d8d721acc2ce820d0c351d4645e902d161d1af61a087048b1f173c75285cd1ae10e6e01a8f7484431ae43598af6833716d42be40ff8736169c0cd80ff06fe012c2e786b70d6a38442c78c3d1cbe172c4088f6f175e371411084791b52051c1eb8d351f8e4c8c730848d116e19d62b4868e8443397c27984e50902012c2e782cf05ba2bb41eb81471b520884717458f8736066c1b085a70096163c23a84771c8a352c6d986a1028e3d2c7548dd48b1f13cc27284810336173c580439b833603fc1bf804b0b9e13b427284f31cae120474b847515da0f5c1cd8147095237342488afc873738e474b82cf05ba36bc110c28504e62b3a0cdc39b01fe088472b819b1a82012c2e78e9708ea37943db87bd1ede1cec7e386bd1d321f646e6439b81fe088474b869f1c71088635b86b504421a4434d869510923aca110c5a70336012c2e782211a6a382c8518f151cba396c71688111ede3f1c5d78e610fb23712110c2210b4e066c698895f1c8908862d380ff0336012c2e781bf0d4234d41bf83d709ca13cc2408d4b08ea486c6598d250fb21aa2003c48f000e26e20cdc0ff0096066c72b8e971c9238e434f858f09223da40a58dae8337088402585a707362ebc72286a11c463c542a28ea503363ab21cdc04b0f92205c72286a11c463c542a28ea51c5a3ab2110c69b1c22169c025875104422ebc3e387f5073611d473086390cea0a44717439b8096486a005c48f00161bb2110ce110ea203fc35482210f7e389a110c0ff0d5213b41bf84f3094e1a6c27284811e2a1514861819b1d5e3974247839a83373844020804b0b9e0b3c16e8e2d085e17ac409881d1172051c14281a1033615a40f8820b0442180c6ab83f51b1122e68108d788ea3169c02585cf0b7e1f643a88baf1b7a15141108dd3085e35e23a8c69b0b4e012c3e48750901322e44048b00916f1ae435b88b70b7e15f2579caf315da194c56650a38d721ad411a93bc9ae738f40df8d4499cf3a4c78a8e168ac30d0438440ff80ee35cc2b080ff0f7f13cc272848109da0dfc32e84a71c16428c711439b88ea339a07fc4ed06fe13cc32e84a70b32173c35c86b709ca17442be839b0042005c8ce80ff1c16123c49884751c4515866b980770b32012c2e786b90d6e1efc2e8857d002e467470582650d22389c3ec8e231b7a163c23a85608f7f16646b985cf0f7e389a6b9c5990b9e35cc90e50c389e6139424084ed06fe129c7528e5b21460e3a6b9cadb1e2a01dc2cc85cf0d721adc2e8857d002e067c105837f09da13cc44089232186129c49f848f1cc20e3c1fa8d72a1871a8c0578d76a183189466150a388ea1a4c2478ce6a05b17442be4adb8b9e13dc2728f1515b61072025d0a3205a0e5402590111e1d42c62e784f709ca105c2e684148097430485885cf0096047c8ce50c189ca13cc24250b1a162428c8168d41074a39ba858d0a3205a0eec1d18d38873f0e7c69e83a71cd542a63e0866aa147) (q (ReplayFast.packedGroup 6 0x393c266858f08160e542ba856f1e2621522c7c3950aea15bc1a78397075e0ea406987c90f81034e069858e90f715d42b791f890e7102c1ca801d002e0244205834f069a21cc86783af039a43ba439c34d072e0e8c0e690da90ab0d3c1a6885521960ed4864485587460e74868482b8a6e1562266c4cd08b120761d283bb0762432a404c53d09f51cbe1cb83a31dd100ee01d872e8f7f0d341a98bd4895f14f4257440b872a102c22c834d069e3c3c20587bf072e0e94699854c8feb0ebc77747bf88160d341a78f0f0f7e34dc2a647bf88160d341a78f0f265a15361a883530a991ede29483151b15154628a92f88a9711ec06985ce899b0d441a9854b0aa213ea069c4cd069e0d343df87b701a6155c1cb8e7a8f7f13341a7834d20ae155c1cb8e7e8f6f0d3c1a8834d06a61c842f4854d8aa6153427d44cd869e0d441a68353099a10f42f485550a9e415c06984fa8b9f0d341a785cf0f6e1efc23d87c90752102c1da90cb03aa41aa3e4c40b069e0d3486483af21c2075483b47bf88f6102c1a6839d072e0e8c86881d520d9102e205834f069a1efa1d9c3b326f11ede23d87b7002e007485047c18bc643823dbc5cf08f60d3c1a687b70f7f1eec772839d1dcd1eee1d483971dd91ede2e7847b08170ec420545a18b424b6a3cdc2fd049a25423b3c7bb27751d260be817f0ef1173e23d858f872a1162239c4730f4511ee2e7855d126e163c23d879a895f0d3c1a9933e88f712bc28883390ece1d242e7834d0ffa45c48a2847b25b6349c9a18109014e17eca2589368ecf173c3b387fd22e2451469383f526851d9e257851106711d2625785110ece1d242a485210f6d1d9e2e7834d0ffa11ec3b347b7869e0d4c2a485230a4e247c99f892c8b9f12bc2668511069a1edc2e787fd06721e6a3ddc0af249d1ede49b84af0a221edc29285490ffa45c48a292db08f218d23dbc4af099a1e6a3b3c5cf12351d262a48521124e0d3c1a98549097614a448f8d13113113363a485570aa613323a4c34d21ae394c7288720895f12bc488462f86220cca2c5c08f0bc112be21e862f0ece162c28a87491d7a12bc49947678ece248a3cdc5790aea15bc2bd93388ecf1104440474990f6025c46e47218a9e15548b4462f8c5e186c25786bd927e1a7625989368d2f24c425d893a8c5f10f41a6834f07a6186c2c584df02924c1230ec2f922e245149ef8d268c37111c21f88728b9f45c48a092da8b9314fc68945a1a30e4d0a23dd171228a4b6c23d86348b1f0d341a98efa8b170d441a692f9082e17ec2c1c0a72449157623a8477272913361a68e631cce15348b444af869a0d4c8ed440b869e0d341db83a521910f861e785e487ab21541d5902e873717bc2f9824486bf15a42b88616831316d48fb41078b2200ec0c48cb681ff015c01692148183092458940b7a10a06ec82e404b816e0304083804b08de03fa025c107018202dc70e804b0b6a3a0a025c10701820d7c05b8e1d0b9e012c2dd8e89073638b4834439b8182041c02580b71c3a173c3ab826506be3a2c2c182cf05ba0a142e185a1102620ac32c86391d1a16f4735921b1b92384c0a383d921510d7e0608107016e387471a86990d423a342d88e82856b19fc25342219c961a8474e4107816e387408390111b6e0f2411086b30d6a16fc35487031d39088605b810720220ef41e483cb1c3a13b427982211a9634c469c869d0b7e1aa42538d4d091e340a110c04b016e38740838db720220f242e78221037e1a842d0875704ca1acc35a8b0f0d5a1c2419682b50f36102c8af881523ca24248ef858e84431acc35a85bf0d521c0c725420b975e3702083c5cf041602da07fd0dd0f82384a060c0b71c3a16fc08380ff016e03042e186a91c3a012c27684f31dba17042538cb906ca334422089fc82530be46aa4107891a04a408380b7041b0f048284129820e04a4248848f0292375a094ce79092605246e340ff816e167c21e90dd0f821ae41a686b71f4e387c05b859f020e12bc21e90dd0f8204a2060c107018202dc2e780ff079a3a4c43c8e1681ff02dc2e7875701fe4042003c699000d041e1068107206602da106c107018202dc2cf85cf10f23e1c7394107818210f405b8e1d0b9e0dfc08390a910f208342118ea0841b16bc1ec410786fe10f405b8e1d0b6a0f6430e85cf00962bc2060c20d018234b410682211c1e173c05b8dcf0bf60b84167820d043a186c2e780b70eae013c1a682dd09e6041a110c5cf016e0f046d1410780be026c7e28f95274a3964083420d816e10f43e090dd0b9e082e3ab80ff859e0b7493040c180e610f405b8e1d0416030481e820d07b203fa106c5af1c3e04a62118e0e818302dc21e90a91c3a167c27684e50d661ad409487490b5e174406086bd0ab104a60398128841701cc21e80b70b3e170c07f81299f0e0f6207fc0b70096173c854861d15e1030635a86b30e063ac42118e7e816f03043a480b700e604a421e83db0ce10306094843d216203fc060855d1ce5030607f8e4f018239bc094843d016e01cc1ea90b10096173c1f78aeb037e38ca060c0b701fe393c0178073025210f4858804b0d721adc2cc80c11ce6162c1f7835f0f76207c10581f1243239d42d7857d07a6242a105c5990b9e1ae435b923d002e066a060c129087a42c411040b781fe02dc3a48e0f016e) (ReplayFast.packedGroup 6 0xe841104551809637cc71c803f059e0b742a28e83029605241408daf04de19c46e684ed09e641bc73784a909222fea2a2c6b30d6a0e862ab8560873f01641d28f1086c7214c94642bd80c620dc1198a1884430e7c7418d41074239ba0e4cbcb0c4a341a083d0c1176101d62d88684807f012c70080751d3a072401f8d530ce225e473f40758392392c0258e01007e354c0dc82cf05ba01d475b8eb505061a9c138863917fe041c1d28e671cfe165c7c3407580161ae435b85b100ea01e42be41c99c961a4411080750d323ada01fc03f1c5501d635b86b5281100fe2a885451c96012c70082cf0d660b74a2780630392073c6bb9235004e00fc7338db50502164c03a826f0ee22b544bd80af057a15741b145518a8a392c0258e0105c213dc16784e505ba06dc2c58d6f1b6a0a04137944f00c61e546bb92351d56087c20e8b251ccd1516725804b0d2e1efc6b78e9d0a8a3adc2d285ca8a8b002c74786b90d6e513c2a285bf0afa35dc2a88eb10b36168c7188e668b97012c70085870d42172c4098ac31e9a052c6da47bf8d2e513c3ca85508d2f3a3c34b83a91ccd1a5e747869703aa010c1ce91ff1cfd1a5e1da8e9c8b17012c7008e4b1ade06e45848d528aa33aac747804b1c020b8427b82cf09ca106c6bb821f07e607e45aa454b888e0ce2257c30f05d614141a9d38502b50d461c6913b16f90d3e005821d0432026c571434d8646189a069c0790bc500ce005859d26310076005842d0105002e019894f0a9612bc005834f06a6007445584bb0982228444e853d09521f240a28550803b00cc4a7854b095e034c1a88529003a14141a68109223a45c43fe8549087a23b2069c033129e14a42a584af003a0d3c1a9853d0952049488d91390f521fec069858b087a1a5c2a440d381a600cc4a7854b095e007448a888711cd1d46946913516b11af615783368d2f00cc282894e8a97152c3d4801d0ace1d422a5c033129e00742a5834f0ea2214c8b9865d22721a5c88d8125095a1af424989468d2f1efc005801d0066253c3a888532272244434b47bf8066253c005854b115e1af63df86bc8ea3222c00e800b11660c3c019894f12222202005c9230a96255c00e87510a86002c2a588a706220bac2a888c382120612453c7bf12b9220600e87e385d614143bac44715c11d460ba894f0ea21af22b3c3111591002e4a7800b0ace031c3ba84af0a361c323e0c5390dc91a5e1a792bd0cba12b4092911b114d18be2c283d48aeb0bac317401d9206002e2ba801d001606d2010c32311bd002e0058567003a008449388328c37149c0c545798de61f8a2b7c6fd1be915361a090231dae06e482f44cd8682075a1c7c1bf03763b3a1a6c34d090d0d4634b84c10966250a005c00b087a05dc4a78173110103162828548802f2abc8df400b86a21f041a6834f07a215e42b786170c360e541a7834d07a6372c001858b0d22005c266893121c6434c351859321fa002c1c740178c36162c1a6834f07a6372c00185790ade185c37e8017069a008488080c50a9a230c79749318af215bc30b8930926702bc78c4931899a440222fc45f21d5186e0bb861b129d24b618d8625019e290a495c04b1bce11d46fe492782e6036a461c1f9118524261708908924700cc4a7491f862e0e4a465d12b2001133626689569103220445388cb019a210248dcea70ff9242602582188b9f042405381568acf15e42ba862d0066159c2e789568acf159c484803302f2115c28e87748acf152c4ab8033129e246c2b386f301da232c9798880923700cc22b89089223149c29488b29217012c17082cf04920862484c033129e159c25788ed8b161f0246fc2ff0de60d0a2c5c34f069a162a39fd17502cd0d462bc856f06a20d3439f84170832147430a458b87a615d42b7834f069a162c1e848dd861e2b2245ec29f05ce23b47a248b985f60d0a34ec505117112be257854b127e255c3df869c91770b9c2808cb091730bac65843a7874e3b9a45bc30b15d122663e887fe911b0c3419a4887854e0cda43dc43f0a911dd60a7877490e70ca49734863819e210242ac76122e24bd23e4c54b115d1dd635a929c8ea30d3c1a985c88e7b0ab419b4721a2b24c522bdc70b004515461a683530a36120a2a6d0d707ea3cba155c437143a1d4a0e0c0cb063235b20c5c44d0a9100ce44081c100661f041e7818b03821f042288557003a0aac2a687451b311536359854c85571acc00b8fcd0a9907061a8818b0a2e0d340e084170042005c2a88611017907062ba818b0d6600cc2b7834f069a070437d85df0bc20f4c0ea8721003a005c7e680828383034c488818b0b1e00cc28b85590ade0d3c1a683d300e6170c2ba8177011e1784348886f0af6070448182ab11bd070629d81c10eea44e44ad888126d6229a2bdc5790ade15ec3a8458f8a2e14e4378855888f709248d7418b81a611ec4ab4033869a0d3c3e083d10aa6155c1eb845101a615e42b7801d004210ec3e486b30a9a053c1668df1010644bc30b8033031607c40478863111a4cd40a7834d015e163c6c3873d1af51f261a6834f0f820f4422883d7004210ec2a5892b110e02bc2ab8d751aee15323e0c0d31221163e0668898899b248c2ff88ca881714dc25440d3899a0e742c780d310aa0d341ca840b10f641b2266c39510e6163c1a6834f1c9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b431c82910ab9139e18f81e30b1644c417d828304fa0b8c1d0807100c60d0c2738557269a2f9a273c1e30b1644c417d831f050609f417183a109ce196c27c841500c6066402283d9023e0dea32dc31f03c6162c89882fb050609f417181530cb5162e2c585690c1e21ac40981b28f7720743dd88818e5e3b92435c58b0b2a052c71f454d8a9a21ac0dd942c90d73b2c421c1bf2035162e18f82830bf6014c0f182fb24fa01149d0835b07dd0b7630886a90b150a0e17d82dd0505069e0d3820a906f10b4122428380960a0a409c019002202fa408cf350cd64a0a406c1c527fd1fa61868c5a85570aac5b147c99f5612447dd47bf861e0bac89641eb83d649da077c3df08821d0c3e891c501de0fdc219807306aa21aa3cad36b0ee329042a5413f88d204fc25547318d061a0410546eda25615d2372c529242d1a5e176935a8067078c8c08033042d1a161758bbd0ae919be8b88c5c8a1b042428645fd8a2e14dc2ac8c41251e4a2494c804d1a4517c68b8916525b50826104821305c5172e04680890049171e36784df07aa1ba22e2c4df1dbd164e03490fe8017026c022800a8b0f0a1c6e7944a8b03181c105457f8bde16e4105457d85da3c1a2b0d2db162a349a2aec80d092a364a07dc5f1013e0fa2005c00b01f509ae005826a8a0f002c9ab44ed80162f62272c00b274910be0058ac0885b002c9b8441f8016329a20ec00b26e90fbe0058d4687ab002c42143a1801610b21adc00b26310af600587e88283002c0a042b18016474214ec00b1f81096e0058fa68417002c2be4025801600920dec53d0cfa1b920c4c0652061061e0e1875481c3010c1bb403f81c20d6c0058189036e00fc0c380e10b861ae435b81bd0d5216fc3ec87550afa096c2cd85a7053a082c6e08e411c7a2ebc8ee8e2c853b1ad48c5425b809638cc0dd8dea8417012c0dd81bf1bf6377c69482bd085e35fa0dec187197d0626338800b030e03842e1804b0d7213dc35b84ed09ca13cc1ad8189234a169c0de820b04b616fc2be857f0aba42544088f6f175e4c8c6dc81471a51096e27984f7009613b427291a5037a096a105c18909e613dc02584ed09ca46940de80e106b6061c2e1820b0cba096e25386a91971082e005818909e613dc02584ed09ca46940de80e10b4e0d1c1ad803f030e1ae435b82cf0d661ad416e8dff0b7e15f42bf859b050642546fb88d5159a30046018bfb102214c4254812523822f8c903831716460a742fe825b229d06f6025848d091e3f2c6ff418981c2161c1ad8187037a06242ae85a7212a204440b8f6f22be2ebc10581451b81082e1388e3b1baa051c6a541bd80960b741678283030e2ff201fc18701c200fc33883a10b0e0d6c0de8e2f1c9e06ec2d390951026204440b8ac31ede457c7a68baf1c7636a46e281471a6906f61ad858707aa38cc2d3820b037a34c42e285a7102620443378f6f0f6a2ebc6d381471b81082e2d3858706c242541588d311022369c0a38f6f04150f560dd841f07aa352c1b08e7687ab06ec91d841f029636ca1d0c04b09ee13b427284f31bc6379c8d286a10b4e0e8400183ef1a520f546ef43ef837e0d821eac5850096513c1ea8d5c8743012c35986b50742377a0c3c0e107de038420e835b00960eec1d183b50ce237ac69c8e6b037622fc73985811cea168c2e388131586061c6b3944f1c1d10763388ee087df19c476d41f9853e51020cdc2470121062673b82711c650386070819b0312075491f418981c2066c02582cf09ca0b7427981891a6234a40e582831a9609c42da85e30b2e120469a847518210626070819b007e072c569818903f20edc2f286910ce213cc27684a700960b74167828307de06e45668aef04e23acc2478e7687df13cc27684a707de391c71980590dd90fbe02582dd059e0a0c23783ef1c8a11e423a8da71c5e01347be43ef8d6606e457991a31d660e7c73b41f980960b7416782830bca1a4427b84ed09ca1acc2798dfd1bfe0edc0fc84a7234a016424786ed17f6194c65d41f9887a012c27b84e509e60eb428384811bce24ac20a8df707de328a0c4c04b0d661ad40c483a1000506260c481f8850316d42f141f983f21acc35a81b9074238d20fcc04b05ba0b3c14186b30d6a15841d08e8b1f86394a0cdc0e103f2107427284f30336165c2408e23050234b4705847507622fe22b0c4f309ca12043598e450ac22bca0cdc00b0d6e1ae40cd458b82ee1c0a2b0ce2f076234c220ec00b0d721adc16782dd1f1a066a140c04b1c0e377c1388e2283f303840a581f9007a151a0fcc04b059e1ae417084f709ca1acc27982170aa207e420e839105011576025855d1bc637f41398d9e8503012c16e82cf050213cc272848316de24ac594855d9f0209c413a8da68aa3165430a441d883a165c021848506f507e60258ddf1ac607e470d4545998a300c75e8cb4844316d40e693fe81c3385c01f8551009637cc6a0802d1c7206e40708dcd0442157407f42219a8215141db8e8281c3012c6f98d41005a38e40dc817b059e0b74110903f1f0e3a642bf86990ac20ec472b859b21460a0c74b86a91d263a5413892690c7223842d485eb01c1158674c8e390d32012c6f982cf05ba0a0c74b86a904e22ffa110c04b1be635040168e39037239bc02c8221010215763988ac324d23a5a110c6b30d6a) (ReplayFast.packedGroup 6 0x2252455d17111564b6a48ac175114a245443f4bd58c3e19743e04b998a6e474a540c2b1004a0dc42414a17892636b248ac4451229252637d80ec92830de44844915861e23c2483c5bd051523c60668bd4918b252446d8f8f1281219e358834b069214b493f8da0886305d421888a490cb0d9499b84e30bf6160c79d47d7854e33522bec6c30bf64cda218c57d118a10c43eb8865087a11444788a1711ea14cc0668bd505822fea432c57d118a10c42c789068faf21a450b8888886315f41a3834911e2163c378843d08a22f9c06688710a662e644338915106a187c182843110ca2a043eb4be7861e2f561a383490a66295c0b348f192b2231643f857d118a1bec06689531c32198447848c597f214d41a38349118a10f42288be710e1231643f88c50a6a0c7435892030ec2142c3cf48c58afa2f54076887f0a2e156429b84eb09d20c740bb8c03118a23e4793920298070d94a1a8f3b0296480497b4bd590fe14d418e8347069203349018765238a2f542194bf997f221fa5fdc34b0692143c3d1875327b224025fcc0cd0a6a1ac49a287610a1e1e7a5f3c0cd08661f743b4934497c749d41fb48c99bf223225d7c34b069213743b481648afb2ebc2be8bd88b1714542c5490782ee241a5ecc17712012f56490844110fd2ebe2998bae977f0d2c1a484dd0ed21d740b380e702b515f6288834b06921abc29984dd0f6615f23f7cf3f0fdd2ef629c86f50ab12ebe0bb8885120a0bac7ea4b998a6603441a38349087a10cc3ee876916b12df629f929896ab033c0668a4c964b16f40c44b15885a05c24e7c097139d24b621f89ee89ab2bf426a892c9627186c587d1c712351e7e1a4834b0f3d20ee17c883a961318141054b038486026c9cb4375880e0dd21a9c31105da140c19986990d3e460c8b942bf8a92149c2948ab909822a7a0fbc2bf03ee0d4a57ec31b088e18941c94af7861a2b8230dc5010c35256e17f851d12b52bd6249848f1fe12bce81c870895e31bd43e0482f9fe2123c7fa43e18b6220bc03c83e095df16c435185de95db123c841442988f200dc2144aeb85ce456a572c53723792b8e33e91ee909b0b5427786ea816b02d49618df88bff0bdc40585ff10990e36186850511420cd21b1c38d06c61ea256dc5030a952456193891495ab0c944a34acf88c24caa566cb6319c11c3e07c805b0e1d2b260e285cc8edb01c493940ff81fe06e43b645918b2200b471d827103724782416c81f105910a607c8428958701e43564ac18d4e18dc3564abf8762483a55ec0f9052204c255dc3110a4e2b92544c21b0eae1062536c53d0cfa1bbc19386e88d0b04443424a5d948e44a23c5c2e70f15218e22388628413012c104472f874a1cba1d9c3ab076520ae289882a9487146c8a3413f8a7e04fa50cc2fd1e392426289928887c307541f044038a3a4faa170c2d305c103ee20180fa859f0b3c4844a118c1245fa4fec04b1bbd14ae29593a88f170c2c3c549df85e22e624dcc327286110761689132835b16540d642e185c210724bdc53d047607ac398495f8a7a1cc4374495d85fe256e37986ce92af1bbc3c3494f86461bdc97348358de220d24a3c6b314d9250e0579224927f0c9c171493b862204a249bc259177d1a76175830f0a521a7419a80e7227924c6175915a830b0bac088818492570bac0c24927858a04248c4477585d61dd2491c7ff0a9502c629480b092370bc45b149158a721baa488c30f1901240e37280cb22e923b6281869691cf0a94199450d85d6143419a48e18a16449a46fc2eb2705237638c88dc8a1b1eac286828683e71ea43d5879d22e207cc92948d58cda0212459c29f05da45ec360472185da0ab439087f6915f140c67648ab82124a3a453c5270db522863d887a70a9522763d491289117195c2ba486b8d32406a32dc2a320cd16b614f83368b1711442ac455d8a7a297227cc6a30bc10e866c2833685bb16cc91742a98886278213ecd95131903ce07982fb05b609f4142428389de13d425340f385060c7c9d081e301e6029c16e82a92262066402383ef0c3e107c1d0903909f205cc282855d0a4e0e4c2a482b712351576282858b0ffa15740608c648b1715242a592388abb1fec3fe913901822aec9b08a0c89f305cc2238971140e08ac50243a183c60a0c079831f22ba0aa46ac9131008e0e82273c35b04890e867f4881323cd0b760bb809713fd0aa6079827d042a0a1a079c1e305f645ac10b83a10eaa49cc07941698c221c0a079c31f0506457417d81e30686491c8b581690d520b740a484ad01e505a618f93290b7e44ca079c31f05f6078c10b916b032e0a0c8ae83a123ce4e8421680c904ae03cc4b889c112fa280c4fd82a902d103ce0bb8097088e0c7c0f1916b0742479c06482dd00e605dc04b852501e61d0c3ff80c485bb0a0c18f82fb03c6085c0cb93a122d60e848f3842d248e167493e827d06860d6c95987550ae216fc27c84e707b21aa406481970b3a0b741bc86130f761bfc0a681250aba112428290730e4a2a222aec09713bd13e61a693d687430bec0f1831f24fa00cc1d044e78aae115c9b68458874301a4419427d83c60a0c17d831f04fa4dec6c882e284fb0a0c18f93a103c60bec1a1804507de162c8988199031a09f417183a100e2139c8e783951ef61a4435181451c0638347128e211b76)) (q (ReplayFast.packedGroup 6 0x472a089c113129a32c449e41138582044c4aa81fb001a0014377895704d64c4417288e911ea07e446b4113929a14944a6850506960d241a287a305760eb43fe917110ce044a1d6c94d0a0a1524226887e868b253428287530ff6219c2a4844d11090b064a6850506960d2435782f9068a0eb449082c10a461e8c3a987fb108a349c9ef854885830b0443b43ad929a149417c86af129a14141a583490f4622c43a987fb108a042469385490d86029c21e85fb25610d162ae800c83f71ec43d387ab22e21ea48e4800d000a2534282834506960d1c1a481fb07e6255437780c71abe21cc32e83ad0a46125c3d1854911f22fec0928e7d1cca415407587cb266635421d6c00d0dde21cc06383290d2200141d6894d125e23ec625911d11b623140848df50606147414385ef0b8e066446443f38f522534282834b06920fca0fdc7ab22e21ea4006894d0a0a0d2c1a4855d10ce07ec1f9c6af0a4a1e8a0fdc7b10f4e1eac8b88005129a1414482894505d6415488e85230972029c0848549122e10f42f6892902272d8c442400d83f62292002c00503f605cc4568483129a00344a78a4b17f1003600281fb02e622b4241894d1136146c4ae40058d5e120c0fd894d0a0a00140b9894f113622a423084c5112a1494458879f02121ff4a1a8be6800b00140fd8882800b0be43578483129a14142b2800d000a0d2c2af83490a4612ec25984b9116213743d0879f02121d7442787fd1a4e18d43618549014e10f41f985670dee1ab4353807b04e6044c32c84a31061159e49c89250bda244a241c1fb075a21b2160c94d0a0a11343b341fb929a14a4282834b06920b040fd86af05f213743d0875d109e18d43ed893485830b0435781fb83f62552160c2c1129a14a42828349069613743ae81fb021222c492c811f11c50b064a685050a520d241a584dd0ed221840fd848705820adc17c8baf024a23cc7a2894508c214f48e9814d164a12a2160c48706920d2c4a685050a521e8442781fb058217ec9a1848312520d94823891708c212e44a24483929a1414294879f0ffa21ea160c94d0a0a14a41a4834b09ba1d740ad80a723121e7c3fe8549087a1e8442781fb0e8e0b049a1887b12510b064a685050a520d241a584dd0eba056c053879f0ffa15240fd83f312520b0447a84830632233c23d88c11d4621c2241c94d0a0a14a43cf87fd0a922efc43842c186920d2c4a685050a5213743d98f0683f7159c16084610a3607ec434843198824c0c367853d058e0b34375930112bd07ee1d6895910ea0c3c2b382c10862222424191390f5207ec3dc88908907253428288890ace14f418782c108c2146c88d812523a64a6444981fb0f5645c40ac81090906225e592814c9127118428d894d0a0a224444387ab22e245940ac48918a36491446848898dde254a43ac2c10a3621a44ae890090d30eb44ac44318a360eb417582f108621bcc92288e48863146c92288d28583159c0af843102f221844a782c110e921861d682c11111159e4a6856705822fea2b3c8610ace254a433c51b129a1414377895718820b1c17281590212121c242859b09d21ba437585ef07a921860af8a4b086205e22b3c93d09762532160c94d0a0a111c16043ad929a14141a583490a4e4bfc42b87610ffa15245ec886710d2146c1d68567129a14141a58349123a1d7497f87fd112605cc92288a91122131492c889502124e3444b861b10c1224e1d68567112605cc45448938ace253425d888382e6227a434c56710d205cc43383ad129a149c282834b06924bfc3fe85490d621e84427891d0eba22a445684c505f222c469393df112a0424748889690d32534293850506960d2497f87fd0a921d8442b8bd890cf0eb42b3894d0a4e14141a5834925fe1ff42a4876110ae05cc5ec889a875b159c1d6817310ce0d2c1a4894d25fe215c293865d1b5a1b6418b889290cf159c37e86a68fcf197435343ad875a0d241a5894d0a0a149c35887a1109e24743ae893512aa0be43f343ad8ace2534293850506960d2497f87fd0a9210f435887a1109e24743ae8a4b075a05640ad8109014e219c36193df0bf64624434874702e6225a434c3490696253428285270d620eb497f87fd0a920c745df887e90cf21a4456831d10cd21a60b9856690cf2534282852706960d2497f87fd0a921ac45df8884875b159c525894d0a0a0d2c1a4852725fe215c15b82f105f20bd436c88e3119a19749418d5b1e6a1aa40c688f310ce0eb409989448acf2534282834b06924bfc3fe85670a9621a22b3c94d06960d2497f87ab0acd21d64a688750982220a48ec94d0a0a0d2c1a486b10a4e1372464c8c9123932d68de828f00d61f2a658c4b31269329e33f8679041522c61a5834911610a8e233936684f70964151827a994718343694c6d88c21504255455d82761572632d0750835317634986c082e31c3401141418a7e05040b84c038dba1b3a44dcc031135226644c8802987b1f2c5be806b014610b406e4c03898222a25fdc877096621d25fcc89f0966226a47cc8fb096623e25f3c87b112d245648a86da929b10c44a648f186523d023f7c52508650b061a58347069223c4066853305821fba5ecd2d1122b109c9a2443188622f623b3c34506921d9a458d2db0a2235f2436c173116110c6218891510da10c448a817501fa) (q (ReplayFast.packedGroup 6 0x2c565f68c871a4e277c58a4b2598d22fac75e8c6e951332245448bf6962b000c0538fd895133af465049f5962a27e23a0c0bb0e822a224d9c0c7246223c231bc63721f60ebc1dd90d7164a3bd2482c55d02761c2418288c691e723cc4fa48f5a2e2451448288f513ee312c4d94b15936a3af45064af3935e27cc75e8a0495a3325426284bf18262bac67c4aa991e21a1a10fc2c705a6087410f818f04a52a860a891a0953719f45794a6b860a328a52dcc71176a4f846564a53999632249f08bc6948f19f44a24a45860a17442c086d29193232405c80249483404495a821e941710fc4f549a585ce2bda4acc03923ea079c10e4955a22e152249fc6b503c624fa47ac8f51f3e33b24a9c5690ada15ac1318f4e929b14a464b4945895a24f68f792310f9524e613092d6926b2d547b8492f8bea2b42457c8af1535194e4978bf3193e194c642492fa15e2fd43248bec9253113463b492784c615cc0d94345868a2672492c9c3098226f2490c9ed098227a2133c9c304ce269248ec3110ff64edc40241f9937626f44d281f91bd1245e2e5814c92271c243534905939a27546f489a69203282c26089f891f7138492548f993ae28345058d2f13f123d64d88de913e923ce5048653136117e62fc820a91d70b6473848e98c1e182410548c991920092472c50309fe27da471c1e3048e085a46fcbc111b713045ed41078c66041c88143b38096500a1d3d2ed07660e9c86448d78ba2175c10548d3864a2c52468c4670955231e6ce88c7100d08be1178c2b089e3bd47d080e51e5d233e2308ca7119b0dbc8ed48c9853a46aa463c60d0c0e329a462c53f01aa2314216464188ce1902462c469231d226644c8a8e915b04f445648c199ee12fc66148999132152a458c4610a32464a457c6530c922982456c137004922a610b821b0b2a442a418c06b00490d264fd854301e621dc07684830e2a0d2412492368f430bc458c434983ba150c07989fb10ee03b42418457106107760b9871481e721dc38a86ff19fa03cc43b871513f61bf437981dd063e14141a0817316ea341c62a8aa305ea1b4497741dd8a0a2dd49778753115205cc55140f390ee1c541a0834902e603cc37e86f31546341c60b8d0303ba31521a4c715068221dc37e86f30dfe27ec0b98cfd115a141467e9243069222a43fd87a10a9122b6456861119fa236468184c119c922b667e92430906141455185490ff622a689c88530dca2f345e89255172d196e0c6937322d50d263448aa514d60d2432d8a5a906327ec41880df1f41120e2418cfc8f43111c67e473f819a1cfa38ac9fb191a1c54551830f11be1e82452c45106ca0f4a38ac1750e29227e5f783d48557033c155489b9422082a44ad1c70c350e8615383a08f630f54945471599fa27ec64687b110ee14144fd854b0ffa45c49ec9039199d0026004871491270ba48b048918dde2c9a007c1312296003a444c3110a0a449a442c677085d160630685808caf195c4434883a31a098a3cfc6230c421e7a43fc2f102b5062e37291390ff614a4280818a90ef07246824875a2e21c763fe854a839307240bb871c90e31a9c56986ac90db204c7e247f78bf64f323edd18d180d1e9e1b884868e3b07244fd8175191a0bb4551830f0fb5072638e832d03911c7638e81c90f4e0c2c62947a793f6144404b8c1505da0cd434b8ebd19021e9a3d8d2f316e91c76646871d061631523d3cccd0f56338c2fd91711a4e4b6c05389268f3f1e7c90c471d93f60bb419a87a70f6107260e48c8d19fa1c744fd886d088e27ec0b987f70a522a8a3fbc503154615243fe8d0325e245c48a284c10fee231c59b83150f6e049c0958561167121b64fd82fd0492157e8c2855e8e3b33f44fd886d02e6111c438469d8d3a1c72438c503154614a42a487fb25e644e49b08b3690db28640b986f7154608ac683481f903e21ea3d3c7a715b521a62a58a4126c1078634e81e090cf140c2a491bb1015218640f861a905b45c49bb47778dca44e43fd8ada8ebf113c97841c9991a05cc0e489fb0eee025c5e48c15154233fc8bc875f16b11dde4fd850317962a8c3b8c7710dc907260b989fb105a341c551831d19fa140c0e4844707251d9e3bb8766905b27ec19186f7004620b43cd92a69063033499d482d954614a45e58b7510aa485a1a4c3491551207e3fe917127751fce2948a450dc91fc611b908e8acf11040668566840314c410047db866a1ea489c87a1a4062a8a301c6030f3f207c3b3470f8602455a002c0050e1d158600285608e2b001438a400f800a003a3b3c0050fe11c7600287f28e2300148a7469d800a1c72345c533019a0aaa13cc5090ca609e232cc51508a22ef22f6d1211a4d159e8ba93448acb0f442de92328abf1ff456d44dd814e0b12257d27d0d15128e9df8711155a098a241c44d199d0fce22384d4875b4864416865886971a742574349954a198453540b58bf602d21a3c527087e0f7c5ac80d10c4a294a1a2c43f0c4a454a149c2f922b507ee3d4884506661a7c45741f9a37621ea089c31d0d6244e442982930f39003612480f2800b00344a681130976001447d82eb0a0a21dc47581fb0a95003643f8869001a23c4064894d068e0d240fc41138226254a160c5bd196907ee52387b8822721a40068113065225341a383491e82032443f81f9888e) (ReplayFast.packedGroup 6 0xa2614480650c8f118408f8f350276439444b8b7c8513150c144817888670c441858a748513111c282854b0ffe1d0c144826d00c90a2632382eb0a0a152c40287b3111a1ff48b893d90a860a243858bb901da236c32842898c8e0bac282854b100a1ecc3fe9171223a042482a80a727b201942a1828908661844446833506162e748d986bd031a2b1a219c4330f72310a323c5050a9620143d982eb0c8e14142a587fb143a149422388728ca32f145e383531785191e5cf833485130c043868d5f018e1a0c4ac91f10512094a2e4c5b3095915d647884fd844e2ab433e91ef06521ad40a783010276291c25693d30b72037414e865523ea026c475870e886722345dd426d864a1d3c09d8f41085a032408d84fd0299099e52286a882b7192466c411194221cc2032c11113a2150c0bc806504da1184088815b0a36507413387fd22e2447408492fd027617241e0814c84cf1494282887b13d5056e0ad826d08c2044428280650aea19443fd87fd100a28748b887b3223a16b41338109019250dc2e4837f0866191c4f744338a4a0f7c21f84328ca3149443d8a050c8f50744f6864b116626ea2bac15b00ca09b408885050aea1ff440287b30b5a21822bac52510f650744f544d5a2e2312c4f9426d8222056c4f98c4b22e21eac2d689c082b726bc088c0650aea200c088815b0a0a152c3fd87fd227245c448d9259021250dc53c93611859056e032811108c2200c2ba84470a4a1414178854b0ff61ff44298a1d22e2451448d925902b60424a1b826d172645e463d851b090909b6872865d10e630b49628b8a8223200c2ba81110a0a152c3fd87fd227245c4625883b26c230ba088c8030aea09b4282854b0ffa45c48a28c4b022232148bc9039190d09b62ba88030a4a111c0f8850505e2152c3fd87fd143a45c48a29259189604440ad88f7015221cc81c8333190e135436086470ca209b461786b1062e247c3ce86210c461d9a3f7c0c90fde2df2401c57517e111ce282852516c602bc1ef8f01057611cc40148c7885e25ea2bac5050a9620143d985750ffa45c49ec88c700ca4474084943711ea16b439e8c4491eb302c4438be4918f15d446385050a9620143d985ad0ffa45c4625873d189d231e2ba8c21098230423f7c37f0fdd15d6223854302f223d403285050aea231c2a587fd100a45c43d993d9189616b481c8c3e918f0c1409d88c68aeb1414292854b0ff61ff44028a1d22e21ecc9ec911d0b5a04244829437188e2db4439857518912416282854b0ffa45c440287b30b5a312c3fd8a1d0a4a21cc5758c5091eb150c0bc85050a961ff48b893d911ea40e460448f58a0a152c3fe9171223a04249ec87fb143a214c29f852500ca04ec43988f508c2474ca1a865d22e6303247ac5050a961ff48b888050f660bac47a915b051523d68008c2490e723c4064813b0cfa47bc256861f06fe10e2032c54300ca141443989c9134e110c29285490ffa45c462589cd24b204248a282f1100e27544ef866f0a32121c229866b000521ce03282a910e5233e22189a890e7150c826806510e6233c4b584c512e5233e467806510e6150c47a830519e2118428d854511e21c2c36748f58a0a14942a487fd100a23d43d984610b5a1514133c8f104ce271a467c065135d21ce0328505135e21cc40385250a921ff440291710f66312c2d689bc90e714142a185250a921ff440287b302f216b48b88c4b137a21864e2855d16da15d44e3483b94f6312c52a480788c2146c1828a43100e40e487840658a8601940bc47f18176232231bc4ab094e04f482445e9919e3672199cc8918962fda145cc29189633ea083cc75029901962a18459088e019409d828b1b3a2df423091a90b7a15144788aa91e821c2c2b683251dea177c08383bb21f50a2e0328c950a860194199828b0e1603b42f48b27064a15147a045e9860a13843674545827614fc872890709510a2e032833311e20c1409d853f128a1a04341828b0b0212a427086d28667111c2a1850506662b4428289310a890cce22c870d027614fc47883290dd21a0c06389b30a7e12a427087f10c6247d411383330ad60dec88c4333844e0ccc1bb85e880cb111c2a1845900ca11844828873027643945be867f0c6e0a2c9e5810680cb150c22c844700ca20ec362903914a6060e0c18a5b09aa2e8241dc505164a2ed454485270a921ff425f9171228a21846438b150bf620ea39cc1e315a9019603286c5088e294c81c873894a704ec29f814f03c60c947a089470ce22ebc60f84a88e7314145298b368d8b1bbc4394065888e150c22c8bb50e1204ec39c853f00ca12b436284a90cfe23a427084f108d2106c05d88d31582041a032c543176a1c2409d8bbf18ea01940a647398a0a150c22c853f176a1c2409d8b39064a3d0406b8bbf175e12a432e846911a61ce42a285270a960acc95e47398e72010c2f44bbf8e52211c33f86a49673150c38484470a0a041c529c4bf16722bac5294bb58cfa23c48f79231175f05ac2564b97a11e3de40748ed8972702bc63c4047808e3fa2088c91b24b204446394b8b98fa246c5fb4b39980a4f845c54b278a0a32a45938b379262296a479cf9f11e52c9e2278ad0866730ac1758b9306661eac8b89145164e33b494a8cb31bd22ffa3f9c44d0fe521866398861190d2c9e655891b1801)))) (q (q (ReplayFast.packedGroup 6 0xc7c124800d03c6253c8f3813d029a31d412d84ef159d0fbe411876087374f0c02fc03f004e093402f831f073605cc0e285750176223c0f18b0307dd15d617e87f908f6238c3048ca700ef01dc35441c5863e00340f1824d0dfa0bf40e288131fd2005465e834f0bb217ec30980530aee098c6f641c5863e078c12682fd08f64cf447185810c260b8c2bb82631bde071409b814c87370c7c0f1824d007e0bf441985bb034a0e6c29080bb017223244568473024205344748db1240d14860f188e3006646ac0c7812100490e6e0f1831f001a093401f86fd05fa105422485d900ee0e6c9034449997a3f3405f86c705c5105618f81e305fa11ec2c0839b8736184a02fc027049a0bf420a841f00be05cc7a49071038a085a20fc02702e609342a18459088e24d220ac0271f46107c013824d0a86112435185d90ba615d405380bb017222b40a688fb0406116408488ad082a474c29084470a0a4a942a4441586f6105447491770346048a224c24d007e0bf471f81d7197a064422480b9040e22b40a6833b08e623240918071253212b4277819688e705443b94449849a15d220fc027049a1bf417e86470bb21d9c0e9841f07da453410d441f8c8e1d9c2e986a3004e11242a1845b0a0a09344a78173010e1ca420f84ad149a04942394767804e05cc06f8543004e116c1268eb91026191c35184490ece211c2564767804e09340b98505129e049420f84731499191e0138fa30a86009c22d8647010e1c3e0a486ec8c8f093475c88130c8e1bb639590630959191e8e086a884b70c7c17e88330c8e46348c58ded04b5191e18f81e323ce20cc00d88828b0308742ce82168aeb116475c44fd89e61e441714473819a1c9220fc4470642032c7b8432187e62ad2136c4670f224efc1054237889a2ee20cbcca70c7a4efa0c1c72b0d4616d442d84ac80cb0eec1d78ee680770f7c06889dc804f150c0bc80650c8e009c01d80f199321304641403b804e274411b83eb030603c4032826503e2150c0bc83250e9e06647a081970236324c046804308b2111c86b8fd3000611dc01d42378306009c03285430a0a24a40bc823704d90ad617c8472851303444a641838a8601940c185750c66284440387b88307009c0c189d0843f47ac10f84e109be19fc15a86a5070a0e244234183804e060c1908c9c830701942a1857481e303c403285430306099c386418381e201942a182890aba1e5a078c02713a203c40c141998a7e04ec46941838a86019438486b303061e5c29f8325274204ec9cf88d281e306640c185430e1a019481c8505004e24a435a83272742078c180854302f24c6c478841f019210b48aa8197048e39a405380f1046f1d0c4914199830601948bb87c30cfa10bc9b2806503061f0c8bb842f03320c9c0f183010a86116427e860f0ff2323c7348219017208dc0a0817888e7208c42b4321888e141429385490ff61ff48b887cf15fa2e942398ba284cf146c9224183804e27442a181830e1a40e42a1818300ca0c842a180650e1605e4478870d0e161bb434087fe830701942a1874f02f204ec29f931b060245dc2ba86470e1240e40c1826708ae19fc35185810ece1c3c7a04183804e01942a185750e1240e449481790c8e060a306c30122cd107e29e86070c1a107c398823a8d7b13847a14651823e50da276c30b061a265a144c6510e11087e2c08df4804f150c0bc821f064a01947a081e3060204ec3a7853f11a6065c01380bb0466085a10fc289004e13b43f8854300ca22c40bc813b0a7e18cc508880719e2087c25484670cba141434389010d7a249442e82a5054e10f44bf808f025d087e144854300ca009c45884ed0fe218cc508880719e2197498d81790b7a0e1c10f88e904be1af449282a5054e38544bf421f8e9e0c0410f816d044e401414e819924fa082a10fcf41119202ec10f480795362b0c65347f18a8601944588179027601943a783010a86439425684670f7218cc5088cf1070a4f4c474820b03320d9c80287f127991ee681c891289db150c032802702f222c42ba832902761d3c98d828906021bb4340868311d233c43dc84ed03ce201c129821d043202e41d98916900f06341438109124a0c2c49547b996ca1c32376cd5f0f721c322bac57502f1009e013854300ca191c0bc46bd92021bb48b94345887e27c2097c5bd0b620f6203ec2eb1185009e35e85430512115c1a28a0b0a8605e4032813b0e9e14fc469811b004e057c144848d100e3f4c8058cf101f20e540468ef500ae04bc03e480780ca150c0bc813b0e9e14fc469811b064a3d04180931b03c649f4386870b0ffe200e046814c8fff04ec2a2894509c21a0c2c0920c868b1af4144850512421ffc1a289008fff150c3cc8178864305e409d874f0a7e4c6c386870b064223c43dc86810d061604387c2271fd2089c180920d09c212a41c39005053a0ecc38747b9827647bc47d84ad0b7247d4906476785a245bc14290dd1e651af62a1806502f204ec3a7853f0d7a078c19288d31e82046c64982331eed1af62a1806509fa0a2428289eb068a281a133c8fb04cd13f68bb817926361ad4362867d11e2147c8f784fd085e18a4462811b275d044636e81108cab1184253806f23a513b64788d5f018e2ab411384ec8513150c14481788ca345dc46c88070a361604522867f0d51) (ReplayFast.packedGroup 6 0x25340648833082a1c8c126879100a5093627e877284530c7c0f182fd08f6242c5458c06843b014c3c88d90832345140c8420992e6259496c897483f316cc25341ad91ca07e44e241a996b2267a0c7c18f2785064694f882c831f009c126818f009206a40b98313064606440d6818d254506b60768049283a2bca0d4c027049a063c024854305522e320c8c971133a281c1a389ea831f009c7d1818f011e06b40c780270a86064410e86c683230cec395824d05fa14f493187d504da06a42ed81c705161f3a0c7c209035a150c114818f03061b1a0c7c229035a009c2a184cd0322063c363872b0c66284465393531192007c45686ec8453009c19d872b035a09340248543129e14f493187d504da06a42ef8687045233c2145c2f30c6106b60d6820980c61c3a0d6c1ad0e560124505854308ae1494013824d05fa0f642da81c7036a01b42828813095a05342a488a90cb6197408487fd0de645c40ac9259056e35944da41ad8092282c2a1845713c21cac013824d041219fc14581ad032215cc10d428b86f24adc1d342098e5601240138183099a278433583a680bf1fc41044049804e012450c93c300920a7402f802705a605cc06f82fd049a0d0c191808f02e603b46958b97014e103421e8b07031a507414542d3804e0bf41268049053a05cc06f834305a20b4c56c87ff100d0a2e282828a900f037c2a18459172d1ffe0a4814b010e4b5c464429d804e01240b980df0539085610a84ac8ff3179c2f047bb871e3bda323c32312bd0bce0f3937c80a305140a48051115909c6319803925c905a613882f28093150c013805f00921eec09081730492078c17e864700d23f1423d858102d21f3e088834c8c8f150c013805f00921eec12181218d8e0bf4124831f106604842dd81e30c8e23a423391e70eaa04f4258412183c62b640904647849220cc2dd8647001a0c7c0f182fd08f6086405d80b9115a04848f387550342006c25884f512a504860f187f9034a10bc09088c8896314f436e84b08f77009c02487ff0f9e0924006817303c6017c17e854310da115c2238c0f042e378483987ba8fff012401388330f9e09243dc800d063e078c02f82fd0a861c0c4a3918d04c62a2c01947cf804e012412487b9001a05cc0f182fd0de624fc3e7804710da223c2c087f1a17e098a3e7c0270de6141402482490f720bf449f853d001a078c18f84fd02e6017c2a18833082a115c22386dd0e46029c3b9851f23a60514243876706aa41cc94b88988f77336c68c8ab10a021e52023c24903c60bf402347b980a64cf43c8c5fb1f31193e3278a9c809301249e147738d6a2022343c5951615179e1c285b10959116e233840e883f15b42f34283837e3b52024c0271f46012210ac4670d0d0126024808f083d01260248215004e017c2a1824d04523ae4a0e8458845302ec05c88ad0e561dcc94c42158092009c02f854308b60cec12682fd08ae3ae4114851b10260a0c10a86d28453118411487028ecf11840a28101090e30e4253445b804e09342a1845b0ae63ae233fc011031e06d42da84cc809319fc047804885170afc3fe91711a4e21fc14583f3172119fe33f802700921d9c0a681090f221474308920d18ea1bb23c8c02702e6017c282854b0ff61ff489c91710a0a056496d82b7240633ba3b3c13d026e0a0c0c788c8809301242a184588cff01242a184568aeb47042544283899a17540da426d8a7a0cec12682fd099a38fc0c887d5022206a4141826c8ae7204c01f81b50ae616d419d824d05fa32f42668e3f1f9a02fc103801f180d0126013824d0aea012433f808f017202ec456814d0dda0e1c63a83d3031a28546a1467f8aea009c126808f1d7101262ba808f0aea009c1268eb90e560f4c1ec80490bb60df22bac027049a017c2a185750cfe1d9c01e808702922324234867109521dce29e86c68ecf0bf4338808b010e05240a588c908d24b5c25482d909be13ac52084168d8f40e4381467f9d72029c05d80b90a0a22b42a5814d0ffa04249fd45758aea021c38785758ce2111c013824d00be3ae48898813036a418c2da87bb053632fa114c53d0faa1cac114405f804e0bf402f8f1d0ae9011e23d8047043109b613684b08283007c00a8aad028115d602f857526d24f0a2bac4470a8611642ba805f211d191e35b88e9059d15d6013824d27850a762a18457088e2d547d040d38cfe034a0e2d26d094d017e013894f05fa017c14e81e3001a092418f85750bb207143098c0f0c5a50bc7e2918b00d6019c0d084ad26520862316c24903c60bf4950847a8c27176417e85dd0ff2090c5088ca70d5107162ec8249001a078c17e81c510da11ec60e8216838b17642ee81c5011e012c26645d9863e092400681e3129e0bf441985bb089246348c5862d09ce00cc35c8219017602e40d088ad034a023c239c14d08e62322224c8330b760c7c124800d03c61bf44a782fd082a204c8c6918b0c5a139c35c821924e611240d945d3a6862aca2bac173004d0e6e15a86da853b0a749e143218642293214ec05f004e150c10ec24d0bba023c0eb8191197a253c17e86330e560f5c1ec8457081228442038ca7043a12b49e981370539096e27a84fc80bf009c01f805f07360bf4124831f0aea096c0b9800d03c6223c03489270e8a0b8a2bac1e300c60244020940084b7)) (q (ReplayFast.packedGroup 6 0x9b401382aa816b0ecc1768505065a0c3419a87ab228a280c0fd84bb0e2a1e6405a43b394120ecc4c8850d897609b21d9c30d065a316c49589ef0976131426081090e2a2794a1b89f68557148c17685050a860cd457087ab097612e47af89e30c3a3ce44f640b591f20ecc08f8461208e27c2042c085016a09b4155850d132a40e41148505133613b44cb89a3082a199a286c085016a0aac4d7822905d609b44e08a071b42217c25987b313e61d0408f935f12f90aae05a826d010a0aac5c79039045208dc2828b9f1736199c5ef42ab84da143429182eb07e6309437780c701da187c1558c088a1b09b481c82290a1a4f8466f450d85d64f844468d61188502d6286899d0a1a02144d78303061a26340ed87ef0dde4b746fa80b513d51fbe1758a07225224ac35887a9021239543ce46678cda3592286c085071a0cb4286871516364bd48b887fd0a461414893854909660c4411b8bc104d62f7a286c5050d8a2c6c5cf912683232284446408583221432024c3110a060124259844d010914364ce850d04da2f745cd830b05da140c2918c8115c223b45dc84b9096610f42fd8bb1266e2f02286c99d17ba2c6c281912706162e6a0c8c7ef04da06444d7830d18462ba4476843d089e11342fd84b317fa302499b8c1083231fbc1868667140a27040c8818d0a1906461768301065a094c4be81910f561d023fcc4b313e51fc693086ad0d4e097c93247e390ca279a042c2ed0a460cd466c88ed010a1ea2333c7ef04da0c3429187e2810b214c04243ad861a111c57440858b12021436d866707591fbe1c689af071a322c1868a05066a140c476827d0a4a2b8410482a91e7227ca3edc9f91b4226f21c6c2eb07191f56282854a84530ca411447cf8a96271a392c51904c519ce28886af113a04a43398b0c8e3f146454046e7a3ea15a48ca4295825a0a540b046e184b23d1409682948d4b08d47a34685860e0b8a032c68500ca1c92342c3a9076a0edc77440b39de60e8c77640ab809a0de2007c3350a160bd43d487ab227245c49a2821120aa056402d80b30156003a2b8c50b0d091226377826912ae310416482c70e3e18141ea820b0dce16bc352410d96ca1814305817f118d003e086800e85b7100c28e86b3180610bc3c384630b1a1b8457f848905b6103a0f5c3270dde09a42b892dd05921ec421781eb04151ec6377871e8ae315c431587b08f23182c5b241fd83b604846b481fc89cf0b6412f84e68cb7196c5ac47678ff21792151c6ef05451b4e18286d28dd3045408d8024853b1bbc6fa8607053a1a9a151c3271122137c97086e90c520a7210fd177043d05fe39882a282fb05f40bf879c8eb70c0c41a47458a2612123a0c30d11cd1cd628790548caf198432b4725a1a20ec47794723903a2202387c3db0b660f4a2b0c0f90ac11bb632582ad243d1b5e37a92e88d8f19f4578468d824a2e62343c237133519fe4dd80ad166519be0f480248cb744ec54b462d96aa2672309cdf9168517f615b8b628bb33d1459745cf9bf2262a114c3010dde37d45f78607045100e6a1c8038831f10fc0c745c785b20b2c14245819bf226122bacc11149630822b9c6d70ff515360c6865b0b9e0a1a1a9cda114e107de188889d05da4ee408981f7268507ee176831106a607ec3d58853228a31748b9451f8fde1f2a27ec30b061e29a2266c6fd23d512c64f592ef16cd11ce17482e713051126226886688670dac2434415889a2672206c75b25dd0f9e312844307250ece506880b13250c4e8e38312874f2acc4058a36869337e45a043478aea129a19dc44d06890c4e280887a81a7034c2f242f3888e0aa2169c447141509fe13f83b2853b1bbc44f429b860223aa149c11d0f4d03fe01680fe85171bec2fe4289861e10ca136c0270691019e033921083e70bd40f9426385f219ba114c6ef0b8d08761a0854c842f0c3c410420985f2209a0f6c325106d06b62238344834310fc63b41979bf22d4a0c7c31905110486186912880bf218c5a740498a060a4a023c3e703d900ce17890c4804f009c17e818f04920c7c1a1818f0092009c2a18121008e1b1c00681730dfa00cc6078af308c2017c0a984ef0e8a01de456806b0951017e0b98033111e303c006831f0492078c17e805f0c1e065c0d0942f042e18b430980768343463439a82630d1a129a02fc31f0492078c17e847b12161f6ca174033801a0c7c12481e305fa20cc2ec918b231a16ec22c803f11d200cc3a082190172068440688ad034a11ca023c121004e063c00681730492078c02482fd0a86115c505804700be303c4368a03042e3784839405f84920bf4419918b231a0d6c0198f990451011e0068173063e09240f182fd0dfa1124023888f10da36442c0805f042d048601386f3129e063c0b9831f0492078c2a181ad0242303c104815309ea36443a288ad285e01ac2584209804e05cc44780490a7a063c006831f03c60bf427e893f0c7a12ac0a2904715e506b6013818f04920bf40d6821d127d06b6013818f001a1bcc02481730a4a253c50585050a921ff48a28209035a14f413680c9111e1c9431e93a684db009c0c7800d0de6150c02481730a4a253c50585050a921ff48a28209035a115c29e88330dba474c09287670f6e0a6c4e141ad8092282c2828027031e0c7c12481e305fa150c28f81ad062a) (q (ReplayFast.packedGroup 6 0x1fec42984b30fb5173e2738f6106062bfc2e7888da792356c79a811911a6104c28684e48b9f05cc19f871509660aae1558c8289cf05cc19f84e7111a0b4c92885050e2a148c2a487fd22e212cc2e789e8911b111c273925102e60cfc38a84b30a4614142a487fb0ffa201442991710f6622246d08b051b02065a273c17306060c943c88d0115fe095412e84e701aa035c21686e9050e0104649433f8a7e04ec3a788d302360cfc1434197832e31f2444cc3f27b230ba441c7150a8633a463f84bb09660c442828f5f224e2dc22c0c58113950a0e141908490b305cc2a1870b10b21c5451a88818d12150c16984572212482424790ea834f18140d3487ba016124c88448598a7e04ec3a788d3023621640b982550a861c2c43d82d3246d21ee2a1870b146919fe057867e90c32cf497989c2906f25dc9778a3c8e5f042441b4681869a1a0488a872e903b1d549ff87f58b7e12b2340c3270dba1a04430434d8c561a0c1a64785846a26e2397c42f0699107636e841d0f091c8e391881d0e5e1fd208cc119085921ce3778df490db1bdc3284867a0161244875486389c24aba430c2e126410b2e16c82cb143d216e7b186a6907f111c4be483b832a10ba337d1e70cde0b6450f466f8cde479a41bc2f50a0a056241acaed213117562ea85db041520b68b885050e491fc63fe91710ff6214c28292ef1a4e2cfc6d08b888f0b3e34a0547259a4e494c4c8467584864f9c9594215842a12a2328c2fb0f0909c603782708a1b07a48d5439b940e4bcc5c241a98ada19d20c7c6f3262102c61368229010a063c55181a916ea02c44fd41a9810a08a43fb818f1546333c43b87e913f603cc328931119c9063e11481a90a02063c1cd448387d609f48b891451bf24d0c4c8439b8fee06a41148085004e120c1cd8971146e20fc559448392e228dc226848325e10e6e01386f307d6030c2a1843f08ae424c79741a9873608a40d48505004e14344f546138ac20592286c529242e1d848b884b0835308a43fb839b0352184c45880270a1a0c6429480d102ce1d841f791710fe24bd45c146138fee0e6c11481a9004e1fa413386128ca314a490b8761098245c497a8b808c27184c260850c8c27280c68c8e29170106a6114895b129e009c4588613035227cc9798b6e83530fbc26086e50351184e68b84c119e90e6e3fb8229010a1944013872511621fa4013894f156620d42928613105a4bcc4bb831b073520d63128ab48ca3194436a80271069194601386510e4b25b44318a308ca32ad44ad88370ca2141417985250626152439287fc8ca319441894837804e25d49798a3a906b20b4419d2f312e120b64b083f31479209e82e83412169208e280818e868f1cac1a3480b804e2754992898487df0be41f747f18ea22832343c09b0049184e4b783f3153d14363a88cf68907149c55a44158c26319a189cab109822a62176c44712e108a60e48b8e843f0c4c6fc41c985da02143fb81c9043e2f7c20a826d21f22e6a10fcbdf043e1054293850304da08a42a487fb10a6368451f421f882a087c526826d102643e4405421f882a2f8437e8a4b043e2f1c2598bd0882b293458d880713390a7622392f0846f105434341c9810a072411b8a4d133a09b45cd85030a463d1489c87fb088e152211bc2ed03920a745ee41c98fee0bb404286f7064622e44a782370392148c241824f1736140c09687b726d20bca241ca2712c608a49784237929e08dc294850d09061fc4405cbdd14962e523f8c5051e8a04b43b087b722e2105434387e913424bbc58f450d846e14a44a784b30907150c5e789fb162e1fa424192f0846f253c5288a271492258c3f48523046e4bc2227c11b029908261049128889324742a487ff23f50bb63f880850a1a293c4cf82ed1786112458e826d0a52140c40584b90a922ecc21e844d10ca2eea224c99f0a5211249788bbb087a113c4328bb285db0bb4409c4b304d9202e3fd91391e8a2e72286c50d0fe2202c58d86bb264a13144098821897621da409cbb90ca22ec2405c4c11781202622185488ac3016c2b08158900f033422388408fff14a489c885312291fc63f88bdb09762f2a3fbc0850f2d1fc65ee826711bd08a62238962810b08a4042817317511fa628e84cc85db0bb44cf4229845202140b98bf08947113460441e78d6a053c8f981e7094509c61608eff23dd08a60b98271010a1fa44e887f10e2a12ec3fb822919311fde3f887150a46111c28285490ffa36ac64d427182e6021413847f1804e05cc138c9d110c62d3202fc05f13a500e62a083290d6a053c0638d5f04e200e23f7cd272686029c3fb47e982e6021464e83f313a113de097868e823305ac08c41ef89ee07ba2c3d14522e20be469392db0d86029c08485fb0b0d1e6622692f08c071624301474186021fc2210c421114d09c676083e304e1199e28e861124190e3605284e483cb0ba4a0f40b583ca46aa042c085016a2672042c0b5010a0e34136861d89762f6a1d9c2b927b10e369798b1a85db4bcc58e40b5816a0214610838d0a0a0bb4286898285db0bac292830d065a1fa44958ae11356042425d84c1119e1c54a1b89ac816b0e3405a808514061304176826713e50bb619687150a4614142a184bb09723d7c4f182eb1e72445c57b42ab96de222467b40b5810a0e341d9830d016a) (ReplayFast.packedGroup 6 0x4644b881190a0a4c2403e8a0513e61abc15a83ef0a52281c96893450856109c2a487fb0ffa1e8c8b884711a2101f603e8cf5096612fc660821d1a0901f60b78283061e227489c911b024a01f41048ce51e8a313203ec67d0f860874256862b22c601f40a64283990612cc25f8c6b043a32320b7c94f0ff227ea0a1c651028504660cc816f0a0a4bcc1a5825d023221dc25980e3062a2cd208cc94f023109763ca8b84845b0a2419a421da2ee19f410e87c282df4bcc0b7421da6ca10ba030c0610286065c08f88d91e360a1a0cbc199140606640cb41eda5ea1d4c89c8d031e8a317a0e3c43d05a6070e43282f2828749440a19308832f13044f94143a5e606640a18505032e21a459f419781c6152c18a81970ff906ae28288691679050e0cc80410a0a28ec0a1871c83330664979850510d206aa0d9c4b309762dc20d5cb3509822cf20ccc0410625065e8b88d270b0e19fa0b7c041146d050e8b88d270b0e050a08ac32d0229050e05780ad146104664348b2e81c7111c066894c80db1d540d985b507b1018602085431e7a0664030806d02f20c7c08c834301c608b413f816f101e1b3208cc06d033205140a181190eaa065c0d584ad042a212426f825f0f050466020806d023e050c0e180f280db05340cc854300823cf408c806d027a06cc36786cd0a3a0d7a08cc543008205e40a680410a863cf4030834100da04f438d81c680c301040a181ed023e0874282883f057e1fec3fe913910a645c408c8dad00c219842608ad683db06640a1814d008207b41338125043a141441f82bf0f6e1fec56f91390421087650d84c1144507b62a180411e7a01b20ccc54300823cf40a181ed023e05140cc887719d22a5425984bb21f2313a0f6d37f0a86010479e81ed029a045418f81430e060d0c119821d027a150c3aa8235036616d41eb845905e6117a10ec1c310ed07b66e78286838733a454a84bb21f221820ccc755095a21242b69362832f1d543fa81b280db0a1412e806c82df05bc3dd8ee282df05bc85d903482df06e41c7905282870c9c02085431e7a050c0bc80210de606620a1c1150a86010479e832703861d5408a80410286047c0a283270a863cf41a181ed069a14f40b78197083a12b20f6c877035b12cc25d8cf2832f065c95c821c82df20fc58084c10359050e08a854300823cf40f6816e80db01b40a141ed864e070e1a0819882df04540e1854300823cf4193834302de071e10e81970eaa4ae20e1c54300823cf441f81ad09822c0425d887708c2070c0e38341259e18a432341c7864e1a041a141c3a87e233422b9072835b14944bf92f1158906a61a48c48832f150c0cb406180c22b120ccc235045a1e14426927c832f11641798283104d05bea1f921c8233289456f9361130104562a18179008305cc02081150232035406b86e9050e05bc6e586a90cf620320b7c115008205cc0b78119864a1f2c09c8145050e171c08c93f10386091431481c707aa1aa208cc25523cd0456020811502e6150c73680d50cea023c04581990b9e1c5425d84b9032d0456020817302320c0c08a816f0f9604d409c8145035206b48f78285050e097c41d41ad8f960c0c7b08325029e13942df81e9095d06a6181832504aa19ba0cbc4b3196504662a181730082046408a8e8502de1f2c0a2819703521c34063842f0c763d842e390472312139406180a4835306dc0b787cb028a04e42a18119022a3a147b0828709ca1c340638eff1c6e150c0d4837b05e6116487d90d721d60d8477a41a987ae0f6486e84090a19065e020816f0f9605140b983250b8e1c920b7c0d501ae1ba464941198e1a357a030d2f512fd0106020819700c214140b9854302320524047814b011606640d487150a86114c383868910f606b40d08447125a07ec78f4119808206dc03085431ec2066408c84e70d4e4da4948881108a63e9416990eb220e435c77a8059157d04660b980411ec2066438a8061032e150c3838880822b04ec227819880830e3419f804102e6065c03080c309ce18642a182d308ae0954880816f04f9018608c819702e6150c08a8061029606a61438dcb0e121ab2030c33f0e2a1a442a1806126d22b0435686a700f64a447b182f308b2440c8838ef521d616ac259921b0b22402c71b8002822b046419f81150083052c1438041035104560cb811902e60cfc2a182cb03524dcc14381150e12216c12a81ec8353067c91e81a90d510b2e0b9811b05960c940a68c930e4b09549c344e78a8605cc0cb870882330e340cb81731ec2066438a852511064f2408f8e910232141439284e705e61522392c1a5004906663a781988b9f4f242728025010e4c32273c50d014e14143fe91710fe21c921c6c173071a4944441438d864a04ec7a0874f0332046c0a688031a2a0a1a0cbc4e71ec20c0c2e780c3071a150c2e7885909ce115c0cb8f6102e60cfc38a87db097212cc4ed47db811e17748d686a903520df20cbc4470b9e030c2738f6102e60cfc38a83030966065c1c6d3c91ab6047c930811911a6462416c838c832f148c28285490ff61ff44299171111236840cb93d91995173e42c84e71ec205cc19f871506062bfc44685cf0fb610f41cd82f3011e17741ec86a9051e053408484b3137a273418b892a8fb7173c28284e71ec20c0c57f888d02e60cfc38a85230a92))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc19486c50cfa2b8c183818e832b0ca43e1867d031f08f412d90e4830b003c5944143898226c2058c17301620aac05889f2823305cc4e640b189fe02c408c8c4b22e21ff40b9854b13a104660078173134e4bcc590411582e612cc38a40b181620c440c283110a4e13fc3ba852709fe003c4c181150a920c4429386b105d613fc495833508e21ea43d18853084104561888a5c816313fc00780b122e21eac3fe80c50b5a1f3a062c00f136a4bcc59640b1989626d46cd8b2c80fb22842d640619b4244ac2d640419df20a1a007c505018a099400780b1010a12cc54c8265001e02c425c81190082072403081db018a148c042811f250646240c08143061a0ba40908ae103fa04543d5843d0bf6029c8a2874700f9050e5418a770bfe3a4453c411984ca003c058804100c2031424680850392066494188d9030217ec0fe8a7e80830bec03080c504ca010400780b1010a046437b832311fa12cc0ca92f312dd046617d8265001e072403081db018a021408c814324c22acc12b86af05ee2ad418d840d12e1050e132800f016212cc06280851531018603080c584ca003c3fb8143031e0994020800f01620bec37b8323068612cc0624195a5064e2c92840c584ca003c0e480410162031435689f325060744928414384ca003c3fb8265001e02c425982fb031e050c0e4819524c2095c0ed8319034e1abc17b87790ec23d149cc89c0834f03148a88c60832b03144f9418f831e099400780850a8605e41328041001e02c417d86f706460d0c12784b316de4e2c941418f84ca003c0588b8521f22cea0a1c265001e1fdc08cc2650082003c058848d099a137c3f486fd0ade1a9c3568079041e15e41af86170aee1a3a020c265001e0214020818f016101060208265001e02c40e4811f097604640628a02823312ec28284b9131e2d743f98e9116d104560908d6903c9031642a93988083099400780b1091a02140208a9480c309940078085146d01060d9848d0a8612ec0f68f5e801f01042a18727022a150c020800f00c2069c928825f10ee148c282811914fe21b406287fb0ffa214c8b8821d1b4220da08ac5430082003c03081a724a2097c43b8523023228b443680c5145615cc55a4061822a018408c8041028621dc0c7c4bb1561050e28280610232003c020931101e6148c0a180c505da1fec3fe92f110a645c44b9896712d249540c78836828712ec51c4061801e099c03081190082150c53f8143032a1c0a0b7c7a90f5645c489c86af02ce05f42b04119801e14a406280410a861c9c0b78543001e0824928825f10ee1fec89c8f450ffa047c10e811910da092c10f8b4084bf047c45888110bba023c354814d094a115c1ec421f863e171c55741ab8356263a104c06102de003c2a18209043e1c0c386819510ee12ec62f8f450ec245c497a8a02843f010410f420980c205bc00780410a862e0425d887702f2097c0cac1950412186212fc16f0082150c381821f82861e5a10ed17125ea2702104c24b0d6a047c230853d032a47342fd8053081d06a65a8898527762d120cac11f05f60d342e39283050a46240ca825f085e17e20b7c00f0082150c0b781a7949605e20b7c00f0a5201042a180c50e4e018400792831b4a097c0ca88d9034e003c133931101e61fec89c8f450ffa45c40b78061023e171c6d282d10a8606a40c792f30b0106a6385824b155e06a20b7c061001e099c98880f30a5205bc3fd80c5818a065c79c82f2832f0b4c062416f801e3694168811f0b8e099c89c81191e8a063c1258aaf168103fe1858a7280fb0e9c546400f8082003c51b807d032e087400780ff02de2dd425990f9166905be5b984b316ed03fe282807d032e003c07f8b4d170a2cec175830f050503fe29487e901fe0436169854881ff133426f84e10ff636fc5c240f185d608b2007c041001e01f4078821d01fe04340b78199953212cc551416f851205bc62d8a8c82df0664543410d897e2a6207fc0f10082003c03e80ff0fd2043453e40ff801e010453f807d01e2010400785050ade1bf406185fb0d4e2b04356807b12e202b49778f370eb21e040ff8181050e05140a58f0b01fe3afa086c7e9033229ec25f8a7681e30104189800f81e2043403e8209001e31340b78cf6801f14a4259821f02de0c3c17488ef001d0a0e8fd85290a0a24742a4830f0ffd087e4608d070332087c66f420981e20d2c4f980f1021a130468c8c5f02df141418782e90a521122078c10d0a5201f4078816f19061fa44f98799199105be17a8505190633dc18f89f300c24bbc1258753265e3132078c10d00fa03c4259880702dd06668bb83030f222bfc3028ca711ae1aa20b7ca0713a205bc4fd84cd1bf2138426f922682df27443f489ea81e30bd4282810d098203c468c831f00c2280c12592ef0da2317a086c07d043a05bc187819919e612ec672810d189a4f7466441998a0a01f410e8529098212cc681810d19b637e48b887fd12a905be03e821d041206640b7421d864e1bbc7c781eb10e6137c7df86ea82df27340b78060841314a414e807d0a0a14a410491710ffa152426084b313f629b40869116841314141938d111bf2042410486ef1f1e07ac439935d050e137c4e5859d05790826030816f0b02274c08684b713f505be3798650823317645a4407d80fa04644c6407d8082) (ReplayFast.packedGroup 6 0xe6080805f0072001c058854308ae0b4c062855d0e1a031c2fb908e818b001c169810101ae017c06a82b101620ca40ee80c50242023c2e582552112098416c93e9264210cc217412181ae0482062c523000e14142a487fd100a1ecc25c80c4824303541588c92820302c42a188f103ba148c3e58145000e1414061805f08ae0b4c2a487fd100a1ecc25c80c5026a0db40e140c5a2e2003c06284150b5a08745984039800e030c05885410d6a017c0a7851b020204840c7836d007203540d3842d02d647bc23284fb07ba0fa4a1c82d303d2141419c41e98ff6287428f40398a8200e43e581c389ca07a48c480a4831f017c0588101031e070c2308544838702c402f80070a360484080818f034e47bc06b80d50562070c0218e8506f1070e649818e834f150435a814f125e13ec2328463085a0dcc217418f800e0b4c2a18457018602c400788f11cda07740d38cc7097230aa09ac8f103fa1f2a090c05f0242035406b82b1090d048602f80b10f96051424341018652255c37782c9018e357c3d88ac3085d03164d492f51645001e0b9805f0162001c0c788f0800f048422380c5000e02c40ee805f001e150c12582c104a2150c007805f0162092c042830706521ad40a78101026a1f2c556822720fa18f40f782e316f60b1209ac1451d2104062a1845920ee1244845905d1fca09cc0a28fbc818b003c00380b100be031418383290a821ad408081ec818b14642a091ef052600e4243848506de118c2174039822e05144694007800e017c058826b03ba003c062811906ca04d43e58aad044e41f413583290d6a053c01c81c3049d04d61b282c104d6146419485410d6a053c09c813528723a140d484f102920cf494d83d6823312ec08c40c58162150402f80c503db1f2c06a80d70562095a062c007041202c2003c05f0162001c21e820f05e5001e2a1800f00be02c48f78d5f03ba0ca435a814f018a094410280070f96087c113823d06ca41f40f682c908060d6c8d883e50b2507b617181c3a3b61b249e640078a8607742378271028a3a4424384591b86001c00140c580be0314058412183da048402f843d038628120f6c50503ba148c11781ed13a1093ea1c863d275908be1178121049e077212bc519090a121c232837111a5093e00783070066141429180b106521ad402f854302021f2c06a80d7056215243fe880522e2451441687b3014e05641278e9108b1093e00789af01621f2c06b805f01aa0ac42b18dc30006277c13789d528823182080c14f0272040417181e905621e9c272422f82420774291822e849747bc18383290d6a053c373820507f20b8c0f7903b058908be05891ef001e00cc282805f0a32150c2a487fd22e220b4053815902123a44243918908b23192090c0b10652150402f854304d6048421e82f306ca083c160856507a639b4046808f20fa502c3058418841f0d9406281fd0f96089c83e84e31e7507f609c814925ed03168f78541018a051408e811711a5048602f80b104d614140ee852303fa152440287b3041e021409089d0841f1f2c06b80d5056209ac74881a683fb02c40ee81fd0413017c13594391d0a04d409c85190a821ad40a781a909e216fc19e41fd8162017c13585050a46152440287b30412083c04281fd02431cf4090421f927a116483b908d092a3f92107c0b123de1f2c02f80d701aa0ac40624209816247bc02f826b0a0a148c0a280c503da07f625d89d283db003c23984ed15c106a628c84fb07ca1c7a062c2db0592121c2c6836f085d02c60b9805f018a1c5429f813b23a602c41cd81ed03fa111c282865d0a4e152442e87fd22e24bc40d441fd8162017c062871503da003c019853f0276474c32e839b03fa24b40d0831122e6215c429843f131226ac5b682c30ce507f6058805f018a1c540f6853f0276474c32e839b0a0a217440589ca83db017c06281fd0e2902c60b9805f018a07b40a7800f0a861c5429f813b08c212a48e982090e0e02c40c793c705ae3b04a0e91db2352482c1fd822e831f1184a0e85448163017c0628715031e08241cd85430161063e230853f027612a41928f410a8a01ac06a818e8413118429f813b029e1acca0e91db0a8a103c9e382c715fd07f629f813b08c2146c242811d022e234c1a341ed83ba079628c814f0a7e04ec23084a923a617a435c83e323d9076e4c9844d16d50746282800f13262dac5968b0f0a9107262a484b9087a1f8a062c0c513824bcc59d40c582e6148c06281c9088e14149788549100a1ecc2d68b4c839303141cd806113a10316282800f018a0c5c3368d650367111c4d741a7897612e44f14007a0ba41dc8468fbd097209bc00341959fca124483b418f856250d20c2d009092243a20a1c6ef018e47cc2f78c40823312e465f411598c2292c61940b18c66094438490970c4a267202fc05f016204540b98b46822b017c05892f3023102c602f89f316de1414893830b1899017e058800f022a05cc4788143098206140c7805f175506160b988f1001e06544e992f3169d050e08a80b111e213fc0078143010a063c62591710f561ff4260854b0243267c186812124ce263a0a1c115016223c427f800f032a050c0c2819990ea312a0c2c0c9088e21040c241438286312c8b887ab0b5a0cdc15689c28287003c0a1419582e629b41838194831f)) (q (ReplayFast.packedGroup 6 0x2c4c11440d180122f7a065c0d10196062c0d98e19199e19b462141b38316002466f413981a227ec05881198012281a058d0f9138101f600489b5068a2692004c6b501620c9c004800f27420c0403e40ff938230cc9ec8c4280fb03fc2a0939f085a234c09c814526be1a943374009800e01f41368009184604640d988b717d100260038009016207ac03e826d09763082004c11900fa002406887150a4630244d78501089a0eca08cc07d00122fc2058c07d010a03fa03ec00704da148c07f811904ca150c0e882e70162141403e84b303de207c10e81c70a921ff40de9171228a0c2c92c887f0d862edc621421d989a2b6c18581bc83df001c13684b30a0a148c4f989c1061607ba03eca0500fa31820fec1bd15b507be0e381e7837a15220e8c00901fe079c0a0c2f10a0a001c13685230a8605044e881c10a322b6c3fe9171228a17c443f81d10d850506003814104d9079e00482650232001c64d80b186521bbc18282a31abe19dc05841dd89e213720e0c50313a2207c63b41ad87c61cc208cc1c1023206b4282854b100a1ecc2d68c5e838304640048c98835b04645014199a7b22ee209ac2f11331046625d811481ff00243cb40d1804e001a060c30f01fd002600380090492003401080070012092417e89510012034400381b3004e21dc29185050a921ff40608007004e21dc06884bb184d0346004854302321bcc06882d308ae001c124908e82330464004800705fa09244a8850504da06b43fe8199026906b629184bb12a906668b891851236337208cc009000e0bf41248951000e09b409a8119035a141443a81fc826b12ec501400982e6002208ac26d000d002608a80090de6150c06f82d308ae3e845aa862d13d6208c4b841158012034637980ed03b902c62a081e6801305cc00380b1133a03443cd8229065a002452640d1804e187443b40b1800e045401388770a46140c058881f05f21ddc2238a8d0a921ff48b891451a4e05642e980a7021217ec2a18bad026902c617c850312e22d6441180d101620c643b083ef13d627844a6914513e610f42be411597ba2acc502810b8a0a1dc2083d36127aa30da054d387020d00261368b55088e12cc0048c4d178207bc5804009843a002456581991735002605480af05e2141429181c10dca0c643b084b922e24964084810b022a1abc3a4800903de310c7488c3a822b04540f78b10843b240c2f68bdc841f1134546420993e609ec4e042058cfa1aaa0f7c2a106321b820f6cc9b19063af45f841e9990612cc64641c3a1f230b20dec2f10ffa200440241ab862a0c3c61a40178a4e141400b41a78cfa18dc0de419984b20a840cc40c5818a1c7a0ccc315052905fe178827682b70fac19d414f8ada05fa09dc14f0e71031e0f880c6816b02e405a4101848e1482004c0290011038e284815a800f001c06380e3001e28dc294819902761ff48b88483277604020ccc0c703562d9a080c91b1655038e0d3851b020225740f680c7035614a40cc831d0a0a038c4c641ab83ba070c43b81ef03da06ac28281a7018e50744348b30838707bc0ee8505034e1464063800f03860d943ea87fd22e245140fe81e9165507f692c81091d21070e0e181ef03ba06ac2828101018e003c2a18b2316be152c22384bb0ffa2d745b686f71b1d07be0f6852903ba06ac28281a70a32031c4c8898703b721941b2843d0a921ff48b8914503d1070e0f681dd035614140d380c703de076c1b285050a9614643fd87fd227245c48a281e9038507be063898c83db001c0638a3683b71e545b041ab800e031c0ed81ed098a06aa0f6c4c5147107762828007018e077451b825d131907760d3851912ba04020edc1a70202292c2828519000e031c25c8877129e149440487fb0ffa44e413181c31475074605385fb174d070e4c8936b1711031e06381c30a0a14a416985490ffa45c46fc84b0818f031c0e881a703b607b4a0e8820818f070c0e881a703b604040f681dd03de12ec97985050a5227ec063872f286d07be9798a0683db4bcc50141dd8a3225720e8c1c30a0a069c0ed852903a24c940ee92f10a921ff44f59171228a14641b281e98fde17c20e8d2f303a1077621e886505a5076e97989e103b6070c0d38529264a1aec3af89eb03ba12e443b41dd8a32141413187fd055215220edc1db03861314294875f1405076e0e185290ebe07460d38101149628120e1c0071065069e0d3818f16dd06a622682b88333076c0e8418f831e069c2608b80831f069c080818f129e12cc5ba418f834e06644c6818f170906660d3800712c2003c51484ff0331069e97989f325e64c1c979810109fe001c00789710a5226bc25989fb129e281c0638c4a831f13fc3ca406980d201b20a1cab906a62a920a0c4b3190504ee2808549089a263209ac4b31531048689c87a90b5904060038796818f1d4c8b880c72425035e18d83e6818f44e44298bd8818b054c0d440b186320344221894c80bf44e44298a17042100e609181511031001e0b9803901620ca42a086b500be053c007800711e204ec23084a90282089c636806b187a18f406e87730142146c3424007800e0b4c0ee80c5000e030c01c80b10a86115c30c8251210e3c6413e80c7019202bc4208b66818f39b475c40c58072001c058805f05a6030c2a184570286094478c84bb223d) (q (ReplayFast.packedGroup 6 0x76e2288138832f06640cb8175146d065e0cb8b4d16ea263459d82eb0a5e06647a2812d0ec21d943b19171238a1f845b18b670a2a43e45c286f5177a196421e8b5b0702033421c8bd50a55065e0bb8198818f15a49e240838d4206ba013c0c7004d014e89b81a0803b020c00e82df059a014c2fd8219269501de0a884ef09ea054c03b8024821f003c0e4400d821e003408781db021e003c0cb41db854e003c0ed41fb879a010c1bd41c38d42079a0a1c3af0f6a469c0e140d781ae050c52f40d781ae2fc418782eb227e26ba0f7c4610a2e10c206bc17701ad001e00384d283d7001c1cf41e9800e15ea011c0070045043e003810e83cf001c65241dd800e46da0edc007137d0746003894a8393001c4ff41c7800e34320e1c0070991070600384ca837b001c26741b3800e131a0d7c00709a106a60038cfc8343001c5554199800e2de20cbc007140106460038bd28317001c6694171800e33aa0b7c00718ad057e0038d0a82b7001c6874159863a14d445588570ec236b40b2865d0d19050e0038175183105062fe920282771a0c9ac41398a2e1bec2ac41358d6e1ae4105407b80f61a9a08cc5d10bba175c0d7810d8dea043408ac32724b9043644292e28217166465740ff800e324206bc0071831032e66a830f0a220bac790816f042d011e36e80470e61031e0638a590c92298a063c64b0c9d025e04b8dd1216e1a6488640978d26374434f90b8810b1b7c61840819da241740758f1680fb03a47b54049a0be41641d7800720be41647db87b508ee2092013c8af156d005e0038170801f001c04b400d800e273a004c3950101001e003800f022a07c413280170012003428181fb00920212006c01700120c4408a82eb004e005c0428007001e01f40068c610cce310c44a80fe810b00241758017062204544e08027a25a3682004c007001e009c08a807d001a00242a180850d761c2425d81e90e823262042c007001e01f40068c9b010a141400b8007001e01f408a8523001a199c49485490ff61ff442991711b4203fa042c007001e01f400689d0802f001c08a800f004e01f400680090a86005c35d87090976062c3a08d18802f002468d80170a0a001c08a8523001e0024333808519be056c1d94085800e00240078667002e021418582eb0a0a0454291834515c102160048c62802f001c007807d001a002464e4007818e032c00b807d000e02140b9822b14bd031e0658503002e031c08a808502162fc40fd80488197005c61180cb01ae04542378017097615d206bc0170216308c08a8523000e141400b90390946152406b87fc8217005c4d740d7a2e2001c00b903917e24f6460440cb802e30442598114810b005c0048c24802f005c03e8007022a032c06b810d010a092417e81730abe2acc87c8c60810b005c06580d7000e009c0868119010a045425c81e9021631aa08cc11519360184630410d822a12e42598a0513e6042c4f040d78196141408a8523000e005c03e80d70232043412482fd045646140b987fd041e152208cc0170196035c003807d021a08ac0b98970821b005c06580d7022a148c0e08311037a065a06bca0516263372065c1150972002406580d70316330c085c5190a0a045429181da81af005c0048d1a81970bc428281150a46005c00480cb0232207c66f40cb8012338450681a91599021618881fc802f021417f807d063e001c124877d022a12ec042807d000e009c00481350a0a005c308847b02e6029c43f875310a6017c0a14017810a045425d800700fa092409a81e3063e05cc88b801712e62c4c5474085810a032c003811500c240e406b8b131885035e03089c08197021417885050a4e01f40038115004e07a428d9039019604ec08284850212056416982b88197035c58981c30195035e4db90f912d1021608a80850966148c178850500fa001c086813b020a042c28d84850212056406b82b8826b002468c40858a46057c042410d80122ad2042c007021a0d2c81c8084821b40e40c8410b801233da06bc009088e281a068c3890959032e0048a7914ce0acc30d40858012275c4bb8345117627c203ec115019605cc06580d101ae148c03e8085000e40e40858311021a111c28281e717b9043603e899c81af01f406b899c81a301f4068410b80fa2ea206bc5050a4e01f40658085046e15243fe9171033204d203ec1c701ae0fcc03e40d780fa035c065808500fa042c065808500fa04340e48006821b141429381410219035e18d81390a0a189406b8393139210f40d088650365072681c8a048367001c81c89d482830b9c18d8adc8273001c13684b3139901f60658173000e09b403e80cb010a04e40a0830d075a001c13685230a061aec132800913ea06f40e441418272032c0a08084832300240d989d6827301f4003813903a2032c042850505ce06420e8c0092072283209cc0cb02e6001c0049039194101f6065808504ca0024282800704da148c09c807d134a113466f407d84da148c282807c838f05cc06541398012001c13685230196021409c8173036700246848c7d0a0a06a443f413982e6275a085c6251575032e00480cb064225c4065c0cb0272042c0d981c717ba140c3ca41c7a072001a0d9c10b01a1063e0ee85f08217042c09c418b801233dc409818e827326743a88118819704e406580d11772) (ReplayFast.packedGroup 6 0x53206dc40f09f60d3c28a82fd192605e2006c5c103120ef475c8071004a05cc06d80dd027e090c5088ca7001905ce1de922f1d7101f6027926b0b8201c42cf804b00fa026c0128fe9259a05cc905872d237905ce234846b002e226a03ec755030e17040c48671077a01f43b6817f0d420e540db807102e505fe7b98ed701d242120bac5c100e22b920b9c55b102a1cec93881bc80fb417403e8ed082cf331c0b38ec31e0504ae095806580ca0f6c0824171809619ac80883fb1d8105be1c08104801b05d40b9800c82cf03a40738eba81670f64059810482bf1c8c082415b86ae04120aac0a310610416090810518d504a60578664824305dc003410581f22a1c07fc0fd006103e60ba8006819f1384989406b820a1a12029d28f06ed008e19392c08043312c8c38278802f01ac77f4007806200840038023019e0d040298016819f008c003816f0de61bbc07f800d06164b2c04a81a7019e05bc01180070dde057c379800f01ae03fc006830b25960cdc3d5877f22e21ea43c782e704b21aec0e880ad02fe05540ef80f903ea1e2c32686430c02206c3888663052d03e60ff82752179033e0b78023000e1bbc0af86f3001e035c13d817101fe003418592cb012a008419b87ab0efe45c417386bb0d6a17ec364861103ba0944056832702fe05540ff81d9021209d47488f231c863ed4171810523990086003816f004203fc185803100a6005c00686bb001e035c17385ad0f564b2c8b8877f012a033c2fd81dd015a41940aa827503fd033e0108031000e014c00b800f01fe003406b816f06164b2c04a851d02be09ec0b885ad0f5645c43d482e704b23814830879d0da6066405681f502aa406c0848dc3090d014e00780230dde071c0b780ff0616035c12c829f0b5a0a6409487ab0a224b2c0b885fb161a025428c818e804300c40038021038e144417c86af02de008c37b815f001e035c12c91790c96212c42788510f1a4494963818102e6068418a92ef1a4e1e940cc80a703b248b2003c16f02b6001c0d480311b42217c3d9805302de03fc00785ad01ad014e0ad8007035205cc0b790f90341001e003819102de056c18b80310046014c06781a10a6a03e407f81671c321d843309171041e08ac751819881f305bc007907b0242035a067c16f02b60c5c0b980ff03d2003c06b829f0b5a4b2c3d580f922e20794625817080a700c40038191019203349e581a0800f001c0678030800f056c00381c902e6014a0e4c00702b600c400780ff02de035c173829f0401001e1118006834f40e40cc418ba0b612447ef417f861616b414f8259161a1ea426b879c82cb2504484804d251d050e23b814282b3182c5844133808647a2095c5e10e1e1792093c5f5083502ce05983b7076a0e7477740b381660eec1d290e082272bd485540e3891e124480640cb8a662372058d2b515fe0dda04ac0e31886062c0188127199e032c63b80950316044c06b80b1054a2be4185886f19ba14447a2852f025a1d847cb917102124bbc9af8b66819731dc66d813319be04ac0c5811301ae05d4546875b061e14bc0658cdc82670bac296865f066204ae1538c42824f00c463b812719b6062c63b82eb18860c2c15381750f5a2a32093c18b0a6e00c40938cdf0dea081408c8455034e13845de41278316044c06b80b118860a9457c830b10de3374288912716ce05d4546835128a22ee43a982470a99044e13280f903fa062a07cc0d701620a7c62140b181c602c463b40e382ee062a058c18b05d605d4546830f065e1ea489c818b02ea2a349ea8030812b05d4546407b87164a442dc8af080b701ec356403b8df61e1a018c03112e205d40e44031839205dc01881c913a20b9c01d8a070a6a016c50182ad18b2085c445857113f6049432e8b9913e5016e0588a050076281c35889d1061e00c40e489c1053e24dc4fd805b051627cc04a92ad1319025614f825902fe142c0f985ac80b702c450280310076281c4e089d1053e24dc4fd8535061e04940a28165148613543b0403b93a200c40e4853900b627ec0718a030dea1b5c363867d25ce270416a829f012a00ec5028ebd13e6144c230813326022d5a01dc1c90dea4b9c16386d7133a14e428b8139225e29ac21e803a81c7016c4fd89d1061e00c40e486ed140a1bc40f7820880b7016c4e84095931a274432d899c80b700c445e89c0806302540188a0700b6280c32b89c080770724378853901da181c4f58731007500c60e4803102ee2742018c1c901ae1d6c0188a0480b7035c0e4886f140a016c058c03113a102564e8805b82ee0722018c51105f221f4187833519b21a5c3d487ab0b1244e442991711a4e4b6c01880b1140e14d436c92d104224d142d486390bd6016c07c80950d3902c618782f9066a1ea489c80b101c627ec7a289c081c70be419a87ab039222ac4f980e31a3a280a058c1c90162281c37a8a030a221be44e88721061e0be443e80e3066a27cc3d487ab115644e48b889fb212214bc30940b18a220be435d81c910fa0c74058870113a20cd434b87a90f5644e44299171138208449a292d11a4e4b6c093812b022607dc04a85eb006208940f040b1940a0724501821913e6056405889fa84330be4942884510a649e44e0420f841e03fc0e386fd02bd083e1078c990df6326a107c7010dfe345a0fec17718ed)))) (q (q (ReplayFast.packedGroup 6 0xc3c0fb41fb8df631020fbc2eb0e3208b20fac56b06de0fa20f9c1f321ae076477541f382f2041477a41eb9fce041c7f241858166155c02bc057038e06120ebcf09262d06ce31a93431d46180a0c2cef1033243ba0c0cfef0922420a0bbd1c3025105563e88128828f0614249848f1ff904c61378fd081ef03b404a40eb9e52071479640719dd6068477840679dee07bc775405d80ba3e740d48f9280bb041c0e28f9080b301647c481ef1f2501660d081c51f15015e77b81c51de100d601a86990d263e0a01acfa90d3e3e12014c51308c24a640aa84fa80173b54082906c801308640058ecb0012075c3aa80348013406c0058ecb00123f5c02b802920521f140f58291203e01640de83bf07861f943f6901d0006488c39b802f157a04c49a38faf01ee03ac07480711e1a3d64022868680b3002c7658029205207ac338901e8053002c765805d1f5e00a402c81808053002c7658029203e0efc111901c80bb002c004878880b3002c76589fd1bba07640e381050006407c80e802b880a0fec8f68a0e8013002c765803500163b2c00490230056407408283c30006016478680eb006101660058ecb00564074082800920460f0c001803101d2019a015c0092046002c765802b00163b2c0049023077e00d6014901e8057071c936901e8013002c7658843006a205c0158008806b002c76581f3033100ae0058ecb005608a2004c7eb22be002c7658199037a0024246920900b2407a005c1fb006a0f0480f800b028e3f5a005c1fb006a0f0480f83cd2046169c005805d000638243e3873b03ea06f201ac2190069051e02e8003084a108c7ac9025048628ca01ad01d001607ec01a8f0d028e407c0bb81b304721f1a0d9c05d000638247eb842500cf019c7ac417783f6017480e814707a2407c00181cd042e10947ac414783f60f1c811814b1f5e070c80d4035a03a07ec005803500ba000c1f8814708ee05da0a3c147036506be0d78147a34e07da005d01b00ba123404c800303f6476480f83c70782005c811901d204a1a840e185a30c5e3ebc786800b1fae15943e2405d83f60f3c1e283cb2046407c80e901b03863ebc11b81fb079e408c80d86a1079640741e2901f0b4e070c7d781471fae06f402e822684731cec0de42378922051c7eb41fb844a407c0fd81a908b2000a0fdc225203e071481181a1203a0e440c485190352000c1fd88bf13fa377411781fb026d08be29b8ec083f707ec820421d80860872112c5c122c508761bc856922c507ee24681fa8433406c34f902683eb1a8480d417782963eba014c1c7044a00a40db817709221f647eb417786fe01cc0038177046e02ca0bbc029036e08943ec9027043240741e480030b2e001c1128059203604cc0bb869f20061c540de85370fca15647b781f48053406c813821d047a3f5c24880590d3e06f43f287ed1ede1cdc004931d047200a41178f0c847b051410ec0591f5e00ac00487330e76409c23c821c8473001c11bc557205508be1128219203a01641bf800301d23d640a291b51fae104c2088491026e001c0fa822b819e102a114c1451f5d07d60fa85ab084a40947ac86dd1fb5089e7b381f4844b40a443581ea8447409c10fc4751bca469c0d7421984321ef439d902708ea08760d7869f203508666f29026842f16ac7ad902483030664082902303024072089c82f0922044a109cdcf121a173457d4211a0062ef2104c5971ea505460a981510b950816021874506ed080610081a903424352100d0cd02f2439a0ffc17921b107f687a81a121bd07ee24887c52096407a03fc39500fd06f61ca81bc83ef0e541ae41b3872a06ca0d7c395035d07d61ca838283e70e542ad4105876204120f7c3af020907a6225810483cb111408241e1898604120efc3ab020907761ac810483b30edc08241d1897a04120e4c4b50209071e1d28104838b0e8c08241a9873a04120d3c399020906861cb810483330eec082419187720412083c3b50209038e9b5810680fb038c03e407b82fe01ea041c3bb0105063e28d9192821716d4085414f8aee053a0c4c59703f504ee29e813a821f21bc0874101820247520c3c135067906062cb80aa82ff001c37a8d1c82f30ea408241758872136421a4173a3a611840e2416d8ce212b209bc0f30e2a4b5443b40c588c219548e98137018905ae33c88d0827f12442478fec81bb16c427c40db9fc6124c84040a18a2a086c6db841a80fb3ffc24990ec801b0034018400f89361284207400d8096013c33883bd0b3e17040c4818700fa3ae4006837d24d61704038800f0142053415880a308fe03560ba800681430514040c485003f144c003400f88c248ba006c04b0b3e013c93585c1031219c41de818700fa3ae4038800d1b86003c8018175003e13ec8de83e307ca1f7c105802501ba05b40b58939047209fa00fc04b009e19c41de859f0b8206240c3807d001a370c007900302ea3ae4278801f154248ba00fc04f0b82062433883bd030e01f475c8071004a007c06a872a803f013c93585c1031219c41de818700fa3ae40388025014200346e1801f04fe08fc06f401f9d72053424d922e801b012c027926b0ce20d942cf85c103120ef43aa818700fa020475c818d001a007c05080a30246036c43188e9042618fc171823f0e55036e1de8eb90b8201c40b980db0942) (q (ReplayFast.packedGroup 6 0x3f60a6810901f9029630a85f3232a031c00c84f509e2029483f81b502420a64060827705060bb438286b5035a4524122880f07a104ee35a874f02aa13c406082ed04da1ca495a80b3058a052c564828681b30064474813b119102f6060814102420a6413b828305da1c140a7874f115a009405e88e90222034205ec0c102821d3c01288ad02420a6413b828305da1c1435a815509e2053c00080f90bf602f416292b527a6172c0a680d9021203740bb80c901fb064c2d080fc8327168450489d5138a14cc1d04177834a094412b415581820a64094c0fb0251050608d8f61273e0a1c30a83e3042504a61768299115a0094254838705be025c95a806481f709dc0a9917c8183025401880010bf6014609487cd0fa644e43ae8140804302542208030800300c400082ef01f204842fd8021150a2a4c0bb93d88043000407c81210bf60a9c53f80c10129000607c812114fe0b9c17782ed01f200044b98977054e25d4432815515310006173827700420bb414c82e30b2a0bcc0978271070a0e1c61c8fb3000212ac02884fb101e0072028c14501f20f9407d87df115a014475c81930339000617682e300420b9c2ca82f3025e30e41c3827104ee0bbc07c85fb05320a3c0a6800109f60f941f180fb0fbe1ba4398816714ca0ab455c400180023db2097c2770532129c1e9812f07fe104c1b4813505e213ea179c2990292122c25442e385ce008417782ed01f204842468ab503f21ad41c282f30296052404783c105c6284c474825500910bce14c806508260da420782f180ee347a173c29900420bb401f809703f20b7c125840f00c90b7e14c91a9116907e616581490165025e14c826d049e07e2010c2ef05da03e409085fb09e2118454c82df012e0084153861105e500865598a99244a168401080a702120b14808828703c2298216fc0f908c22a6417782ed024217ec55a82a714fe0b7c06082e71521030605780c085cf142c4a184fd0d2d0b7e4b9897502ab08fc4b340c18e6a48943ac815512e9025e23384f105da03e42fd80c109320e141c3815905be122c1e08097058a160c55b42df8242033c176846702b21c144748499093613d427984e101f217ec14c814d02120bc404b8595114606b40da40c188d2119c06782ef05da03e409082e707a602cc2098369018204f424e88ad05be184447488c90e0a04ee09d80de85bf118454c80cf09e20b7c15382f392ee2a1451e828911c10b7e382855120ea17cc31389d90149030617380f908c22a6423382ed024217ec0a682df021223a40ac82f101824aec4ba42f18b422ada060c50b25762a0c060912714750b9e06784f509e613c417782ed01f204840a58149011e12b417383d10b362ad415386df02221cc410985f3050e01aa177c12101f229fc17680f915620bac66b8a6e85db03e414c813905da2acc1768031053204e409080fd81fa326a176c0310bf60bbc176879326850bb6177817f024217ec64e830f05d90bbe0bf80f9156a048407c8a7f0bf60c44176c5110d2d098623082c683ff098408381fe85d302cc03286b305320b7c1b4838702b2246422d42e78b2a1d9a171c2991d89036605980650b3615fc13b82990d6a0ffc550841305be0e1c1b4820b004a03642f980a5263e037a16fc5e728850b6e136824f0b910b66061809d226109d616c81a904e90b6684e81a1214908de11b81a902f241aa133c3f50129001e1338006847308e40034115822a001a16bcf5d000d07ee0fd800685a74c9c003422b8456001a109c213000d084610880068597102c0034205840a001a163c90f000d08be11780068143028400342c595f6001a161c58b000d033e067800680a7014c003416582ca001a03dc07b000d00ee01d80068583252400341db83b6001a08cc119000d04e609c8006821b043400342bfa55a001a15ec659000d0ae63e08006856b2ef400342b39732001a155c82b000d0aa64848006854f163c00342a3a51e001a150d1e3000d0a766db80068537400c00342998a6e001a14bc539000d0a563788006852714ec003429188a2001a145c6fb000d0a1637a800685071564003427f8aae001a13ec555000d09ee2a9800684f3153c00342778a2a001a13ac1792135008e0118006824f001c2dd851506b6049c105423d8cbe08f2139c56906f5057e1eb815e84e316541774185830a001a137c8a5000d00a60038537005109b62f2800b0bbd09ae03c86a6835b08ec0d691ec83cb079439f426788d2102a132cb550061098e6408094844f089c0184261a1ee07bc86a425fa1e60714887425d82663df2033c0670332041486d425983b206a40bc8ee484af3ae4018424f8bca002c8c8424b84963a040cc8d3a849707640838d3e8163010c0584249a00e124c87a4247a19e07bc87785e5001642b48c8869903f908fe18587d681eb079407a423d8a5a0c4489692bc827f17940058f5281b704fc06d42398a2a3b3208ac5af0bca178c8fe912300f20452113c1e901290866143829b1c29002e10c85970bb6089c0e581cd001508de83681a120ed00b6016926f24d1089e2cb85db044e0734114c67100e301c40e38105219d089e2ed8f648447088c77381c72191088e08281a11dd904563e08115245508662ed821783ca00c203fc05500fd02ae055847f0ad207d60fa80190e5105ce569817283ef) (ReplayFast.packedGroup 6 0x20403a402985f2033428486af063a4dac89b8b190ec2188c3109171228a1d2436086450365000e0908225042e05240028715028e16fc0a58003010200a2001d011050e000a014c02904ee0ad438a868f028d020623180808053038433588110296089c001c0030052035a04ed00b03be403a014c0290ef5025e2d7871681270a640b9407985320a0a029c29902d60f8c1018079041500ae24f802b00a5023613d91ec80a716f4948808d0e520044029408d81561d2a045c08b03b2071c875408b9de206a477a40878ad201e4136408587aa0ae2020c53302de295c0b040278082009a005c06b0292002c15080850b62466c0ea8236810b048404281d51079021613b8283053201de06d8714801701ac002806b01e6002c0ea85e502921a8c10b8146801701ac079800b0bca052435180da8017002c577814901b501ae12c82228093048438a40478292044a020c0410342427a020c37f034e011a01cc299115a127407d4027804e429a01ac893170100a60b48130804f07bc84d4005800a052440e401d803a041c014401d803a06a40bc90ca803b00e48684019806a06840f790ee8027004c00c8090800b05240a5808f000a012413f801d004e1a440e68033806a06847e781e721dd009e16d803503423f3c877824703cd00760478670800f02b45a64005811e021c0458149000a46a439482b304e50016043808b011e001c020800508120a649988171117e09fc1fd82770292052c07c812105a60624365801d119202840cd80de803b1ab4143803304be00740134007810e4cc40028277011e022c0a4814b01f20484039829900020a0c01f807705a612b4165800706f640444318025050e029c04e80b900d6107c09c8033010a08b40f6408580621ebc3a180f480d70a9c36f806a80ef023c043808b02961ca4151827280930004002808f02920a6435e82df0951011e0e2909a8083052423482df000d00d686781c521b50016002808f08a90016018814b011e022c0298261012a023c1f580e1011606dc00081e9006a07540e987b9000605ec83681dd02b601040f882cf04361c4c545843b07da027c16c876b0ede024c091873b008e3dfc7e48149000a3fca023c48d03821a6434f9107220a080413e91ec8083023c1f581e9006a07540618932806b023c0f483eb01c200d43388029007306848704035a1a219c4014c1c503de4322011c5b304d9005600a810b050d0056007811b00020a640a58145059608ac25684e109e213d423385b11fd6085416d83d30b2e011c0c3837d0dd23d549008862801f118400f8299001e0a8c0a5814523a60b4c2de8015007e025c12591ed00ca07d40b2401585460514169829923a616f408e81170296003c155801f01f200041c382b102a60054032836b026a011c01491ed013e00c40b38095015e3cc468c85671561005692b82a8801f0a8ca0e81450ce20b4a000c29905da03040008461283a476c151803f012e103c0a5824a800300c4011800f018200543058605054e1acc14c800105da03e409080cd006a1d9c2f385d51696085423380e3070e03ec255876122721ba432e91710f5238640788332806b000429980cd001e030400a82a705da03e40908125027a00e4020803503ee3262020c1490046030400a860b093a0a3c09740398d6609dc14c87df181e01dc27d84670b6a0562011c00f0182005430882a700020bb407c812105b6093c93681250292008c01880cd042e00d41118c0f2569008e01881ab0a6607dc0f280ad169d003e14c80c104ee0a0c00a86c90c22000417680f90046003c05881ff007207e413a84f10d3e0b149008fc51406033402e4039804619c2007c023002a1acc06080b300ca092c95a800f0265008e00a86b30182008ca2180b300ca0ba40ac838706d22464007402381820054359829902960524046802302b2119c49c812880470e143fa40158046048406080150c1e16742ca859b00ca052c14381490ad212348b18b4b04aa00240248bd701ad008e09080c1002a183c2ce85950b3601940a5828700660bb400083d104020076329916111e500560608121053209dc14182ed0e0a007408880230dc600e405d8015245212b4162814906d20824059401581f2303c06080bb00220054009860905da16e42bf87290c6219042e5836905920404095403981820a6413b828302221ad401c857f08ce068c094403981820a6413b828302221ad407c9229094e12b4550846701b222b2011c0c102420a6413b828305da1c1400e81110d6a03e4011862701be0b4405a864111d201045508039119222b4068404181820a6427883ff245222d42d980648073007406080bb02420a6413b828305da1c14088862705a2190447482d50d6a13ec16281330086126c2da80b2803b01040908299018209dc14182ed0e0a1ad41838615232a0f8c2f980390022029400e804d010a01147b6401d81820a6413b8283002204841768705060e029436f824d04b6007412a808b029a072c25281f8814b031c01181b48073048414c80c104ee0a0c17687050d6a0f8c55085f3060e031c01c815504b60c9c36f80a5115a0094256814d27a6458a052c0c7003206d2020c1210532030413b828305da1c1435a800101f217ec3a7814f0282055405e801901b2031c8ca813b014a032406f823b093a03f40a5808f0081))) (q (ReplayFast.packedGroup 6 0xcc1e58ffb03863fda01bc00d02963b22006c02d201e005c8058073001a401c80b869b006e25e47ee4037805a403c00b900b00e6003480b9007006e00f44144037805a403c00b900b00e600340af829d08de205439d80831fed00ce016900f03de07140cc8ffb200e0874764402d802e402c01683cf08a900b676480172016115400b900b07923fec80b821f0d3e3fda013d007203212b42478714802f008400b80270352401a013c027002e00b47fd843d005f211c93d801105563df2013c017020e403a00bc277005a3fec21e802705860a5c1498033002e00bc764820d200e10947ab914313f6123c80c8423202a00dca158ecc806f16dc38b402f804e00cc21e8073241202ca00bc43d006e40540178ec9002e02ca017c02d1ff60834803802f269e3fba01bc4271eae3fbc11980de806700b47fd83bf200e00cc16182970c6608d47f7402d82f200dc0108027005a0d5421e82c300d60a8414b82dd012e3d5c2139014806f00840168355087a0f1c16182a1200e0a5c04b803388464052017c4251ead00b621e809d00420d5416180d507a1005e07480171ead0036764819904f60ef47fd9209091a00b4785800d02863eb2016d2091bb6376401b901923da123476483bd1ff600bc1488033014600f47ab80e500fe1ccc39d80470379003600692091d9206641488037203201146ec8ddb017e027c046400d9d9200f42e1900b032201947fb80d5001a0b0c7ee91b51eae405c07480550059011e3508ff6806f0f141e1900f1d9200dc01ec1bf1fed00de1e1900f0d2a0ef47fd85a50b0a4fe440a873b241212340de4033a5d6099c809402785320b0a00dc37505ad005600481b701621d54059401385f2326a004d2210012004c148801507a24904035401580260a440049221036e013c3ab8dcf003602d400a80b30112054428381b71b9e1d5c1808027009608c401b4027824206dc1298036802b004c14880090b3e06dc6e780150b6a023a00ac01306ca00240db87570b3e09dc14880f90096048491084011ea2009c01b80b300660b541958297057a005414184fb0e2a0374236810301b500ce0098291244206dc004859f1ea2009c01b80b3009e00cc31985b5010d00ce14b82bd2815009e00481b71b9e081c2cf8f51003609dc00982910242488401991e700c64e1c12280b3085e009a019c009036e167c7a88013052248840198037016500ce1938009036e167c13b80130522048491083cd1c6e009e013871509ee036a013c07901ba12b200dc013036e0a44034827700260a4407c8009036e0224a1587df083621e401b401380124884009801b1b6201aa00dc013001248840db859f009e373c81c801b006608442f28026806706dc3ab9011023e04843828003029a38dc059401ba02206dc3ab82771ab60a0a009c009244206dc009859f0eae40446e7827f1b62006c0c240279b62061200dc1150bca024c50880850e81004e00492211b6209fc0384009801208840094009802604849108277004e00cc00d80790e2a011c46b8059036e1f6401e8009031606e476984911d8d016600980332442009c00d804711ae048413b80790e2a06dc01e88348037488400980270036011e0358597036e487200dc013036e4884013806b0b2e0374019836904de0af42e888d7007a011c170801b012e049c121824100b2480438d40599d3e02a40364047824206dc0c181b100ed006e0db803d1422075c910806b0b2e04d4170925f000209e4052846d00361c6a01ec12104a6095411a8a108067004c910802700d6165c0db8280804f004c0db829101561792009d2210026009c059840902bd009e0a48121000a1c54009803d244206dc07c942b00c6024414883d101320d9c2098027022616fc82182e10416497c8278036804f018c09080050e2a48840db81bb006e01f412a904f0b7e226a009d221015a00dc009922105220f441b380ad0242001438a81b704a60954119808f013216fc01381bb008d009e09080050e2a052403e4013806206dc91080ad0026001407c9143004e0074040805d0132010c07381cf016d009e13f81b7015a004c07c91430296018c91a802700b202f41578032817b04840668a7e815b02cc1488184811f09dc10588e908f9021e1058a11033d01ae1e9806a806f00dc0478121000a1c540a480ac806f021c01b80050352041c5079078810f021c01b814b018202f41e281210292001438a818b0292052c0438037018202f41e28121000a1c543e480c5038641e42488fe68183021c09083cb0782052400281950e29021e01b8121000a1c540439051018241e424881491fcd03060029051038a09fc84140878242001438a8037210a071483b904b0292423424981ea806f04840618037091a1d340a480db010e2bbc0c04037891a1d341e780370292065201bc149079a03041e7808f091a1d3406d80370bae3a1201bc0c5032a036c2d880dd0bc21a44010847707d609dc15082c309d6105c2e68009006e06ba062d06b09223f82061c0050e2903060a58fb9024205e41e3814b000a1c540a487c8817b41b4842905d03863ef2056d3ff0eaa16fc06d4039815a047414c803881770f3c56940b9849e04fc15c40b18ada511a056c29904c20dc401cc039018902ae0db827f10e10296207837c81430bac8cb408181d606a40838f2a80eb) (q (ReplayFast.packedGroup 6 0x29fc0008003000a025401791710f56221c53740058242000c000800b000a0a4415386d500122acc38a8027096e2a62002c0190016001c002400b80022ad4001800100161984537400b8002048453f828900022ad45bf80f080130064090800300022ad453f800f054e2a64559823f14dd00160018005005600e2002c003000203e40f08a98800303fc090800100420254012801f0bf6187c00480250bf60f7c29980051906004464d88d9052a035c64e831d00610016009850f07be14cc01a801d00520aec23b847117c5000600c802d0242005c14880150076012401980050002320c006850b006a2b9c00d8c4b00162d3406b80a7004500d600187530eba44e442880352502327414a8c9a8017006c43f8157169a035c084935e8013002401b82e50d9a002a004c309063a002464e40158006005400b939d193a0a5464d8027096e320a016c003024200b401cc1d1009100b600c803f005a115401c8033190500e60f08002805b0064001800f03c2320a00fc0150a6600e401682b70fba1da400f402b801e0066348800381f2000a008c50f00261abc01587530eb21e8c3e8845d07ee0d5400c400784fe0a4413b80070172004201dc6b50d661c1200bc017058500c63d0803080731a2c0184037963200c201ad36b006100be9ec8030805b10dc018402ba77600c2014cf010061007e9018030803b2d8c018401ba5de00c200ac0cd0061004e05780308013005c3754007802e0a0a001c007002a00c407f801304c600c400180ff146e004c89487ab22e23a8c0048ab280270c2c53740098062000c07f8a370036007455a93ed1531000e0188009061e098c004801304fe000c092830f0195004e009803104ee0ad4017401380620c3c1314009865a002455a817f0e2a0a140098003057a052435f807b02de06147cd826b021a0992009c03114de0c2c131400985d6004c00482bf1565002618886bb06c6293400f80d70012016c4658a6f054a2a9c510865d22da467c22a401f8622306c3f38aa6802707c413f828b15660d8c526800901ae29bc018831118362a9c28886b10b5a0a7c45986690f524b2c49d8589002500260f18ab3065a29bc4658da10e2a0bb48bb874f005602543068009003e06945104015800e0bac0164007824232640038031012a143c0578a7f004202f400a8c9d063a2c643d0800b021e035a00ac03107be14cc0bf8715186605840208765023203ba003c03114fe326413b80bd0a66001c64e828502fe0ad415e8715087a00546194007806223fc53f936b226e38643b086210c4645c48a280291936043c160801d01ae001c0ae8c82804b0144018401b802e04e4145848903b6000c012801b029201c2019c00f007209fc001401582de0052014c0310c6a18e4014402f861e480c89c87a901e100b60189161156100ae5c3803080230044012c003051e01bc82482b8802300440c2401f804a232404d82388007005c1618002803b005c13b803b03f600741458139059a181435683fd003e16c40c34029a77606ca013c29110c9008e0c68218803f0a2c353401d851609a200cc01f0901005e090801d05d6006400b82990e2a0a4c14b8ab1047a2ad200ec293002e29fa00cc01705321c541498297156a29fc00c8ab311aa29ba00cc2990526005c53f8297156a1c5408780d700c229ba00bc299052e005c38a80310142327200bc03105321c5418e829309be13a400b80bd24064e7470c87611932197400c8c830be2083c353401985321c5414980bd273a326401480191935005e00e8279002d007614c871521f20c7490191390f524004630401785321c5400b801d0f7e4afa00ec2990e2a006448880f70069006608780d71896017c3a9401785321c5427482eb002e035c0c7810f047a33ca00bc2990e2a0c7462c8263053203b401a8893032d00567a2812d0eca1d8c0b191c50fc2136c0ba84970c3e197415c401390a60c4429886db02fa1e7a008c27f0292000a006c2910029002e175801280070044001800b044a0062005c0110916002c0088005009200340e680ba801b000c0fe848f0491002e001801100160074002814b019e0b1c024904b0d5607240e88cf2801700442458003002200140248867044e09dc00585c50505000e008800d002e052c00180cf000a081402482770506414414b84910046092403a8188804743ac08390ee802f004400b81b700c648d200bc0111b6200440029051117e09ec09b814b008600342a38491208a3f3c214825e8023004404581f3005e005c87d81d91ded005e0cc81071de90046008801700ae008c033803f0055008e6a781991d35005e008800d002e124c0b68048802f3bf40cc9110802300441bf8071001a124402482d304b900460068017002201c4026804f1f9e411401381210e2a09240118ad2804f003425680d3004706dc21490f28023005c0088a2e802f08a47be859705360a34203801705a604dc1248ad30396420a00bc28d1efa0fec41c803f24b649ec1178d99006100366ed8dd9002e402c0068291005a403c01390070b6628bc011848b24f60044764829900a63b040828f7d1ff5009e00b900b001a0a4401381c71d91009e1bf802d201e005c8058121004e0f847f7402d802e402c006829103de07140cc8ffb200e3b24002820c801b00dc7d6800d1d9200b480780172016) (ReplayFast.packedGroup 0 0x7c81210002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36800 : (runProg 6 (evenMask 217) (s36800,get4 s36800 0) p36800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h83 h91 h92 h103 h108 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s36800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,Z7365,(R u1 Z3 1)⟩,⟨(R Z1119 u24 24),(R Z4895 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨(R Z2755 u56 56),(R Z6400 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z165 u12 12),(R (R (R Z4036 u56 56) u72 72) u120 120),(R Z7658 u24 24),(R Z165 u12 12)⟩,⟨(R Z1354 u92 92),Z5265,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5733,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3037,Z6606,Z3037,Z3037⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4539 u56 56) u120 120),(R Z7811 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),(R (R Z5399 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z5856,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3309,(R Z6889 u24 24),Z3309,Z3309⟩⟩,⟨⟨Z883,(R Z4798 u72 72),Z883,Z883⟩,⟨(R u39 Z1770 39),(R (R Z5503 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2523 49),(R Z6122 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,(R Z7122 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3817,(R Z7504 u24 24),(R u65 Z30 65)⟩,⟨Z1147,(R (R Z5204 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u39 Z1980 39),(R (R Z5647 u56 56) u120 120),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u39 Z2801 39),(R (R Z6482 u24 24) u122 122),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z232 65),Z4232,(R (R Z7694 u92 92) u122 122),(R u65 Z232 65)⟩,⟨Z1415,Z5298,Z1415,Z1415⟩,⟨Z2233,Z5752,Z2233,Z2233⟩,⟨(R u44 Z3072 44),Z6676,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z505,(R (R Z4607 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1582 93),Z5432,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z5956,Z2382,Z2382⟩,⟨Z3328,(R Z6984 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z933 u81 81),(R Z4824 u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1825,Z5532,Z1825,Z1825⟩,⟨Z2575,(R Z6186 u24 24),Z2575,Z2575⟩,⟨Z3594,(R Z7151 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,Z7533,(R u65 Z64 65)⟩,⟨(R u83 Z1192 83),Z5224,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u39 Z2034 39),(R Z5675 u91 91),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2942 u122 122),(R Z6520 u92 92),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R Z296 u72 72),Z4335,(R (R Z7726 u64 64) u92 92),(R Z296 u72 72)⟩,⟨(R u29 Z1476 29),Z5322,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 Z2254 44),(R (R Z5784 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3181 u64 64),(R Z6736 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z556,Z4683,Z556,Z556⟩,⟨(R u80 Z1652 80),(R Z5453 u91 91),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u109 Z2424 109),Z6008,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3393,Z7045,Z3393,Z3393⟩⟩,⟨⟨(R (R Z1014 u19 19) u24 24),(R (R (R (R Z4845 u56 56) u72 72) u91 91) u120 120),(R (R Z1014 u19 19) u24 24),(R (R Z1014 u19 19) u24 24)⟩,⟨Z1848,(R (R Z5568 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z6252 u92 92),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3641,(R Z7234 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3983 u72 72),(R (R Z7638 u24 24) u92 92),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),Z5244,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z5703 u56 56) u91 91) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3006,Z6564,Z3006,Z3006⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4459,Z7770,(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1497 93),Z5363,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z5816,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3245,(R (R Z6836 u92 92) u122 122),Z3245,Z3245⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4769 u72 72),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1736,Z5472,Z1736,Z1736⟩,⟨(R u49 Z2496 49),(R Z6055 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3462,Z7087,Z3462,Z3462⟩⟩,⟨⟨Z1065,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1065,Z1065⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5586,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2676 u120 120),(R Z6358 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3719,(R Z7333 u24 24),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3767,Z7375,(R u1 Z10 1)⟩,⟨Z1128,(R Z4901 u72 72),Z1128,Z1128⟩,⟨Z1963,(R (R Z5621 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2770,(R Z6454 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z176 76),(R Z4047 u72 72),(R Z7663 u24 24),(R u76 Z176 76)⟩,⟨(R Z1358 u122 122),Z5274,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R Z2187 u122 122),Z5737,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3048 u91 91),Z6616,(R Z3048 u91 91),(R Z3048 u91 91)⟩⟩,⟨⟨Z459,Z4553,(R Z7817 u64 64),Z459⟩,⟨Z1553,(R (R Z5408 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u45 Z2335 45),Z5861,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3314 u120 120),Z6909,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z907,(R Z4804 u72 72),Z907,Z907⟩,⟨Z1811,Z5508,Z1811,Z1811⟩,⟨(R u49 Z2527 49),Z6132,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,Z7128,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7510 u24 24),(R u1 Z36 1)⟩,⟨(R Z1172 u24 24),Z5209,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1989 39),Z5652,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2828,(R (R Z6490 u24 24) u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u14 Z249 14),Z4243,(R (R Z7702 u92 92) u122 122),(R u14 Z249 14)⟩,⟨Z1422,Z5302,Z1422,Z1422⟩,⟨(R Z2237 u108 108),Z5758,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R (R Z3102 u92 92) u108 108) u122 122),Z6683,(R (R (R Z3102 u92 92) u108 108) u122 122),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z525,Z4615,Z525,Z525⟩,⟨(R u93 Z1595 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2386 45),Z5976,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3337,Z7001,Z3337,Z3337⟩⟩,⟨⟨(R u83 Z972 83),(R Z4828 u72 72),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨(R u44 Z1829 44),(R (R Z5538 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2586 49),Z6196,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3614,(R Z7170 u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7541,(R u65 Z68 65)⟩,⟨Z1229,Z5229,Z1229,Z1229⟩,⟨Z2041,(R Z5679 u91 91),Z2041,Z2041⟩,⟨Z2958,(R (R Z6530 u64 64) u92 92),Z2958,Z2958⟩⟩,⟨⟨Z300,Z4347,Z7733,Z300⟩,⟨(R u93 Z1485 93),Z5335,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5798 u56 56) u120 120),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3199,(R Z6778 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4691,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6016,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3417,(R Z7057 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u83 Z1021 83),(R Z4849 u72 72),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1856,Z5572,Z1856,Z1856⟩,⟨(R Z2651 u56 56),Z6264,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3649,(R Z7240 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R Z4007 u72 72),(R (R (R Z7642 u24 24) u64 64) u92 92),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1310,(R Z5249 u91 91),Z1310,Z1310⟩,⟨(R u109 Z2122 109),Z5710,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3012,Z6570,Z3012,Z3012⟩⟩,⟨⟨Z360,(R Z4479 u91 91),Z7774,Z360⟩,⟨(R u29 Z1502 29),Z5372,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z5842,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,Z6842,Z3260,Z3260⟩⟩,⟨⟨(R Z750 u13 13),(R Z4773 u72 72),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1751,Z5478,Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6070,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,Z7093,Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4869 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),(R (R (R Z5594 u56 56) u91 91) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2681,Z6366,Z2681,Z2681⟩,⟨Z3729,(R Z7339 u24 24),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,Z7390,(R u65 Z19 65)⟩,⟨Z1137,Z5194,Z1137,Z1137⟩,⟨Z1968,(R (R Z5634 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2780,(R Z6462 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R Z190 u72 72),Z4203,(R Z7676 u24 24),(R Z190 u72 72)⟩,⟨Z1370,Z5283,Z1370,Z1370⟩,⟨(R u44 Z2198 44),(R (R Z5743 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3052,Z6654,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4576 u56 56) u120 120),(R Z7842 u64 64),(R u14 Z478 14)⟩,⟨(R u29 Z1557 29),(R (R Z5413 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5866,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3318,Z6950,Z3318,Z3318⟩⟩,⟨⟨Z922,(R Z4811 u72 72),Z922,Z922⟩,⟨Z1815,Z5519,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6150,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3574,Z7137,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,(R Z7514 u92 92),(R u1 Z40 1)⟩,⟨(R u83 Z1179 83),Z5213,(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨(R u39 Z1998 39),(R Z5658 u91 91),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6498 u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z263,Z4251,(R (R Z7709 u92 92) u122 122),Z263⟩,⟨(R Z1436 u12 12),(R (R Z5307 u56 56) u120 120),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2241,(R (R Z5770 u56 56) u120 120),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6700 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z536 u12 12),Z4652,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5444 u91 91),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z5988 u92 92),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3352,(R Z7024 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z4835 u72 72),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R u44 Z1833 44),(R (R Z5547 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2603 113),Z6214,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R Z7204 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,Z3879,(R Z7545 u64 64),Z87⟩,⟨(R (R Z1251 u72 72) u120 120),Z5233,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2067,(R Z5692 u91 91),Z2067,Z2067⟩,⟨Z2964,Z6538,Z2964,Z2964⟩⟩,⟨⟨(R u39 Z320 39),(R Z4423 u91 91),Z7742,(R u39 Z320 39)⟩,⟨(R u93 Z1489 93),Z5347,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5804,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3208,(R (R Z6818 u24 24) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4704,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2475,(R Z6027 u64 64),Z2475,Z2475⟩,⟨Z3430,Z7062,Z3430,Z3430⟩⟩,⟨⟨Z1028,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1028,Z1028⟩,⟨(R Z1865 u108 108),Z5576,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2662,Z6278,Z2662,Z2662⟩,⟨Z3675,(R Z7269 u122 122),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z4015 u72 72),(R Z7647 u24 24),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1322,(R Z5255 u91 91),Z1322,Z1322⟩,⟨(R u44 Z2140 44),Z5716,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3020,Z6582,Z3020,Z3020⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z4499 u56 56) u91 91) u120 120),Z7789,(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5378 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2322 109),Z5846,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3293,(R Z6855 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z776,(R (R (R Z4780 u56 56) u72 72) u120 120),Z776,Z776⟩,⟨Z1756,Z5491,Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z6092 u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,(R Z7110 u24 24),Z3495,Z3495⟩⟩,⟨⟨Z1095,(R Z4875 u72 72),Z1095,Z1095⟩,⟨Z1937,(R (R Z5604 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6378,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3735,(R Z7344 u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R Z7397 u64 64),(R u65 Z24 65)⟩,⟨Z1143,Z5199,Z1143,Z1143⟩,⟨Z1973,(R (R Z5643 u56 56) u120 120),Z1973,Z1973⟩,⟨(R Z2784 u120 120),(R Z6474 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4220,(R (R Z7687 u24 24) u64 64),(R u1 Z201 1)⟩,⟨Z1383,(R (R Z5294 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2229,(R (R Z5747 u56 56) u120 120),Z2229,Z2229⟩,⟨(R u44 Z3062 44),Z6668,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z495,Z4593,Z495,Z495⟩,⟨(R u29 Z1567 29),Z5426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),(R (R Z5870 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3323,(R Z6974 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z927,(R Z4815 u72 72),Z927,Z927⟩,⟨Z1821,(R Z5527 u91 91),Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R Z6166 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3585,Z7143,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3855,Z7523,(R u1 Z44 1)⟩,⟨(R u83 Z1186 83),Z5219,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u39 Z2002 39),(R Z5666 u91 91),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2895 49),(R Z6512 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z283,(R (R Z4297 u56 56) u120 120),(R Z7721 u92 92),Z283⟩,⟨(R u29 Z1470 29),Z5311,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2247 44),Z5776,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6719 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z543 76),Z4663,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5449 u91 91),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2411 109),Z5996,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,Z7039,Z3373,Z3373⟩⟩,⟨⟨Z1003,(R (R Z4839 u72 72) u91 91),Z1003,Z1003⟩,⟨Z1837,(R (R Z5555 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6240,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,(R Z7228 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R (R Z7633 u24 24) u92 92),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),Z5240,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5699 u91 91),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2970,Z6550,Z2970,Z2970⟩⟩,⟨⟨(R Z347 u72 72),Z4444,(R Z7756 u122 122),(R Z347 u72 72)⟩,⟨(R u93 Z1493 93),(R Z5358 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z5810,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3234 u64 64),(R (R Z6828 u24 24) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4719 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1725,Z5468,Z1725,Z1725⟩,⟨(R Z2482 u108 108),Z6038,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3455,(R Z7083 u24 24),Z3455,Z3455⟩⟩,⟨⟨Z1042,(R Z4859 u72 72),Z1042,Z1042⟩,⟨(R Z1869 u108 108),Z5580,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2669,(R Z6290 u64 64),Z2669,Z2669⟩,⟨Z3683,Z7311,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z160,(R Z4028 u72 72),(R Z7654 u24 24),Z160⟩,⟨Z1329,Z5259,Z1329,Z1329⟩,⟨(R u44 Z2152 44),Z5722,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3028,Z6596,Z3028,Z3028⟩⟩,⟨⟨(R u1 Z408 1),Z4527,Z7806,(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5386 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2326 109),Z5851,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3300,Z6876,Z3300,Z3300⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z4785 u72 72),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1761,(R (R Z5499 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2516 113),Z6108,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3524,(R (R Z7117 u24 24) u64 64),Z3524,Z3524⟩⟩,⟨⟨Z1114,(R Z4888 u72 72),Z1114,Z1114⟩,⟨Z1948,Z5610,Z1948,Z1948⟩,⟨Z2731,Z6386,Z2731,Z2731⟩,⟨Z3756,Z7353,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7366,(R u1 Z5 1)⟩,⟨(R Z1121 u24 24),(R (R (R Z4898 u56 56) u72 72) u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1960,Z5616,Z1960,Z1960⟩,⟨(R Z2757 u56 56),(R (R Z6450 u24 24) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4039 u72 72),(R (R Z7659 u24 24) u64 64),(R Z166 u12 12)⟩,⟨(R (R Z1355 u92 92) u122 122),Z5266,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R Z2184 u108 108),(R (R Z5734 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3042,Z6608,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4540 u56 56) u120 120),(R Z7814 u64 64),(R u65 Z447 65)⟩,⟨(R u93 Z1533 93),Z5401,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),(R (R Z5857 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3311 u120 120),(R Z6890 u92 92),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z894,(R Z4800 u72 72),Z894,Z894⟩,⟨Z1789,(R (R Z5504 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2524 49),(R Z6124 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3533,(R (R Z7125 u92 92) u122 122),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R Z7506 u24 24),(R u65 Z32 65)⟩,⟨Z1148,Z5205,Z1148,Z1148⟩,⟨(R u39 Z1983 39),(R (R Z5648 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2804 39),(R (R Z6484 u24 24) u122 122),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z233 65),Z4236,(R (R Z7696 u64 64) u92 92),(R u65 Z233 65)⟩,⟨Z1417,(R (R Z5299 u56 56) u120 120),Z1417,Z1417⟩,⟨Z2234,Z5754,Z2234,Z2234⟩,⟨Z3083,(R Z6678 u122 122),Z3083,Z3083⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4608 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1583 93),Z5433,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z5958,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3331,(R (R Z6989 u92 92) u122 122),Z3331,Z3331⟩⟩,⟨⟨(R Z934 u81 81),(R Z4825 u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u44 Z1826 44),Z5533,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2576 49),(R Z6187 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3595,(R Z7162 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,Z7535,(R u65 Z65 65)⟩,⟨(R u83 Z1193 83),Z5225,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u39 Z2035 39),(R (R (R Z5676 u56 56) u91 91) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2950,(R (R Z6522 u92 92) u122 122),Z2950,Z2950⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4336,(R (R Z7729 u64 64) u92 92),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1477 29),(R (R Z5323 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2256 44),(R (R Z5785 u56 56) u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3182 u64 64),(R Z6737 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z564 u91 91),Z4684,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R Z1654 u92 92),Z5454,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2435,Z6010,Z2435,Z2435⟩,⟨Z3395,Z7047,Z3395,Z3395⟩⟩,⟨⟨(R u83 Z1016 83),(R (R Z4846 u72 72) u91 91),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1850,Z5569,Z1850,Z1850⟩,⟨Z2628,Z6254,Z2628,Z2628⟩,⟨Z3642,(R (R Z7235 u24 24) u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z3988 u72 72),(R (R Z7639 u24 24) u92 92),(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R Z1304 u81 81) u91 91),Z5245,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨(R u109 Z2115 109),(R (R (R Z5704 u56 56) u91 91) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3008,(R Z6566 u64 64),Z3008,Z3008⟩⟩,⟨⟨(R Z352 u103 103),Z4463,Z7771,(R Z352 u103 103)⟩,⟨(R u93 Z1499 93),Z5364,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),Z5838,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3246,(R (R Z6838 u64 64) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4770 u72 72),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1737,Z5474,Z1737,Z1737⟩,⟨(R u49 Z2498 49),(R Z6056 u24 24),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3463,Z7089,Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4865 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z5588 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2677 u120 120),(R Z6360 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3722,(R Z7334 u24 24),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3769,(R Z7376 u64 64),(R u1 Z11 1)⟩,⟨Z1133,(R Z4902 u72 72),Z1133,Z1133⟩,⟨Z1964,Z5622,Z1964,Z1964⟩,⟨Z2777,(R Z6456 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R u76 Z181 76),(R Z4048 u72 72),(R (R Z7664 u24 24) u122 122),(R u76 Z181 76)⟩,⟨(R (R Z1359 u92 92) u122 122),Z5280,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5738,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R Z3049 u91 91),(R Z6620 u122 122),(R Z3049 u91 91),(R Z3049 u91 91)⟩⟩,⟨⟨(R u14 Z465 14),Z4556,Z7835,(R u14 Z465 14)⟩,⟨(R u29 Z1554 29),Z5409,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5863 u56 56) u120 120),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3315 u120 120),(R Z6931 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z908,(R Z4806 u72 72),Z908,Z908⟩,⟨(R Z1812 u103 103),Z5514,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),Z6134,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,Z7131,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3843,(R (R Z7511 u24 24) u64 64),(R u1 Z37 1)⟩,⟨(R (R Z1173 u19 19) u24 24),(R Z5210 u91 91),(R (R Z1173 u19 19) u24 24),(R (R Z1173 u19 19) u24 24)⟩,⟨(R u39 Z1993 39),(R Z5653 u91 91),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2831,(R (R Z6492 u24 24) u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u14 Z255 14),Z4244,(R Z7703 u92 92),(R u14 Z255 14)⟩,⟨Z1424,(R (R Z5303 u56 56) u120 120),Z1424,Z1424⟩,⟨(R Z2238 u108 108),Z5759,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6688 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z529,Z4616,Z529,Z529⟩,⟨(R Z1604 u91 91),Z5441,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5982 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩,⟨⟨(R u83 Z981 83),(R Z4829 u72 72),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1830,Z5539,Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z6198,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3615,(R Z7176 u24 24),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,Z7542,(R u65 Z69 65)⟩,⟨Z1232,Z5230,Z1232,Z1232⟩,⟨Z2043,(R Z5688 u91 91),Z2043,Z2043⟩,⟨Z2959,(R (R Z6532 u64 64) u92 92),Z2959,Z2959⟩⟩,⟨⟨Z308,(R (R Z4356 u56 56) u120 120),Z7735,Z308⟩,⟨(R u93 Z1486 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5801,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R Z3205 u122 122),(R Z6794 u24 24),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4693 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2469,(R Z6020 u122 122),Z2469,Z2469⟩,⟨Z3418,Z7058,Z3418,Z3418⟩⟩,⟨⟨(R u83 Z1022 83),(R Z4850 u72 72),(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1857,(R (R Z5573 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2652,Z6270,Z2652,Z2652⟩,⟨Z3651,(R (R Z7247 u64 64) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4009 u72 72),(R Z7643 u24 24),(R u65 Z127 65)⟩,⟨Z1315,(R Z5252 u91 91),Z1315,Z1315⟩,⟨(R u109 Z2128 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3015,Z6572,Z3015,Z3015⟩⟩,⟨⟨Z366,(R Z4491 u91 91),(R Z7775 u64 64),Z366⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5373,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2319 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R Z6847 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z755 80),(R Z4774 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1752,Z5480,Z1752,Z1752⟩,⟨(R u113 Z2507 113),Z6072,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,(R (R Z7107 u24 24) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z5598,Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6368,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3730,(R (R Z7340 u24 24) u122 122),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R Z7391 u64 64),(R u65 Z20 65)⟩,⟨Z1139,(R Z5196 u91 91),Z1139,Z1139⟩,⟨Z1969,Z5635,Z1969,Z1969⟩,⟨(R Z2781 u120 120),(R Z6464 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z194,(R Z4207 u91 91),(R Z7680 u24 24),Z194⟩,⟨Z1376,Z5284,Z1376,Z1376⟩,⟨(R u44 Z2199 44),Z5744,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u44 Z3055 44),Z6656,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z483 u12 12),Z4579,Z7844,(R Z483 u12 12)⟩,⟨(R u29 Z1564 29),(R (R Z5414 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z5867,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,Z6951,Z3319,Z3319⟩⟩,⟨⟨Z923,(R Z4812 u72 72),Z923,Z923⟩,⟨(R Z1817 u103 103),(R Z5522 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),Z6154,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3575,Z7139,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3850,(R (R Z7519 u92 92) u122 122),(R u1 Z41 1)⟩,⟨(R u83 Z1180 83),Z5215,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u39 Z1999 39),(R (R (R Z5659 u56 56) u91 91) u120 120),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6500 u92 92),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z264 14),Z4252,(R Z7710 u92 92),(R u14 Z264 14)⟩,⟨(R Z1438 u12 12),(R (R Z5308 u56 56) u120 120),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u44 Z2243 44),Z5771,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6704 u122 122),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z537 u12 12),Z4656,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5445 u91 91),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5990,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3355,(R Z7026 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R u83 (R Z986 u81 81) 83) u91 91),(R Z4836 u72 72),(R (R u83 (R Z986 u81 81) 83) u91 91),(R (R u83 (R Z986 u81 81) 83) u91 91)⟩,⟨Z1834,Z5548,Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R Z6224 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,Z7206,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R Z7556 u64 64),Z88⟩,⟨(R (R Z1252 u72 72) u120 120),Z5234,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5693 u91 91),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2965,Z6540,Z2965,Z2965⟩⟩,⟨⟨Z321,Z4427,Z7743,Z321⟩,⟨(R u93 Z1490 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),(R (R Z5807 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3209 u122 122),(R Z6820 u24 24),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4711 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5463,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2476 80),(R Z6028 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3451,Z7064,Z3451,Z3451⟩⟩,⟨⟨Z1031,(R Z4856 u72 72),Z1031,Z1031⟩,⟨(R Z1866 u108 108),(R (R Z5577 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2663,Z6280,Z2663,Z2663⟩,⟨Z3679,(R Z7271 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z141,(R Z4016 u72 72),(R Z7648 u24 24),Z141⟩,⟨Z1323,(R Z5256 u91 91),Z1323,Z1323⟩,⟨Z2145,Z5718,Z2145,Z2145⟩,⟨Z3022,Z6584,Z3022,Z3022⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4507 u91 91),(R (R Z7795 u64 64) u122 122),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1507 29),Z5380,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),(R (R Z5847 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3294,Z6857,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4781 u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1758,Z5493,Z1758,Z1758⟩,⟨(R u113 Z2512 113),Z6096,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,(R Z7112 u24 24),Z3496,Z3496⟩⟩,⟨⟨Z1101,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1101,Z1101⟩,⟨Z1940,Z5605,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z6380,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3738,(R Z7345 u92 92),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R (R Z7501 u24 24) u92 92),(R u65 Z25 65)⟩,⟨Z1144,Z5201,Z1144,Z1144⟩,⟨Z1974,Z5644,Z1974,Z1974⟩,⟨Z2785,(R Z6476 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z221 65),Z4227,(R Z7688 u92 92),(R u65 Z221 65)⟩,⟨(R Z1384 u19 19),Z5295,(R Z1384 u19 19),(R Z1384 u19 19)⟩,⟨Z2230,(R (R Z5748 u56 56) u120 120),Z2230,Z2230⟩,⟨(R u44 Z3066 44),(R Z6670 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z499 76),Z4596,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1568 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2361 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,(R Z6976 u24 24),Z3324,Z3324⟩⟩,⟨⟨(R Z930 u81 81),(R Z4817 u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1822,(R (R (R Z5528 u56 56) u91 91) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z6170,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3586,(R Z7144 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3856,Z7525,(R u1 Z45 1)⟩,⟨(R u83 Z1187 83),Z5220,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u39 Z2003 39),(R (R (R Z5668 u56 56) u91 91) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2933 113),(R Z6514 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z292,(R (R Z4299 u56 56) u120 120),(R (R Z7722 u64 64) u92 92),Z292⟩,⟨(R u29 Z1472 29),Z5312,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u44 Z2248 44),Z5777,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3158,(R Z6720 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z545 76),Z4664,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u80 Z1642 80),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2412 109),Z5998,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3375,(R Z7041 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z1004,(R (R Z4840 u72 72) u91 91),Z1004,Z1004⟩,⟨(R u44 Z1838 44),Z5556,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z6246 u24 24),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3635,(R Z7229 u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R (R Z7634 u24 24) u92 92),(R u1 Z99 1)⟩,⟨(R u29 Z1267 29),Z5241,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5700 u91 91),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2972,Z6552,Z2972,Z2972⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4447,(R Z7758 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1494 93),(R (R (R Z5359 u56 56) u91 91) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),(R (R Z5811 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3235 u64 64),(R Z6829 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4720 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1733,(R (R Z5469 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2490 49),Z6046,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,(R Z7084 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4861 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u108 108),(R (R Z5581 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2670,(R Z6292 u64 64),Z2670,Z2670⟩,⟨Z3684,Z7312,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4032 u72 72),(R Z7655 u24 24),(R Z162 u12 12)⟩,⟨Z1330,Z5261,Z1330,Z1330⟩,⟨Z2156,Z5723,Z2156,Z2156⟩,⟨Z3030,(R Z6598 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u65 Z434 65),Z4531,(R Z7807 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1527 93),Z5389,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),Z5852,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3302,(R (R Z6882 u64 64) u122 122),Z3302,Z3302⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4786 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,Z5500,Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z6114,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3525,(R Z7118 u92 92),Z3525,Z3525⟩⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z4890 u56 56) u72 72) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1951,Z5611,Z1951,Z1951⟩,⟨Z2734,Z6388,Z2734,Z2734⟩,⟨Z3758,(R Z7361 u64 64),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,Z7368,(R u1 Z7 1)⟩,⟨Z1124,(R (R (R Z4899 u56 56) u72 72) u120 120),Z1124,Z1124⟩,⟨Z1961,Z5618,Z1961,Z1961⟩,⟨Z2768,(R (R Z6451 u24 24) u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z167 u12 12),(R Z4043 u72 72),(R Z7661 u24 24),(R Z167 u12 12)⟩,⟨(R (R Z1356 u92 92) u122 122),Z5267,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5735,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3046,Z6610,Z3046,Z3046⟩⟩,⟨⟨(R u65 Z452 65),Z4547,(R Z7815 u122 122),(R u65 Z452 65)⟩,⟨(R u93 Z1535 93),Z5402,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5858 u56 56) u120 120),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3312 u120 120),Z6893,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z897,(R Z4802 u72 72),Z897,Z897⟩,⟨Z1799,(R (R Z5505 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2525 49),(R Z6126 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,(R Z7126 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3821,(R Z7508 u24 24),(R (R u65 Z34 65) u81 81)⟩,⟨Z1164,Z5207,Z1164,Z1164⟩,⟨(R u39 Z1984 39),(R (R Z5649 u56 56) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2807 39),(R Z6486 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z244,(R (R Z4239 u56 56) u120 120),(R Z7697 u92 92),Z244⟩,⟨Z1418,Z5300,Z1418,Z1418⟩,⟨Z2235,Z5755,Z2235,Z2235⟩,⟨(R (R Z3099 u108 108) u122 122),(R Z6680 u122 122),(R (R Z3099 u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨Z512,Z4611,Z512,Z512⟩,⟨(R u93 Z1593 93),Z5434,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5968,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3333,(R (R Z6991 u64 64) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u83 Z968 83),(R (R Z4826 u72 72) u91 91),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨(R u44 Z1827 44),Z5535,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2577 49),(R Z6190 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3596,Z7165,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R Z7538 u64 64),(R u65 Z66 65)⟩,⟨Z1198,Z5226,Z1198,Z1198⟩,⟨(R u39 Z2037 39),(R Z5677 u91 91),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2952,(R (R Z6524 u92 92) u122 122),Z2952,Z2952⟩⟩,⟨⟨(R Z298 u78 78),Z4343,(R (R Z7730 u92 92) u122 122),(R Z298 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5324,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u44 Z2259 44),Z5788,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3183,(R Z6747 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4687,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5455,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u44 Z2440 44),Z6012,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3399,Z7054,Z3399,Z3399⟩⟩,⟨⟨(R u83 Z1018 83),(R (R Z4847 u72 72) u91 91),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1851,Z5570,Z1851,Z1851⟩,⟨(R Z2649 u56 56),Z6256,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3644,(R Z7236 u24 24),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3991 u72 72),(R (R (R Z7640 u24 24) u92 92) u122 122),(R u65 Z118 65)⟩,⟨Z1307,Z5246,Z1307,Z1307⟩,⟨(R u109 Z2116 109),(R Z5707 u91 91),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3009,(R Z6567 u64 64),Z3009,Z3009⟩⟩,⟨⟨Z354,Z4467,Z7772,Z354⟩,⟨Z1500,Z5368,Z1500,Z1500⟩,⟨(R u109 Z2316 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,Z6839,Z3258,Z3258⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4771 u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1749,Z5476,Z1749,Z1749⟩,⟨(R u49 Z2502 49),(R Z6058 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3464,Z7091,Z3464,Z3464⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4866 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R Z5589 u91 91),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2679 u120 120),Z6362,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3725,(R Z7335 u24 24),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3773,Z7386,(R u1 Z16 1)⟩,⟨Z1134,(R Z4903 u72 72),Z1134,Z1134⟩,⟨Z1966,Z5624,Z1966,Z1966⟩,⟨Z2778,(R Z6458 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z182 76),Z4192,(R Z7665 u24 24),(R u76 Z182 76)⟩,⟨Z1366,(R (R Z5281 u56 56) u120 120),Z1366,Z1366⟩,⟨Z2189,(R (R Z5739 u56 56) u120 120),Z2189,Z2189⟩,⟨(R Z3050 u91 91),Z6624,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u14 Z466 14),Z4561,(R Z7840 u122 122),(R u14 Z466 14)⟩,⟨(R u29 Z1555 29),Z5411,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3316 u120 120),(R Z6947 u24 24),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z920,(R (R (R Z4809 u56 56) u72 72) u120 120),Z920,Z920⟩,⟨(R Z1813 u103 103),Z5516,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),Z6136,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3566,Z7133,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3845,(R Z7512 u92 92),(R u1 Z38 1)⟩,⟨(R u83 Z1175 83),Z5211,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u39 Z1994 39),(R Z5654 u91 91),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6494 u92 92),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z261 14),Z4247,(R (R Z7704 u64 64) u92 92),(R u14 Z261 14)⟩,⟨Z1426,Z5304,Z1426,Z1426⟩,⟨(R Z2239 u108 108),Z5760,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z6692 u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z531,Z4620,Z531,Z531⟩,⟨Z1606,Z5442,Z1606,Z1606⟩,⟨(R u45 Z2394 45),(R Z5984 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3341,Z7010,Z3341,Z3341⟩⟩,⟨⟨(R (R u83 (R Z983 u81 81) 83) u91 91),(R Z4831 u72 72),(R (R u83 (R Z983 u81 81) 83) u91 91),(R (R u83 (R Z983 u81 81) 83) u91 91)⟩,⟨Z1831,Z5541,Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z6210,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3616,(R Z7187 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7543 u122 122),(R u65 Z70 65)⟩,⟨Z1238,(R (R Z5231 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2045,(R (R (R Z5689 u56 56) u91 91) u120 120),Z2045,Z2045⟩,⟨Z2961,Z6534,Z2961,Z2961⟩⟩,⟨⟨(R u39 Z309 39),Z4363,(R Z7738 u122 122),(R u39 Z309 39)⟩,⟨(R u93 Z1487 93),Z5342,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5802,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R Z3206 u122 122),Z6798,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4695 u56 56) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5460 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2470 80),Z6024,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3422,Z7059,Z3422,Z3422⟩⟩,⟨⟨(R u83 Z1025 83),(R Z4852 u72 72),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1860,Z5574,Z1860,Z1860⟩,⟨(R Z2653 u56 56),Z6272,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3671,Z7257,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z4011 u72 72),(R Z7644 u24 24),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1317,(R Z5253 u91 91),Z1317,Z1317⟩,⟨Z2133,Z5714,Z2133,Z2133⟩,⟨Z3018,Z6578,Z3018,Z3018⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4496 u91 91),Z7785,(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1504 29),Z5375,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2320 109),Z5844,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,Z6848,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z758 80),(R Z4775 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1753,Z5489,Z1753,Z1753⟩,⟨(R u113 Z2508 113),Z6078,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,(R Z7108 u24 24),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4873 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1931,Z5601,Z1931,Z1931⟩,⟨(R u49 Z2688 49),Z6371,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3732,(R Z7341 u24 24),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R Z7394 u64 64),(R u65 Z21 65)⟩,⟨Z1140,Z5197,Z1140,Z1140⟩,⟨Z1971,Z5638,Z1971,Z1971⟩,⟨(R Z2782 u120 120),(R Z6470 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4215,(R Z7683 u24 24),(R u1 Z195 1)⟩,⟨(R Z1381 u19 19),Z5292,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2209,Z5745,Z2209,Z2209⟩,⟨(R u44 Z3060 44),Z6660,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u76 Z488 76),Z4580,(R Z7846 u122 122),(R u76 Z488 76)⟩,⟨(R u29 Z1565 29),Z5417,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z5868,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,(R Z6958 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z924,(R Z4813 u72 72),Z924,Z924⟩,⟨Z1818,(R Z5525 u91 91),Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z6156,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3578,Z7140,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3853,(R (R Z7521 u64 64) u92 92),(R u1 Z42 1)⟩,⟨(R u83 Z1181 83),Z5217,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u39 Z2000 39),(R Z5660 u91 91),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6504 u92 92),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4265 u91 91),(R (R Z7711 u64 64) u92 92),(R u14 Z267 14)⟩,⟨(R Z1439 u12 12),(R (R Z5309 u56 56) u120 120),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u44 Z2244 44),Z5773,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6708 u64 64) u122 122),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4659 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5447 u91 91),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2398 45),Z5992,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3357,Z7029,Z3357,Z3357⟩⟩,⟨⟨(R (R u83 (R Z988 u81 81) 83) u91 91),(R Z4837 u72 72),(R (R u83 (R Z988 u81 81) 83) u91 91),(R (R u83 (R Z988 u81 81) 83) u91 91)⟩,⟨(R u44 Z1835 44),Z5550,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z6232 u64 64),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3620,Z7207,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,Z7559,(R u1 Z89 1)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5236,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z5694 u56 56) u91 91) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2967,Z6546,Z2967,Z2967⟩⟩,⟨⟨Z340,Z4429,(R Z7745 u122 122),Z340⟩,⟨(R u93 Z1491 93),Z5350,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z5808,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,(R Z6821 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4715 u56 56) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1712,Z5464,Z1712,Z1712⟩,⟨(R u80 Z2477 80),Z6030,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3452,(R Z7065 u122 122),Z3452,Z3452⟩⟩,⟨⟨Z1034,(R Z4857 u72 72),Z1034,Z1034⟩,⟨Z1867,Z5578,Z1867,Z1867⟩,⟨Z2664,(R Z6284 u122 122),Z2664,Z2664⟩,⟨Z3680,Z7285,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z147,(R Z4023 u72 72),(R Z7650 u24 24),Z147⟩,⟨Z1327,(R Z5257 u91 91),Z1327,Z1327⟩,⟨(R u44 Z2150 44),Z5720,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3023,Z6588,Z3023,Z3023⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4519,(R Z7796 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5383,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2324 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3296,(R Z6862 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4782 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1759,(R (R Z5495 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2513 113),(R Z6098 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3508,(R Z7114 u24 24),Z3508,Z3508⟩⟩,⟨⟨Z1102,(R Z4886 u72 72),Z1102,Z1102⟩,⟨Z1943,Z5606,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6382,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3739,(R Z7351 u92 92),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R Z7502 u24 24),(R u65 Z27 65)⟩,⟨Z1145,Z5202,Z1145,Z1145⟩,⟨Z1975,Z5645,Z1975,Z1975⟩,⟨(R Z2786 u120 120),(R Z6478 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4228,(R Z7689 u92 92),(R u65 Z226 65)⟩,⟨(R Z1386 u19 19),Z5296,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨Z2231,(R (R Z5749 u56 56) u120 120),Z2231,Z2231⟩,⟨Z3067,(R Z6672 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z500 76),Z4599,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1569 29),Z5428,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2363 109),(R Z5907 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,(R (R Z6979 u24 24) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R Z931 u81 81),(R (R (R Z4822 u56 56) u72 72) u120 120),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u44 Z1823 44),(R Z5529 u91 91),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2555 113),Z6178,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,Z7146,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3857,(R Z7530 u64 64),(R u65 Z62 65)⟩,⟨Z1190,Z5221,Z1190,Z1190⟩,⟨Z2030,(R Z5669 u91 91),Z2030,Z2030⟩,⟨(R u113 Z2934 113),(R Z6516 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4300 u56 56) u120 120),(R (R Z7724 u92 92) u122 122),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1473 29),Z5318,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2250 44),(R (R Z5779 u56 56) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3175,Z6723,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4679 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u80 Z1646 80),(R Z5451 u91 91),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2420 109),Z6000,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3382,Z7043,Z3382,Z3382⟩⟩,⟨⟨Z1005,(R (R Z4842 u72 72) u91 91),Z1005,Z1005⟩,⟨Z1845,Z5558,Z1845,Z1845⟩,⟨(R u113 Z2615 113),(R Z6248 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3637,(R Z7230 u24 24),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R (R Z7635 u24 24) u92 92),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),Z5242,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,(R Z5701 u91 91),Z2083,Z2083⟩,⟨Z2999,Z6556,Z2999,Z2999⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4452,Z7761,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1495 93),(R Z5360 u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5812 u56 56) u120 120),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3242,(R Z6830 u92 92),Z3242,Z3242⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4732,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1734,Z5470,Z1734,Z1734⟩,⟨(R u49 Z2492 49),Z6048,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3458,Z7085,Z3458,Z3458⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4862 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1871,(R (R Z5582 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2674,(R Z6354 u24 24),Z2674,Z2674⟩,⟨Z3688,(R Z7319 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4033 u56 56) u72 72) u120 120),(R Z7656 u24 24),(R Z163 u12 12)⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨Z2171,Z5724,Z2171,Z2171⟩,⟨Z3031,(R Z6599 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u65 Z440 65),Z4536,(R Z7809 u122 122),(R u65 Z440 65)⟩,⟨(R u93 Z1528 93),Z5397,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,(R (R Z5853 u56 56) u120 120),Z2329,Z2329⟩,⟨Z3303,(R Z6883 u64 64),Z3303,Z3303⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4795 u56 56) u72 72) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,Z5501,Z1763,Z1763⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6115,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3527,(R Z7119 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4891 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1953,(R (R Z5613 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2743,(R Z6392 u122 122),Z2743,Z2743⟩,⟨Z3759,Z7362,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R Z7369 u64 64),(R u1 Z9 1)⟩,⟨Z1127,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1127,Z1127⟩,⟨Z1962,Z5620,Z1962,Z1962⟩,⟨Z2769,(R (R Z6452 u24 24) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z175 76),(R Z4044 u72 72),(R Z7662 u24 24),(R u76 Z175 76)⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z5273 u56 56) u120 120),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5736,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z3047 u91 91),Z6612,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z455,Z4551,(R (R Z7816 u64 64) u122 122),Z455⟩,⟨(R Z1552 u78 78),(R (R Z5404 u56 56) u120 120),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2334 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3313,(R Z6900 u64 64),Z3313,Z3313⟩⟩,⟨⟨Z906,(R Z4803 u72 72),Z906,Z906⟩,⟨Z1800,Z5507,Z1800,Z1800⟩,⟨(R u49 Z2526 49),Z6130,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3538,(R (R Z7127 u64 64) u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R (R Z7509 u24 24) u122 122),Z35⟩,⟨(R (R Z1169 u19 19) u24 24),Z5208,(R (R Z1169 u19 19) u24 24),(R (R Z1169 u19 19) u24 24)⟩,⟨(R u39 Z1987 39),Z5650,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2809 u56 56),(R Z6488 u24 24),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z247,(R (R Z4240 u56 56) u120 120),(R Z7699 u92 92),Z247⟩,⟨Z1420,Z5301,Z1420,Z1420⟩,⟨(R Z2236 u108 108),(R (R Z5757 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u122 122),Z6682,(R (R (R Z3101 u92 92) u108 108) u122 122),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z524,Z4612,Z524,Z524⟩,⟨(R u93 Z1594 93),Z5438,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2385 45),Z5974,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3335,Z6993,Z3335,Z3335⟩⟩,⟨⟨(R u83 Z969 83),(R Z4827 u72 72),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1828,Z5537,Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R Z6192 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3613,Z7168,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,Z7540,(R u65 Z67 65)⟩,⟨Z1228,Z5228,Z1228,Z1228⟩,⟨(R u39 Z2039 39),(R Z5678 u91 91),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2953,(R Z6528 u92 92),Z2953,Z2953⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4345,(R (R (R Z7731 u64 64) u92 92) u122 122),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1484 93),(R Z5328 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2263 44),Z5797,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3198,(R Z6767 u24 24),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z593 76),Z4688,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5457,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u44 Z2446 44),Z6014,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3413,(R Z7056 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R u83 Z1019 83),(R (R Z4848 u72 72) u91 91),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1854,Z5571,Z1854,Z1854⟩,⟨(R Z2650 u56 56),Z6260,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3647,(R (R Z7237 u24 24) u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3995 u72 72),(R (R Z7641 u24 24) u92 92),(R u65 Z125 65)⟩,⟨Z1309,(R Z5247 u91 91),Z1309,Z1309⟩,⟨(R u109 Z2121 109),Z5708,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3011,(R Z6568 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z357,(R Z4476 u91 91),(R Z7773 u122 122),Z357⟩,⟨(R u29 Z1501 29),(R (R Z5369 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z5840,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3259,Z6840,Z3259,Z3259⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4772 u72 72) u91 91),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1750,(R (R Z5477 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z6068,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z7092 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4867 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),(R Z5593 u91 91),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2680 u120 120),Z6364,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3726,(R Z7337 u24 24),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7387 u64 64),(R u1 Z18 1)⟩,⟨Z1135,Z5193,Z1135,Z1135⟩,⟨Z1967,Z5633,Z1967,Z1967⟩,⟨Z2779,(R Z6460 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u76 Z187 76),Z4196,(R (R Z7666 u24 24) u64 64),(R u76 Z187 76)⟩,⟨Z1367,Z5282,Z1367,Z1367⟩,⟨(R u44 Z2197 44),Z5740,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3051 u91 91),(R Z6628 u64 64),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u14 Z476 14),Z4565,(R (R Z7841 u64 64) u122 122),(R u14 Z476 14)⟩,⟨(R u29 Z1556 29),(R (R Z5412 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5865 u56 56) u120 120),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3317,(R Z6948 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z921,(R Z4810 u72 72),Z921,Z921⟩,⟨(R Z1814 u103 103),(R (R Z5517 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z6138,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3572,Z7135,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R Z7513 u92 92),(R u1 Z39 1)⟩,⟨Z1178,Z5212,Z1178,Z1178⟩,⟨(R u39 Z1996 39),(R Z5656 u91 91),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2835 u120 120),(R Z6496 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4248,(R Z7706 u92 92),(R u14 Z262 14)⟩,⟨Z1431,Z5306,Z1431,Z1431⟩,⟨(R Z2240 u108 108),Z5768,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6696,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z534 u12 12),Z4651,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5443 u91 91),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2395 45),(R Z5986 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3351,(R Z7015 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u91 91),(R (R (R Z4834 u56 56) u72 72) u120 120),(R (R u83 (R Z984 u81 81) 83) u91 91),(R (R u83 (R Z984 u81 81) 83) u91 91)⟩,⟨(R u44 Z1832 44),Z5545,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2602 113),Z6212,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3617,(R Z7203 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,Z7544,(R u65 Z71 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5232,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2048,(R Z5690 u91 91),Z2048,Z2048⟩,⟨Z2962,Z6536,Z2962,Z2962⟩⟩,⟨⟨(R u39 Z310 39),Z4387,(R Z7740 u64 64),(R u39 Z310 39)⟩,⟨(R u93 Z1488 93),Z5345,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5803 u56 56) u120 120),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R Z3207 u122 122),(R Z6805 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4696 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5461,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2471 80),(R Z6026 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3427,Z7060,Z3427,Z3427⟩⟩,⟨⟨Z1027,(R Z4854 u72 72),Z1027,Z1027⟩,⟨Z1863,Z5575,Z1863,Z1863⟩,⟨(R Z2654 u56 56),Z6274,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3672,(R Z7264 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4012 u72 72),(R Z7646 u24 24),(R u65 Z129 65)⟩,⟨Z1321,(R (R (R Z5254 u56 56) u91 91) u120 120),Z1321,Z1321⟩,⟨Z2136,Z5715,Z2136,Z2136⟩,⟨Z3019,Z6580,Z3019,Z3019⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4497 u56 56) u91 91) u120 120),(R Z7786 u64 64),(R Z375 u16 16)⟩,⟨(R u29 Z1505 29),Z5376,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z5845,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3291,Z6850,Z3291,Z3291⟩⟩,⟨⟨(R u80 Z759 80),(R Z4777 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1755,(R (R Z5490 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6082,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3493,(R Z7109 u24 24),Z3493,Z3493⟩⟩,⟨⟨(R Z1091 u81 81),(R Z4874 u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1936,Z5603,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6372,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3733,(R (R Z7342 u24 24) u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R (R Z7396 u64 64) u122 122),(R u65 Z23 65)⟩,⟨Z1142,Z5198,Z1142,Z1142⟩,⟨Z1972,(R (R Z5639 u56 56) u120 120),Z1972,Z1972⟩,⟨(R Z2783 u120 120),(R Z6472 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4219,(R (R Z7684 u24 24) u64 64),(R u1 Z200 1)⟩,⟨(R Z1382 u19 19),Z5293,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2215,Z5746,Z2215,Z2215⟩,⟨Z3061,(R Z6664 u122 122),Z3061,Z3061⟩⟩,⟨⟨(R u76 Z489 76),Z4583,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1566 29),Z5425,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),(R (R Z5869 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3322,(R (R Z6971 u24 24) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z926,(R (R Z4814 u72 72) u91 91),Z926,Z926⟩,⟨(R u44 Z1820 44),(R Z5526 u91 91),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2551 113),(R Z6160 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3581,Z7141,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7522,(R u1 Z43 1)⟩,⟨Z1184,(R (R Z5218 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u39 Z2001 39),(R Z5662 u91 91),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2893,(R Z6510 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z270,Z4276,(R (R Z7720 u92 92) u122 122),Z270⟩,⟨(R u29 Z1468 29),Z5310,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2245 44),(R (R Z5775 u56 56) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6712 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4660 u56 56) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5448 u91 91),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z5994,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3359,(R (R Z7035 u64 64) u122 122),Z3359,Z3359⟩⟩,⟨⟨Z989,(R (R Z4838 u72 72) u91 91),Z989,Z989⟩,⟨(R u44 Z1836 44),Z5554,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2612 113),Z6238,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,(R (R Z7227 u24 24) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R (R Z7565 u64 64) u122 122),(R u1 Z90 1)⟩,⟨Z1254,Z5238,Z1254,Z1254⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z5698 u56 56) u91 91) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2969,Z6548,Z2969,Z2969⟩⟩,⟨⟨Z343,Z4435,(R Z7747 u64 64),Z343⟩,⟨(R u93 Z1492 93),(R Z5356 u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2300 45),Z5809,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3233 u64 64),(R Z6823 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4716 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1723,Z5466,Z1723,Z1723⟩,⟨(R u80 Z2481 80),Z6032,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3454,(R Z7067 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R Z1041 u92 92),(R Z4858 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1868 u108 108),Z5579,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2668,Z6288,Z2668,Z2668⟩,⟨Z3682,(R Z7308 u24 24),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z148,(R Z4027 u72 72),(R Z7652 u24 24),Z148⟩,⟨Z1328,Z5258,Z1328,Z1328⟩,⟨(R u44 Z2151 44),(R (R Z5721 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3026,(R Z6592 u122 122),Z3026,Z3026⟩⟩,⟨⟨Z406,Z4525,(R Z7805 u122 122),Z406⟩,⟨(R u29 Z1509 29),Z5385,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),(R (R Z5849 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3297,(R Z6873 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4783 u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1760,Z5498,Z1760,Z1760⟩,⟨(R u113 Z2515 113),(R Z6100 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3521,(R Z7116 u24 24),Z3521,Z3521⟩⟩,⟨⟨Z1105,(R Z4887 u72 72),Z1105,Z1105⟩,⟨Z1946,Z5607,Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z6384,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3741,(R (R Z7352 u64 64) u92 92),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R Z7503 u24 24),(R u65 Z28 65)⟩,⟨Z1146,Z5203,Z1146,Z1146⟩,⟨Z1976,Z5646,Z1976,Z1976⟩,⟨Z2787,(R Z6480 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),Z4231,(R Z7691 u92 92),(R u65 Z227 65)⟩,⟨Z1414,Z5297,Z1414,Z1414⟩,⟨Z2232,Z5750,Z2232,Z2232⟩,⟨(R u44 Z3068 44),Z6674,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u76 Z501 76),Z4600,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1581 93),Z5429,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2381 u78 78),Z5954,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3326,(R (R Z6981 u24 24) u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z932 u81 81),(R Z4823 u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1824,(R Z5531 u91 91),Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z6180,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3591,Z7148,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7531,(R u65 Z63 65)⟩,⟨(R u83 Z1191 83),(R Z5223 u91 91),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u39 Z2032 39),(R Z5673 u91 91),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2939 113),(R Z6518 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4332,(R Z7725 u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1474 29),Z5320,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2253 44),(R (R Z5783 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3180 u64 64),(R Z6730 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z551,(R (R Z4680 u56 56) u120 120),Z551,Z551⟩,⟨(R u80 Z1648 80),(R Z5452 u91 91),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u109 Z2421 109),Z6006,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3392,Z7044,Z3392,Z3392⟩⟩,⟨⟨Z1009,(R (R Z4844 u72 72) u91 91),Z1009,Z1009⟩,⟨Z1847,Z5567,Z1847,Z1847⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z6250 u92 92),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3639,(R Z7232 u24 24),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R (R Z7637 u24 24) u92 92),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R (R (R Z5702 u56 56) u91 91) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3005,(R Z6560 u122 122),Z3005,Z3005⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4456 u56 56) u120 120),(R Z7768 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1496 93),(R Z5362 u91 91),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3244,(R Z6831 u92 92),Z3244,Z3244⟩⟩,⟨⟨Z724,(R Z4768 u72 72),Z724,Z724⟩,⟨Z1735,Z5471,Z1735,Z1735⟩,⟨(R u49 Z2493 49),(R Z6054 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3460,Z7086,Z3460,Z3460⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4863 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5583 u56 56) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2675 u120 120),(R Z6356 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3716,(R (R Z7332 u24 24) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4035 u56 56) u72 72) u120 120),(R (R Z7657 u24 24) u122 122),Z164⟩,⟨Z1350,(R (R Z5264 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2180,Z5732,Z2180,Z2180⟩,⟨Z3033,(R Z6600 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4537 u56 56) u120 120),Z7810,(R u65 Z441 65)⟩,⟨(R u93 Z1530 93),Z5398,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),Z5854,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3306,Z6887,Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4796 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨Z2522,Z6116,Z2522,Z2522⟩,⟨Z3528,(R Z7120 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z4894 u56 56) u72 72) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1956,Z5614,Z1956,Z1956⟩,⟨Z2754,Z6396,Z2754,Z2754⟩,⟨Z3761,Z7364,Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36800 ok36800)
